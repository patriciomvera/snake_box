import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2460609 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522841) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (lf 175925887369248) (lf 139103053766813)) (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (lf 8560118005452542083208) (lf 12101532530700077023300) (lf 6644342821)) (node (node (lf 2080563219) (lf 3539313) (lf 2080563219) (lf 2080563219)) (lf 3557187603) (lf 16040714443) (lf 129207784521898)) (node (node (lf 4093878293) (lf 11275395112) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 122610110882003) (lf 1720444884026638398))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (node (lf 810742502000967812) (lf 16912908340) (lf 810742502000967812) (lf 810742502000967812)) (lf 15235342531) (lf 8523604047)) (node (node (lf 3422724115) (lf 3375445) (lf 3422724115) (lf 3422724115)) (lf 837765199746654370) (lf 128106595131529) (lf 128108608643239)) (node (node (lf 1261025489527685140) (lf 3219847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136125476) (lf 6107603027) (lf 140203773452495)) (node (node (lf 4228128799) (lf 1917063) (lf 4228128799) (lf 4228128799)) (lf 4094074909) (lf 119311441666201) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 954875284410613892) (lf 140202699579551)) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (lf 3154468903) (lf 129207314784459) (lf 7047274537)) (node (node (lf 7969822190145161576584) (lf 10201636888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 14698569923) (lf 1859795)) (node (node (lf 12819095703) (lf 13422960712) (lf 12819095703) (lf 12819095703)) (lf 4228341807) (lf 52232909905947) (lf 3211529))) (node (node (node (lf 1417373) (lf 3309885) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 126458467762266) (lf 128104447402149) (lf 128104447402149)) (lf 118210990497987) (lf 1859683)) (node (node (lf 99516339626131) (lf 3506533) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 1695823) (lf 66527500509225)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 136351858458792) (lf 121510599237781) (lf 140754200232120)) (node (node (lf 2617548835) (lf 17046839422) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 120410684874907) (lf 3490067)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15704850472) (lf 1351717) (lf 1351717)) (lf 5570601027) (lf 995415378645057692)) (node (node (lf 1187857) (lf 3375433) (lf 1187857) (lf 1187857)) (lf 163830319898658) (lf 12101532530700077006856) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 8781650092566125297862) (lf 7449927759)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 122609976631495) (lf 141304358756543))) (node (node (node (lf 1351813) (lf 3457321) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 117660227125306) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 52232909938719)) (node (node (lf 5570224147) (lf 3490133) (lf 5570224147) (lf 5570224147)) (lf 11879686315) (lf 7969930299079227113608) (lf 131407143526599)) (node (node (lf 84122774184073) (lf 3408255) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136010772) (lf 5839151171) (lf 1076488969238724782)) (node (node (lf 6375596059) (lf 2064519) (lf 6375596059) (lf 6375596059)) (lf 139100906021045) (lf 136903762026649) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56629748359235) (lf 1144036915530023070)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 32437539397651) (lf 12080685108) (lf 32437539397651) (lf 32437539397651)) (lf 3422871575) (lf 51132995625029) (lf 2039929)) (node (node (lf 1318945) (lf 14362484822) (lf 1318945) (lf 1318945)) (lf 516127) (lf 12765570287955624935450) (lf 3195149))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 139652607492186) (lf 128104447402121) (lf 128104447402121)) (lf 127008023060679) (lf 6913024067)) (node (node (lf 117108525703317) (lf 3424615) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 7449747535) (lf 136904835670185)) (node (node (lf 120409073868947) (lf 16644087928) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399027) (lf 990910679573217428) (lf 141304224522429)) (node (node (lf 2886000675) (lf 109961363914776) (lf 2886000675) (lf 2886000675)) (lf 1144019321196232862) (lf 990912328639266970) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3522851) (lf 1597575) (lf 1597575)) (node (lf 3557105701) (lf 102266661453876) (lf 3557105701) (lf 3557105701)) (lf 6644359235) (lf 1826911)) (node (node (lf 663569) (lf 3490121) (lf 663569) (lf 663569)) (lf 129204361732267) (lf 119311039013063) (lf 61029808136231)) (node (node (lf 118208171532435) (lf 3375481) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 663625) (lf 69826438291535)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 999917878962176150) (lf 140754602934462))) (node (node (node (lf 188423) (lf 3195179) (lf 188423) (lf 188423)) (node (lf 3154436131) (lf 136351925076026) (lf 3154436131) (lf 3154436131)) (lf 5704851525) (lf 69825364418591)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 8560262142083443753096) (lf 1071984270166999206)) (node (node (lf 119307280507017) (lf 3539327) (lf 119307280507017) (lf 119307280507017)) (lf 103915996995749) (lf 102157552558725185994768402) (lf 909361)) (node (node (lf 86441664369572614550798358) (lf 10201735192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 1117012018962530456) (lf 3350935))) (node (node (node (lf 237585) (lf 3522871) (lf 237585) (lf 237585)) (node (lf 57727112241189) (lf 16913170516) (lf 57727112241189) (lf 57727112241189)) (lf 47834057990211) (lf 6376005665)) (node (node (lf 46731190542357) (lf 3473761) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 1053962173263995074) (lf 860233)) (node (node (lf 50031738707987) (lf 13422862408) (lf 50031738707987) (lf 50031738707987)) (lf 170427658059798) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 2214830105) (lf 15436226662) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 122610379350219) (lf 3326221))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 139653412798566) (lf 128104447385737) (lf 128104447385737)) (lf 127008023109831) (lf 15504007331)) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 7449731143) (lf 136355079848104)) (node (node (lf 981886983818403986) (lf 17046741118) (lf 981886983818403986) (lf 981886983818403986)) (lf 94902964506261946789871642) (lf 1761367) (lf 16980345020)) (node (node (lf 6644129827) (lf 126454038577176) (lf 6644129827) (lf 6644129827)) (lf 4228358177) (lf 6241869853) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3162407) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 6376087583)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (lf 102816082649251) (lf 128106595147913) (lf 13208364209916567142438)) (node (node (lf 963857191810515078) (lf 3473785) (lf 963857191810515078) (lf 963857191810515078)) (lf 1482805) (lf 114912791167120) (lf 131407411994831)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 119311441764553) (lf 17249059068))) (node (node (node (lf 1237127) (lf 3457327) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 117661166649416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 120410416455883) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 1187845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 14295916691) (lf 811091)) (node (node (lf 14966595743) (lf 12080783412) (lf 14966595743) (lf 14966595743)) (lf 1135011022429847708) (lf 52233044189267) (lf 3514795))) (node (node (node (lf 1679505) (lf 3473723) (lf 1679505) (lf 1679505)) (node (lf 10920940888539839889416) (lf 15705227350) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 98530627489893313900199942) (lf 193520355475488)) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 14027432133) (lf 7047028777)) (node (node (lf 102815008792731) (lf 14362386518) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 1531274456545656852) (lf 141303956054201)) (node (node (lf 88521290514576) (lf 16644186232) (lf 88521290514576) (lf 88521290514576)) (lf 69823216705567) (lf 121510733373595) (lf 3260687))) (node (node (node (lf 1695889) (lf 3490115) (lf 1695889) (lf 1695889)) (node (lf 128105521160329) (lf 16913465464) (lf 128105521160329) (lf 128105521160329)) (lf 8486466157489772093574) (lf 860259)) (node (node (lf 1677910035) (lf 3441009) (lf 1677910035) (lf 1677910035)) (lf 1466419) (lf 14966989007) (lf 129207851638955)) (node (node (lf 4093878299) (lf 1187975) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 210015244632158)) (node (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (lf 175926021685296) (lf 121510733455565) (lf 3408153))))) (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 117659019165736) (lf 12013887651) (lf 12013887651)) (lf 1597507) (lf 139103053717709)) (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (lf 8560118009301034123400) (lf 12101424440460528091144) (lf 860229)) (node (node (lf 47830836371475) (lf 3359091) (lf 47830836371475) (lf 47830836371475)) (lf 483379) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 6241361941) (lf 12080021511) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 119311441748167) (lf 1720444884026638398))) (node (node (node (lf 565253) (lf 3375401) (lf 565253) (lf 565253)) (node (lf 810742502202318980) (lf 139650057355316) (lf 810742502202318980) (lf 810742502202318980)) (lf 14161633475) (lf 8523603999)) (node (node (lf 5570207763) (lf 3391829) (lf 5570207763) (lf 5570207763)) (lf 1053937981860438178) (lf 128107132035209) (lf 131407277777095)) (node (node (lf 1261021641035644936) (lf 3416479) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387141674136125460) (lf 5704933443) (lf 140203773452463)) (node (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (lf 1423171021246464028) (lf 136903762043033) (lf 3195139))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 783718705347707014) (lf 16913072200) (lf 783718705347707014) (lf 783718705347707014)) (lf 954875284611965060) (lf 1144036915530088654)) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243499) (lf 120410416439491) (lf 8121032807)) (node (node (lf 7969822190145161560200) (lf 11274616837) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 14698569875) (lf 1859763)) (node (node (lf 14966579351) (lf 14227767313) (lf 14966579351) (lf 14966579351)) (lf 4228341791) (lf 12765570287955625001034) (lf 3227913))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 15705260122) (lf 101716705222823) (lf 101716705222823)) (lf 127007083520195) (lf 843875)) (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 5436465227) (lf 136904835915977)) (node (node (lf 102815008776339) (lf 1916933) (lf 102815008776339) (lf 102815008776339)) (lf 136351858458776) (lf 119311307415701) (lf 136904768684216)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 105015844126878) (lf 999920078253867210) (lf 3522835)))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 1135028616763703452)) (node (node (lf 139273) (lf 3408201) (lf 139273) (lf 139273)) (lf 163831125229611) (lf 119310502125765) (lf 57731273252903)) (node (node (lf 87421443301523) (lf 3506547) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 1712209) (lf 7449927727)) (node (node (lf 12684861595) (lf 13422362631) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 122609976631447) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3506473) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 119859250413626) (lf 3154452519) (lf 3154452519)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 3422773267) (lf 3539285) (lf 3422773267) (lf 3422773267)) (lf 11611234469) (lf 8560226109437932765320) (lf 127008828350631)) (node (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447603) (lf 5839151123) (lf 1144045712696787118)) (node (node (lf 4228112407) (lf 17046683655) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 136903761928345) (lf 3260675))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 126458065109076) (lf 1384489) (lf 1384489)) (lf 47834058006599) (lf 1144036915261587614)) (node (node (lf 46731190509587) (lf 3375457) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (lf 4228177943) (lf 51132995624981) (lf 25233924200)) (node (node (lf 2214846489) (lf 14630469649) (lf 2214846489) (lf 2214846489)) (lf 1040447) (lf 12765561280206010400794) (lf 3244301))) (node (node (node (lf 385041) (lf 3473729) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 15705358438) (lf 128104984289445) (lf 128104984289445)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 117110136316053) (lf 3457383) (lf 117110136316053) (lf 117110136316053)) (lf 401455) (lf 5302214727) (lf 136355080093896)) (node (node (lf 837756402579759250) (lf 2064389) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399003) (lf 972894631594852500) (lf 17181941980)) (node (node (lf 3422871587) (lf 116558433779736) (lf 3422871587) (lf 3422871587)) (lf 139650795946142) (lf 999919527894007962) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 10773132748219717271556) (lf 109963242962996) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 6644392003) (lf 6376087639)) (node (node (lf 1187977) (lf 3539273) (lf 1187977) (lf 1187977)) (lf 102815948431523) (lf 128107132035271) (lf 13208364209916567371846)) (node (node (lf 711652314142883974) (lf 3408249) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 14832378013) (lf 14362001415) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 972895731106496662) (lf 1153061708313116862))) (node (node (node (lf 319495) (lf 3244331) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 16912957498) (lf 56628003266595) (lf 56628003266595)) (lf 11953868501719538221060) (lf 105785658223678075989245982)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 119309428007063) (lf 1105925) (lf 119309428007063) (lf 119309428007063)) (lf 103915996995733) (lf 14430150867) (lf 7449747505)) (node (node (lf 10805829787) (lf 11274616849) (lf 10805829787) (lf 10805829787)) (lf 851282596235411612) (lf 1117012018962432152) (lf 3416479))) (node (node (node (lf 147336437301252) (lf 3359035) (lf 147336437301252) (lf 147336437301252)) (node (lf 57727649128487) (lf 139652204838996) (lf 57727649128487) (lf 57727649128487)) (lf 56630151012419) (lf 6241787937)) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 14027432139) (lf 860201)) (node (node (lf 10404224882845128286226) (lf 14227767301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170428463366166) (lf 1531274456545771540) (lf 25233924200)) (node (node (lf 2214830105) (lf 1916945) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 122610379350171) (lf 3162383))) (node (node (node (lf 9961593105864873607174) (lf 3391811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 16644915320) (lf 101716705222793) (lf 101716705222793)) (lf 7896134315035445444742) (lf 15772442819)) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318457409680) (lf 7449862223) (lf 131407411962059)) (node (node (lf 1286173) (lf 139271) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 52232641470487) (lf 140754468700348)) (node (node (lf 87650737709102135901454371) (lf 15704719384) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228259873) (lf 51133398294557) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 126455917625396) (lf 99517413531813) (lf 99517413531813)) (lf 15235326147) (lf 6376054863)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 129204361715875) (lf 128107132035269) (lf 13208364209366475784230)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 114912656949392) (lf 131407411994799)) (node (node (lf 1302559) (lf 15435874311) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 136903762043093) (lf 17249059064))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 119860189937736) (lf 96218610196643) (lf 96218610196643)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 129206509478091) (lf 860263)) (node (node (lf 7969714099905612644488) (lf 1089553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 14698602707) (lf 811059)) (node (node (lf 10671579287) (lf 12482723857) (lf 10671579287) (lf 10671579287)) (lf 1135011022027194524) (lf 52233044189211) (lf 3547567))) (node (node (node (lf 1286277) (lf 3522875) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929608) (lf 136353804124246) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 98531217785703672605851654) (lf 1585318752055590944)) (node (node (lf 83418980840616371454885892) (lf 3391845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452267) (lf 14832771277) (lf 8121032777)) (node (node (lf 120407194837147) (lf 14630469637) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 121510330785989) (lf 136904835801273)) (node (node (lf 88521290481808) (lf 2064401) (lf 88521290481808) (lf 88521290481808)) (lf 8523341871) (lf 122610245066955) (lf 3293455))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 139654620758136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 7047241765)) (node (node (lf 2080579607) (lf 3457393) (lf 2080579607) (lf 2080579607)) (lf 434227) (lf 16040730831) (lf 130857656139978)) (node (node (lf 2214830101) (lf 10200743943) (lf 2214830101) (lf 2214830101)) (lf 105016045559987) (lf 1540282755446358038) (lf 210015244632126)) (node (node (lf 15235063971) (lf 98967321215016) (lf 15235063971) (lf 15235063971)) (lf 175926021685280) (lf 139103053766869) (lf 3424537))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 119858042454056) (lf 15235113123) (lf 15235113123)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (lf 8560118009301034107016) (lf 12101532526851584983048) (lf 565285)) (node (node (lf 5838659603) (lf 3391859) (lf 5838659603) (lf 5838659603)) (lf 417827) (lf 16040714439) (lf 1957999)) (node (node (lf 6241624093) (lf 12080701492) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 122610110881991) (lf 141304358887647))) (node (node (node (lf 1122437) (lf 3408169) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 109963645616186) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 1053944578930204834) (lf 128107668906121) (lf 131407277777063)) (node (node (lf 1261025489527685128) (lf 3359103) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 5704933395) (lf 1144045712696983758)) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 136903762026697) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 139651399532616) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1630279) (lf 1004422578034032798)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 129206509461699) (lf 7047274569)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 8043744303020015894674) (lf 1728691)) (node (node (lf 14966841503) (lf 14228267092) (lf 14966841503) (lf 14966841503)) (lf 8523341883) (lf 104575551798932480008470554) (lf 3260681))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 136354072559706) (lf 101716168335497) (lf 101716168335497)) (lf 118211393167559) (lf 811075)) (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 5436465223) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 1917061) (lf 120407194820755) (lf 120407194820755)) (lf 136351858360472) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 3422855203) (lf 98966247473176) (lf 3422855203) (lf 3422855203)) (lf 139650796044462) (lf 999920078253867162) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 16912810024) (lf 2751766563) (lf 2751766563)) (lf 5033746499) (lf 1135028616763637916)) (node (node (lf 270353) (lf 3424585) (lf 270353) (lf 270353)) (lf 96218878664867) (lf 128106595147973) (lf 61029808365607)) (node (node (lf 118207768879251) (lf 3539315) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 5436465225) (lf 8523735119)) (node (node (lf 14832345243) (lf 13422878792) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 122609976533143) (lf 140754603065566))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (lf 4899512387) (lf 69825364451359)) (node (node (lf 5570256915) (lf 3359063) (lf 5570256915) (lf 5570256915)) (lf 12684992683) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 119307280507029) (lf 3473791) (lf 119307280507029) (lf 119307280507029)) (lf 101716973740197) (lf 6107586627) (lf 1144045712428351662)) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 1117012018962530504) (lf 3293443))) (node (node (node (lf 7379382255801213173892) (lf 3473719) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 15705210964) (lf 26940786663461) (lf 26940786663461)) (lf 56630151028807) (lf 6376104017)) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (lf 91277957943850287122169894) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 50029859659795) (lf 12483338298) (lf 50029859659795) (lf 50029859659795)) (lf 170428463464486) (lf 46734814781461) (lf 25233924200)) (node (node (lf 2214846489) (lf 14630920282) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 12765570287405265141786) (lf 3260685))) (node (node (node (lf 647185) (lf 3506497) (lf 647185) (lf 647185)) (node (lf 101716168319113) (lf 136354877866086) (lf 101716168319113) (lf 101716168319113)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 117110136348821) (lf 3506535) (lf 117110136348821) (lf 117110136348821)) (lf 401449) (lf 7449731147) (lf 136355080093864)) (node (node (lf 981871590655615122) (lf 2064517) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 990909030104334484) (lf 17181941948)) (node (node (lf 6644097059) (lf 117657945423896) (lf 6644097059) (lf 6644097059)) (lf 1144019321196232862) (lf 1810525) (lf 3326229)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 116560312827956) (lf 95119098552483) (lf 95119098552483)) (lf 97322144410151951708749891) (lf 6376087631)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (lf 129204227498147) (lf 128107668906183) (lf 13208364209916567371814)) (node (node (lf 963853893275631750) (lf 3424633) (lf 963853893275631750) (lf 963853893275631750)) (lf 12550824083) (lf 941365585509941392) (lf 13503584176538181550126)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 999917878962077846) (lf 140203706269886))) (node (node (node (lf 581639) (lf 3260715) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 139650460008506) (lf 6912532515) (lf 6912532515)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (lf 846773498580123812) (lf 181424653688898) (lf 1071984270166769830)) (node (node (lf 119307280490633) (lf 1089543) (lf 119307280490633) (lf 119307280490633)) (lf 99517816152213) (lf 14698586323) (lf 663601)) (node (node (lf 10805829783) (lf 11275477032) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913260) (lf 1117012018828214424) (lf 3449251))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 119861129461846) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 193520355475536)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 13758980293) (lf 8121032777)) (node (node (lf 10404368998033204142098) (lf 14228168788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149972701069334) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 270365) (lf 1917073) (lf 270365) (lf 270365)) (lf 8523341883) (lf 121510733439179) (lf 3211535))) (node (node (node (lf 1302673) (lf 3424579) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 2064618) (lf 128105521225897) (lf 128105521225897)) (lf 8486430125394151096454) (lf 15772442787)) (node (node (lf 7822230220957885309060) (lf 3375473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318457376912) (lf 14027448523) (lf 131407411962027)) (node (node (lf 2214830107) (lf 1187847) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 52232641372183) (lf 2089087)) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 6241820701) (lf 3277079)))) (node (node (node (node (lf 73733) (lf 3227943) (lf 73733) (lf 73733)) (node (lf 774711505958748292) (lf 15704948788) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624729795) (lf 8523604055)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (lf 129205167055019) (lf 128107668906181) (lf 131407277777123)) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 1728595) (lf 140203773485263)) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 119311441764505) (lf 17249042680))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 126457259802696) (lf 127004935774371) (lf 127004935774371)) (lf 918844288368394372) (lf 140202699612319)) (node (node (lf 14161207443) (lf 3440987) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 120410282221763) (lf 8121032807)) (node (node (lf 7969822190145161576596) (lf 1187973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 14430134467) (lf 679987)) (node (node (lf 12819095707) (lf 12483436602) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 51133398278219) (lf 3383707))) (node (node (node (lf 1417349) (lf 3178813) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331913224) (lf 16913186902) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 98531217821735768159698950) (lf 193520355377184)) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 14832738501) (lf 8121032745)) (node (node (lf 102814874558611) (lf 14630821978) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 121510330785941) (lf 140754200363224)) (node (node (lf 88521156264080) (lf 2064529) (lf 88521156264080) (lf 88521156264080)) (lf 8523341855) (lf 122610245066907) (lf 3326223))) (node (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 17047715966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 811077)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 13893198023) (lf 130857656139946)) (node (node (lf 4093911069) (lf 10201653272) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 1540278906820018198) (lf 210015244501054)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 1441185969645944864) (lf 121510733455517) (lf 3473689))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 126455112319016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5033730115) (lf 1135028616763703500)) (node (node (lf 927837191354318982) (lf 3342663) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 12101532530700077023240) (lf 1603338648525766692)) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (lf 417811) (lf 16040845519) (lf 8523735143)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 119311441649815) (lf 141304358887615))) (node (node (node (lf 1220741) (lf 3424553) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 116560715481146) (lf 2751782947) (lf 2751782947)) (lf 8338874188302428700867) (lf 69825364451415)) (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 1261025489527668744) (lf 3383707) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11363464594523139899412) (lf 6107619411) (lf 1144045712696983726)) (node (node (lf 4228112411) (lf 2064391) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 119311307448473) (lf 3227907))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583082487942) (lf 117661971955796) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 47833655337027) (lf 1144036915530088606)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 129207314800843) (lf 7047274537)) (node (node (lf 32437673631771) (lf 12080021509) (lf 32437673631771) (lf 32437673631771)) (lf 4228276247) (lf 1744981) (lf 15168323762)) (node (node (lf 8191210140627843104918) (lf 14362001425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516143) (lf 12765570287955625000986) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 16913219674) (lf 128105521160359) (lf 128105521160359)) (lf 127007486189767) (lf 811043)) (node (node (lf 99516339658901) (lf 3408231) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 6376005711) (lf 128108608430249)) (node (node (lf 120409073901723) (lf 16643981317) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 990910679573217476) (lf 1153058409375531192)) (node (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (lf 139650796044446) (lf 999920078253801626) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3391779) (lf 1335431) (lf 1335431)) (node (lf 3557072931) (lf 139649252048936) (lf 3557072931) (lf 3557072931)) (lf 5570617411) (lf 1135028616360984732)) (node (node (lf 401425) (lf 3457353) (lf 401425) (lf 401425)) (lf 102816082665643) (lf 110514274869385) (lf 56631493189671)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 663631) (lf 8523735087)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 999917878962176198) (lf 140754603065534))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 6912548903) (lf 15704997946) (lf 6912548903) (lf 6912548903)) (lf 5704818755) (lf 69825364418639)) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 8560262142083443769480) (lf 1071984270166999238)) (node (node (lf 101715094462601) (lf 3506559) (lf 101715094462601) (lf 101715094462601)) (lf 101716973740181) (lf 6107586579) (lf 909393)) (node (node (lf 6375858207) (lf 10200743953) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 977398781112287384) (lf 3326211))) (node (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 136353669906516) (lf 22542605918217) (lf 22542605918217)) (lf 56630687899719) (lf 6376103969)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 1053962173398221003) (lf 991337)) (node (node (lf 50031738740763) (lf 13422362629) (lf 50031738740763) (lf 50031738740763)) (lf 170428463464470) (lf 51132995510293) (lf 3080313)) (node (node (lf 270367) (lf 15435874321) (lf 270367) (lf 270367)) (lf 8523341855) (lf 122610379350227) (lf 3293453))) (node (node (node (lf 647199) (lf 3522881) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 16913317990) (lf 128105521160357) (lf 128105521160357)) (lf 127008023044291) (lf 15504007363)) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318524526761) (lf 6375989319) (lf 128108541313192)) (node (node (lf 981886983952629915) (lf 17046683653) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576115739) (lf 990910679573102740) (lf 140754468700348)) (node (node (lf 3422904355) (lf 119856968712216) (lf 3422904355) (lf 3422904355)) (lf 4228358193) (lf 6241869909) (lf 3162391)))) (node (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 117659824472116) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 8523604059)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (lf 129205167038635) (lf 119310502125705) (lf 13208337187768711561254)) (node (node (lf 963857191877664902) (lf 3449251) (lf 963857191877664902) (lf 963857191877664902)) (lf 837768498751226002) (lf 114912791199888) (lf 140203773485287)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 999917328870719638) (lf 141304359002361))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 116561655005256) (lf 6912598055) (lf 6912598055)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 181425459019851) (lf 1071983720075411622)) (node (node (lf 119309428007061) (lf 1106053) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 14295916739) (lf 1657385142991847472)) (node (node (lf 12819112095) (lf 12080021521) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913244) (lf 1794139) (lf 3482023))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331929636) (lf 126458199326806) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 56630687948871) (lf 1585318752055590944)) (node (node (lf 83417800140907063963435012) (lf 3539297) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 14832738507) (lf 8121032745)) (node (node (lf 10404369013426501156891) (lf 14362001413) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973658265) (lf 12544200348022960848916) (lf 141303956185273)) (node (node (lf 270361) (lf 16643981329) (lf 270361) (lf 270361)) (lf 69823216705583) (lf 121510733439131) (lf 3244303))) (node (node (node (lf 1433745) (lf 3457347) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 17047568510) (lf 128104984289417) (lf 128104984289417)) (lf 8486466154191170060422) (lf 1053968771877191842)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 97318323159184) (lf 14027448519) (lf 131407411765419)) (node (node (lf 1946378261) (lf 1105937) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 1540282755446358086) (lf 69826438225983)) (node (node (lf 11476967587) (lf 16912678936) (lf 11476967587) (lf 11476967587)) (lf 1441185969645944864) (lf 1567303803656110108) (lf 3375385)))) (node (node (node (node (lf 172037) (lf 3260711) (lf 172037) (lf 172037)) (node (lf 810740302977712260) (lf 136351522422836) (lf 810740302977712260) (lf 810740302977712260)) (lf 14161600707) (lf 6376054815)) (node (node (lf 1812111379) (lf 3342675) (lf 1812111379) (lf 1812111379)) (lf 129205167022243) (lf 119310502109321) (lf 128108608643271)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 5839167571) (lf 140203773485231)) (node (node (lf 2214846487) (lf 1916935) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 136903762043081) (lf 3162371))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 15705112648) (lf 127005338443943) (lf 127005338443943)) (lf 954873085387358340) (lf 140202699579599)) (node (node (lf 12013756563) (lf 3490139) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 129206375243971) (lf 7047274569)) (node (node (lf 7969822186296669536392) (lf 10200743941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 14430134419) (lf 203416228479026)) (node (node (lf 14966579355) (lf 13422362641) (lf 14966579355) (lf 14966579355)) (lf 516155) (lf 51133398278171) (lf 3178761))) (node (node (node (lf 1679493) (lf 3277117) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 139652339056726) (lf 101716168335525) (lf 101716168335525)) (lf 113812943986883) (lf 193520221159456)) (node (node (lf 117108257235091) (lf 3457381) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 990906280989769924) (lf 7047028777)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 101716906541208) (lf 121510599237829) (lf 140754200363192)) (node (node (lf 1335331) (lf 17046683665) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 122610245001371) (lf 3358995))) (node (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (lf 8560081976655523119240) (lf 44535120453701) (lf 811045)) (node (node (lf 5838675991) (lf 3506545) (lf 5838675991) (lf 5838675991)) (lf 3557187619) (lf 14966972619) (lf 130857655943338)) (node (node (lf 6241394717) (lf 11274616839) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 12013854883) (lf 109962437656616) (lf 12013854883) (lf 12013854883)) (lf 175926021586976) (lf 139103053766861) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p2460609 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x259c00f801d0e9e246c3dc87ff185d1ec603987b10fb920a607f8828989f1e04626c3ff18971ccc32e4c498a221972623c8e5188b249c4444c438a4e310630985c6987f1d0c37e4c3d82d217aa602cc050ab12f764518ba3924623325b6c023003a14443628b6c971b3004446482992ae008c00f801d174620a42cd895317ba0ef40eb83cb024e2e344b74c3b8e7a15525eec59b17b92fe64458bf890532e8c4ab80f70046007c00e882912a630ec1de8c3d12de075c0938b8d8ff21ecc45185590bde2e344ad4c3d81ee255c5d183cb187720a45eec9530046007c00e81d7024e1fe43fd87b30f6a228c434855907f617b41cc876f12d520a600f801d10521edc3fe8c2e90531d7435c85330b261114011801d1052223c242894f17ba2ef261cc41708e92e8e61883cb174530de3888778986b0bec1924ba392ae03dc011801f003a2e8c2cd859f12a6253c0eb81270ff21fec3fe87b30f6a1edc45188cf111e15642f7895b0a76144432e84830c2211142cb4ba3974630c64b7879712d52e8e4ab80f718622e8c4a94c338a22184432e4ba38046007c00e81d7024e1fdc3fc87bd0f66249445185590bde256c29d8ba30b2130c64ab80f71612184400f801d0efa24943de87f7185f075c0934c2d87521dc2615cc13184530a60b48396905b1eec4164c27922e209a612cb5d11b1308e0118021169530863838c1f8cc61a4a60ec6630d2d306e5dd89529833198c3838c178d761a5260ac61d0ef9304e5fb8824982318fc607c7210f19303623486ae98171de4604cb5d1195301e16e8086980b2294601c65f18031ed44674ac3958624925ffcbfb10cd2ff63ff87b917f92ef6010801d0d721ba45de4bfd92361d3a5fdc92310792d7e5af877897f3008c00e86b916b52f762cf8bdc97ef248c46d4bf59552208a5f9c8d50ffd2fc6397865e96c32a1c3838b6097df2c4c4654bed97be1d325f5cba50efa257c3088be988d216525f3c4390acd2f964238be3924e21925eec75d044a2c6c5ee4be18f6a24525afcb5f150d200e48f880297bf245448b886897bb257c374822f12852f6e117895e97b31ba45b54bd78efa13cc3bd4bd58bda0e643b74bd3861a0e425e8c07302aa1f54402c92110092f3e35c8021003a2f36176825c97970ffc39a865c97932f0441d4bc7899217a25e2c74f16be1df25e1c70d0ef12f063de89250ef92efe1d48390977b09644a14bbb8046007c5db4bb98e620fe25dbc51f0aa92ed63db882897671cfc41d892712052ec631a8baf898e17aa5d6c7bd124a1de25d5c59b0ec52ea62cd8760974f2bdc4924b258046007c5924ba58e0e1dea5d1c6110ef92e862998592973f167c3ae4b9d955220ea5cdc7b311cd2e6630b877c972f18442c84b21964209625cac6390b2d2e4e1d4876c97232d0c4234b8f8e0a1ac2422c7bb10892e3631b8790970b2e144514b8b8f7a24943bd4b89864a2e1e41e8b858f662e0e489874e9703248c41e832496ff1ee44544b7d888a164a5bdc55516f3237c47e88a696ef0c945bac8a916e723544214b7191162dbe49188a296db1c1c244877b16ba22225b5c3590ec52da61928b678d0e2d9656a884096c71c1c3a98b618ef62d7e4888b5d924e24925adc51109112d663a98b578d262d56589891096a71a1c576caed0ea12d4648a891711f12d3e31b8596969b11343494b4b8cc61a1a5a4c88f11fa24625a3c77b168b24945a1c7bd168324443a7481d921e207259fc7bd10a52cf617e8b3b8042007c1924b3988d22c8a59bc25d16432c844144b3590562cce3dc88909663115c2bb84f30d252cbe458891712552cb623486b29657243c4424b29889e1212312c5270c4a115c2bb4b27888a1a4a592c5210aa92c8e29985990b252c863db89190ea12c7e3de89110ea12c763a88aeb95d620f258dc4690dc6167c35987410b252c66404883591e220d258bc2fb045e0c9434b8b1590762c4e49388e4962313740334b0f88621a1a586c1990c1a135c3804b0b89ae1daa584c5330b361642583c2fb124a24ac3de87b510762194425832307f604741a74aff8a0a2bfa582c7230a0a021a581c29f0e052c0611e86e50d652bfe170808695fb19c400c4afb85320e5a57cc69504ae239457bc92710452bd61bf876e95e71d141c185e495e30a3c1c94aef8aa21114214842695db236c575c92312252ba6083810515352b9e4268ae591fa23aa571c7d300e52b8605d874695bf0f84320879495bb0f1c0394adb8f8e014a56cc391038a179256bc1690bc92b563db88de95a703fc1a74ad188621542567c22f06992b362bd855315972b0c4564ac98f6620f41914ac78cda1d1a562c0cd0aa52b0e3de88a095831ef44568576957f150c2a08018957b17fc0334abb86260c5400c4ab98f2e1e4255bc7d5156b014c3d287c88f3f1e7c0024ab38ce613243804ab18ce619d400c4aaf81aa2ab600280530f3e247c3e34aab869a2444554c927108d2a9e1d58770954b131c31d85e295470f543bd4aa188d2163a54fc45f153b130c2134a9b846a08dc54cc00500e61e8c49087d4952f1f540394a959206249c4884a938836106437d4a91847a1aca547c6cf0e992a363a285370a7203ac00c8a8b842e0d02544c0eb0ad52a1e361874a950b1b0c50d4a838d86292a540c6cf0d7629b253fc027016606240b5807500cd) (ReplayFast.packedGroup 6 0x354408b4d53939203dc28f857b16872d0c4564d51937203dc4e289c90a3e0254049807512f2046417d8013016202e405d814306ba26d4566884f0f7222d42bd4acd80ee015c1a8834f045e0ef41e583bf13a227844de878f072e1c5c15146e1812a024c03a8979159a1b844ec811706b6050a370c0f71392147c04c8095012601d44bc857b115a1ef445089110aa210a408b814306ae1d444da86b90dc212c44e04acd81ee2724062851f1599353e02c80550b9e18226a6cc2b1221352e06280d3067e26e26a4c51f1a51351e03a8055018205b26a2c2fb06452cde59b88b49a870254049807512f204ec05e81189a83034c6908d3f914203fc3de88ad0af534be69783229a7b01e403b80570f1e1e343b6876b1a7a0df41508203040a32ac37d4d3d80f2016437f86fd0ba210942654d3b80ee01d469cc3a907c534de28f85509a6b1444699c6130ca934c65ce834e9a5f30ac41d4d2d8a8605aa695c445095534a607f857a9a4f1c143c64aed8daa2bb45874d2587321dc2691c3590ebd348628f8552952b1cfc54a87509a3f075c6244d1d899a17aa68dc6770e8d346649883fb0f771eec4374d178732031419b83291371345630e877899d31ef44818ce89a27167c2d189c11362075c6474b5b88622d6a688c44f0d2d343e35c874a9a1b1b5c3a54d0b869a09341fc4d09885a111c2424d078a521e7a682c6110bc5340e17c8d0181fe33fe1df834e99fb1a142a84cfb8bda1dc267cc5ed085215b267bc22f0d2d33d62fa8cf38a4614945564cf1861e0c4400c4cef86661dc2676c34f024a33ae42389270fed33a6181873e99cf0e6419e4ce58f2e1daa671c5fb0ed533862cf859b138210c44e24cdf87960d4a067c1d1019e048266ec0051036336e49087a299b3075c2004cd783aa2ade55b807299ab03fc2be4cd381fe0d42668c2fb069d333e0e783c907fd2c7e58f88e4999b147c4e44ccb819e0c8a5dbc0d3176d33261cd83fa998f0bf41cd8320998b1b9c3574cc384222c3a65cc6110c2e32e2660c27f136932fe2cf85ab139226c465ec51f1977034c2a94cb98bc6273265bc3010f3f1e843cf4cb5889e15da659c74b01a632c648d8b7f0aa532be0698322995b12ac4e04bb18a762ec2655c7470846326c2ea876a99530f143bf4895923e22521dbc41909aa11021dac3b700c20ed2653c5350bc932963de89251545328e05d8112994309043594c9f84821ac264ec6d1150211a45204c9b9616132a21dc4dd0875326626e8440992f1b4436989fe992b1aec52b4c938db22912648c6d912a1323e0208126991b297c2cd8a52991714ec2f585e30b2e02e4300816a957b180455e4c8988ce1aba5d0c59d1741321e3088c60990b1ecc46686589907244c3a64c8192562f843a54c7f91fa223a3dbc8270f6e2e244a34c7d844a1ada63dcc6f177531ce3098658951b111435b47b7951a209c3ee893f18e61d3c48989190f661edc451888f1776254c2d38829129d31e6112834c98ef0f5460a4b29804600743648b2898e71f7449f89570b4231cc4a74c75857e0ffa639c8270e9e24643db888f105131c65b7891298df22a459bc74d0f72246a546cc6f104e1f7449f80f7127224cc00d874f1222244c48a87bd0f661ed449288a3119e31c45dd895301d604fc09e8b37009e2a342b5856909ba064c033821b068a0ebc4b54b3798de1f7449f80f7104e1d3c48987b3114624443de8925122a1ed44678c711776254c075813f00922cda638c0f70046007c4ab8c7112a61554592851d12b6164431b861118c225ba638c7dd127e03dc0758533027a15a42c881c90bda184432c4c6f904e1f7449f8357166f2cdc4a14c6d87961dea635c661044a1ac259bc021003a1b741768b3698d31ee44704c6386b61d82618c35b0ebd306e33686ae97b71ae43718bea904f259c6188826979f0e643b648278fba24fc413894718c6255c5ed8021003e0d744a182fb064a20f442187b30f7220944548bcf0eba16a460d4c638fba24fc2d187610fba24fc2d18827128e008400f835d12860bec192883d0f6620945e7875c9863259c6188c6298cf1ef44928c149863209c4a38021003e0bec192883b0f7a24946188c658c3a3182631c96712ae1f7449f85a3104e251c07b8021003e0bec192883b10861ef43dc89251152008c00f8c63161216444a9851d0a76155c2f7895a98c718446188c6187961df262fc61d182a3176597857698b7245c4584c2b924e22b25fcc511114a2ef66008654904f209c3ee893f06b62ef45edc75f0ec216a42d58953129e2eec45187b317f12ef64138c2b0eaa1ae43ee893f06b603dc49c89330042007400d8c5b12860bb412e88250f66228c5dd895301d604fc02786e317b62ef262dc6b90dca2f644af894f18462fdc5fc4c2b98621f7449f835b07961d8c2d4895317762b0c60a4c2585660d02413c9570fba24fc1ad85a30ec230c44ab87dd127e0d6c2d188270ec52ef635c86e318562ef25f5cc2312bd209e1e586b90fba24fc2d180f7127224cc010801d003630944a182ed04ba208c41387bd0f6a24944348beb07fe013c0e48140985730ac4af4c258d721b944af8c23184a2e9262cc3af0ed9315e227869298ab05a40614c53875231462fd87709713008400f82fb171120a6011801d0db62d6a3eec8290fb91ffe1a583fe8fbb)) (q (ReplayFast.packedGroup 6 0x1dc4bc893d15fa2ac43944dc18dea0a8a6dfc211136936f63a186fa9b7714743a34d578b52355a5dec511177a22c26dcc3810e012bde57b813a8dc31b844ee4da78a6a1d1a571cc2b11951b8657186e100f201d42fd864495c72b8c6d389dc9b6f1c1c3bc4cf78cc633da6dac73b0d2936ce03a8979025602c40894db1924a249c47a4daf8e5a1bea6d6c6db0e992d7e3838b5e9b5732043bc4da993aa2b1c4e84da78dc201e403a85fb0c912bde2b284a895c71b842f6861100aa016431b860d15ee27646c589c115c617b4370805500b218dc3068af713b2184404c80930b3212bc222846913a21b3c5478663122224543de87b511ca233c349872f0ca92b8e2f686e100aa016431b860d15ee276430886b90e9a24543da88cf1ae627042cc85ed0c221b8402a80590c6e183457b89d91b4e356c4d847a18f4208dc5714da78bda1844370805500b218dc3068af713b21ae43a689150f6a233c6b989c10a660264049807912f224f46d38b230952043421a80190996275433a874704061c026d3c9d90d721d3448987b3107a24443de88e50c6e0254049807912f2016449e84450b1a1184234813b0996031407580df1372006417d832313a21ae433186930e0a0e6c4ea89bd160719d45814af78a6601e44bc8055127a1e5c2cd87610eba2bdc4da835d0dd20d643728da70b2630e423a856b002a03ba6d3c07512f2016449e8113002a02c46c9c43d0ad52bde2cd8d9313a21e5c3ae86b90cc6369c4dc821115ed368617d832095ef0bb411782fb04ae2bdc6d04da78cc61e5c3ae86b918c626c40eb822f05da369c3c787050d2a23943de8865179e10026d3c7971b4734ec3b64d938b3614cc6c28d929b2b03146ca4d93938214443cb875d0d720bb46d188f70f6620f412587611b2626c463189b904220bec6d2cbcf0641368e3cb87370e0a368a6c9c11b06be364c3b64da39a7a27526d0c84711ca0d3434a83bd1b3f1c143c74d9d984e233a6cdc0e5068536661b080eb06c9365e0eb89b09b2b10a42b54d9380b224f419583370e8e15ac20d843c90a7354c3a346e180b2015437088530c6e18226c8c6f5072d363e2d18c629b1b0f2c3c048538dc217b44f089c50c22214a6bec46913a1214e6be88529b171b6c6b98c0198021d2a6becd7d13a236144e08d899ae6361e3d288ca9b0b02640498d8388d21b8c2cf84ae9afb1c1c3bc892512561ef43da88cb122223a46b989c11afa2a1c4ec8d791b03167c3b14d7d8e0e1de449287bd119635cc4e089111afa26e46bf8a8713b135fe1ad8d51136135f6383877912561ed447489250f7a244441d809701260bec54389d91af235bc112822f136a0d7413f89b1041235ee06983249af31ae437489b51aef198c6bac22f0d2935ce288865495872b0c6304d718f7a240c17d873e973708bc39f8695173624126b7c3cb18c235b61a68d6b9256212e48b884a9ad324ac6b3c91711d13596108832116ca2c3a6b1c92f16fe15426a7cb850aa5340e33686fa95df18443dc4add818a155a370c07900ea1b84325485393b21ee63a787a992221e963de892518c11b8602c80550dc2183a3d1c0050f461e943ea8adc8dc301d403c86450ba227144e486e11a9e18443dc8d030f5227643a186110bda25e449e874f15de2aec4294aef8a3e244448987bd0f6622b44518aef0aed214e03b805705421c044ea47a9938a276417c807500f219142db89c90c2217b40ef8313061e26f43a789b90a3e25d449c891112261ef43d98853115a228c2bd85770aa2348404e8107080a035400287a70f52201c0aa89b9077e34fe1cd83749a0727144e4851f0bda0254049807512f2015449e8d031ac6004c18780f31372046409c89b11a7e16ba6b1c7970ebe1d0c4e485ed12f224f44ea8d650e2e274456589c1092a16ac24e84271362358c00c4d658e8601dc02b878f0e060e1c1504d038e8627144e4807712f21d6c68185ab06ba27046b282430a3e2b2c21889d10aa21acc4508445158135964e087431392271403c8979002e07fc23986b315962742681c9c51392147c4d885af1aca26e418689bd1a5235846814d658a3e34fa6b1c51f062226e469fcd3f197d358645a8d5f91aa213a3dccd4f00ea01e432285d30dc218442f687b89aa7004c00a86769a9722bc49189048f731d1c6a989d90f722b1c4ea4c85990a228a3dcc9d1138a272456589c10b56357c4d8875b0dd2075c4da82ed0cb2233446987b30f72228c4368d2108020e646a54acb8a3e113c2188577159615426afc09901263574210841b0955357604c809300f225e402c893d08f611042554d53938a27243a7851f12f224f448889130f7a1ecc45688a30af6348407b80c501862ac44ea4afd92f224f43378afc8dc327144e48d5313b21b8430885ed012a024c6ad89b1027603143a78c711a41356e0eb874f0cb2300660089149aa701e403a805900aa354c32587970c1d354e6a9876096971ae422280990126113c4e084a9085208445a54d5985da096a6a9c6e1138a272428f86110bda01e403a805900aa192c30787971aa626e41ad8d579362355607f81d70af622b43de88cb0cb1354e4e28095012635044d8813b018a348417d88a90f72210c5e783229a83147c6a04d5183ae1962370c9c50c2217b403c807512f2016402a864b0c1e354c4ec87970dc2) (ReplayFast.packedGroup 6 0x165c07b87d700ea25e417c8ca30b42270436d874b1222249c4238dcd069e0ef446d8e458796278246dc6e111b5373629d859701ee0be467f89bc865b2714222832d08d2270436d85110e962464447c8fd111e10c42404d7d80ea0154659c0bf02d50cb63d989c50fae14ec370807500aa17b44e88a87123223f44758747065a005420e85eb1b9a05aa196c9d10d8611143a4897900f211d42d0849513620cb439c8cb31af90cb604b80930d2e089411789b5050609fc19683629c871ccc1ff4e41802a11bc08985969bcf14ec3a34dbf8e0a1bf26becd7d137136a621885589afb24f44bc8cf10e8d1f5e3eb89dc96c7245448b88d3925631b23ebc7b30a761b842c888d313c21f5c3a58911124e211c07b87b30a760f2c1a782f916c636a26abc07512f2044c6518af781720e42469c5ed0dc21ecc29d85fb138a1f5c3a58915122e233c4888927108e21a448c88fd11d6244c49188a30b1e164407b88d3021a2bdc1a783bd077e1e446a3cd4713792bde49e897905f21cf417d83030aa626e44de80c507521d1c1a1842103f60062469c53b00ea25e403c80591362044c6518015017217ac266844503ae197c28889c108d227443a386610de61a4c3ca8733107b0ef41ff47d78db635f44e047b380aa01643048d57139a026404a80930bda234c4ec86cf0f66272429386131b161d2c6f389c1122226c449388ad0aee15ec22280f715ed1ece3708d5711a627643678097012624f44bc80590a66163c2c887b313a2374c237843d0ad61d4406280b112262bf400c89230e8e20f417c81ff061e07e46d989b904f636fc19247b38dc2355c2f689cd13ba234c4ec87d713c214cc2c784450d9e198c543891911fa23ac34987050f2a1e343b487b28faf1b3c30b87d713a222163838daa8faf185c6c589c10d12374c4e485270c2e362c4ba80891b561d2c387870d122624544888923122e249c45d88cf125622b432c877d034201cc3eb890f110a15dc2e1840d08b538fe2bb86931c772b944594e3999021df26c9c4211a770c5c3a34cab92563182469c9dd1aae1b844698e3b13c201dc03c878d0f221d843ae8e010e52274438283bd127a01643b68cab073234ec3a08673137238e4434891705f620fc47483231af203146c94e3d9c4221aa71dc9dd11a6355c4e686170eda0e641e58c61124a249c43287611c730fec1fc81d705da26c41ae89b490df21bc43888d70cb138d64da86e9095d234e4ee8d57139a1b8449e80590f2e278430b88d3139214cc58483cb1c6a163c2228d9713a23614237843d1b6615aa6cbc6bb184235a43be48d393ba27343cb89e10c2e355c2f6852711a631944958925122e249c4588865079635cc4e08e2b0132025404984a9095e159437489b505da0ffc3ab81431b2d234e46988d5125e319271bcd690ef138d629983cb0b1e1d8c35c8445139a185c03c80590efa24ac48b88e91842274423786a30d3e132c37d89d49c6703dc09d89b09c630f2c6684e2f922e22c42bb4d7d8132024c35c86c31afa12ba716c46f0b1d38ae22285769c5312cc37d4e2785da38964968e238e6e388647e88fa9c3f1b1470ec44f1c3714442404e19861a1d1a70bcabb054132ae02b805500f21e5c3b687911a760ecc1be837b19561c0270ac6db18dd384e2938613089e38466b98ae30aed383e18887469c1b245c48a874e9c1714cc2c74b7391522dcc1914e098daa10c4637cc6f0aa1381e3c687051c022744702c44f1c071aec60f4e018e2e27526ffc707089e37f662e87789bf703fc69483cb1ac20d3a2a2c013002e15126fcc34f1bef2aa44504df586961a626f9c73b069937c61a78ae9069937be3eb80729bdb113c2be4de1979e0fea6abc9cd00aa01642f686091aae16742d385a9139227044ec86131b1537764678d729aaf17b46ee89d90b36272429386131aad377e4678917116234a26abc59b1aae27226eec9b10abe17b46f68de10b32272429386131bba245c6ef4ded922a379c48b89c9119e16644e08deb8a2237a60eb865e9bcf244449388ad1bcb149c6f1c6131a5137866d689c09bbf233c6a84ddd8132024c45889150aee111468784aa9bb7328c3a34dd9981219626eac3d506061df46a1cd6b069d300e0eb8c029803075c600865891b7351c3c847bd91aa234a3d9c3bd0dc21d3c48889130f7a1ecc42388ad11b6350c6ea89c90b2203dc1a782f90e760bec4dc8dd70ad60d0c21482090d9e1a1a6ebc07512f203ac07281129bab17b404c80950126149c3098d5b0af615dc6c589b101ee111457b89c09a8717b42ae85331a8627244d886131ab5374e2998aa09ba300540b48d1c9b9f12a44e04d479a8e371e3cb89dc8f6b1ed4062883f0645370626586fa9a8f371c370807700ea015c02a87951b9e0e3c1c88dc302da351c0098dc10e8d370e2eb81691b861d1a6e7c9d9061a0c541898979127a2aec3a287430dc21e543828dc700ee01d402c805700aa373c304816d07260a8c37b871713a2092454389110f7a23944ec89d10d86025c0498057127a088433186950d2608bc22289b5084e09fc21a86ea9b9f25e449e8abb0dc237366e489d49b9703dc1a74dc98e8a13242f5838d1565371e02b80550ed2371c18683ba9b8f1da4370807900b20154307860d0a6a1e543a38dc3002a05a42f583971b8b1bdc2664dc380f2))) (q (q (ReplayFast.packedGroup 6 0x25d404489390c3a15ec3838ae90d29249617e832091cb15445bc868691bb271433186bd0a3e25d40448939150e31bc48c8911085210bc47e8927195a22a647588ad1662315434b488f91ba274435d8663111e0cb43d989dd0bf6271428f86e100ee24f403c80590bda22a44dc88e513c21cb430e87071c7e32b42208a9313a923963cb8da30f2122a635d8663138a147c04a809300ea015449e8059115227843cb8791157e2394656869311ce23ac49188fd114622cc2a9857d018a034c71948e588820edc00a841b0a8217ac3a3838902d522a635d86630a3e0264049861d0e0e2b2c4e08e3f088a32b425784290dd215444da88a918d22d2a458c6bb086212045b88550911f277444787970f661b843c883bd0bda0cb42fd89c50a3e22c447388e51246249c45188650aa210c449248b193ba223c3cb86e10f220ef419688b11146248c4338e07124b27042d58925136122c63d989dd111e1e5c37088dd13a22afc2f6832d0bf622c44e24925979e2292458c51f0132024c33186bb0d261544222844f085227046bc84aa914b075c1fd488f865a27743d985fb138a17b445889b91b8624ac4928917124e22944658cbf111e27026e1c32d11ba27444f08d7f8c3a36da458c32d11ba27444ee87b30bf627144f0861d0e0e17b43bc851f012a024c4958925122e249c45288b11196154c2bd86591afe031408e80f7027226c26afc7970f19355e0eb8cf19b0e1962656c099012611142278dce98ab2ba42be4c45845e1a6257ec2ed0e6d2afe38287070f1a278246fc5d50e8d23764ea86e113ba23744ea87b30cda277457e893d12f22afc2ea8ba3137a17ec02c854108820cb44e2851f11be17b44f0861d18ee0264049892b124a245c49388b1119615dc6b9844519592e8e14f870095fb1ecc4ee85fb11be2754336832d0dc217b43a38afd138a147c3368571127a25e403c8059088231144dc8c55138211cc21886af0aa21c5c4518ba3111d315628f8099012612c425585ab197e11144d888a101fe249c456857c988b24f44bc8cf095fb13242f58dc91af92b3648b88a50aa12aee48b88a49563132437d48df93ba1b8c4e089d5065a1ecc37085ed0bf6271428f84310aa2228c49188cd111e23763cb88db8e2e1e32447c9e10c3a35ca428c91711b90cb63d986e100ea25e44e4853b065a276442885a3111e165c6ed89c90dc20cb44ec87b3111e214446d86e10f66272429d89dd065a27644478597157627443a1866101ee21442cf89c10b4626c42fd89c5127a25e42f68ab10cea02e40588ce10d7e391446f8b0f04122b344dc82fb01a60d3c6fb8558959b2724370832d13b21ecc29d888f0b2e03dc42885a3136227741a1834107321da41d48359137a26d40eb83fb06062f9456648df91b2237c49388fd108e229c2a8873d069d236e29d85970b4601d44bc807900b2236a55dc07900b22bf433687d6911f272419689d910a2167c4bc8079111e10847238474911f1ecc4e4853b0dc224f44bc8747111e17ac6be838d15762acc4ea488f8f66272429d832d13b21d1c428807700ae24f44bc807900b210742668abb137a385c2cf89c10a2225e403c841d08ea016426684450e0a1c5c4f08aa319c21b444928c450901214619689d913ba1ecc4e4853b0dc201dc03a893d12f2163c42887970f220f8c62a87470712223c55d4c5580ee277419689d910a21e5c3d989c90dc21e4429d807500f21e341f1858f0eba1a8c3a18dc30e521bcc2f54a7f92561fee48b87fa90a3278437087b313920cb44ec89dd0a76163c22285910bf60254049807700ea015c02a893d12f201641f583cb1abe1da442887630d7229fc3a386610d3e393c72589d1174b31544964a7f8176328c0a180f3061a0c3c53f8019111f10742f5485193c203dc6ab834f10a221c4498888f174a2742447c445138a36144e085110da2223a6abc2fb060626e44de835b1aad223e447884c9abf1b843d989c90a760cb44ec89dd0bf627142c8858f088a0f2c07b87610eba1ae472d8d850d3e27043a3851108620be4240834f1123357c4484e5b8d72111407b807512f2274472d811306b60d744dc89b505f608bc1a7884d11fa23ac38386989cb7274435c844501ee01e402c80bb0172396c4de8303069e2b9c6104e5d87f62f941a74e5b9ba20e5c3a38e598df217aa72bc73d0aa5223648b888c9ba716646e94e558e0a31b26e5c3bd1b950cb619689c89ca721c44284b5796ae2a1a728c91712561dea70bc7470df61bf426482031c2d2d5e3318b5698ab2b943494c03888a2c9e07b859691b7044c3ebc01501723472196c32d0fae16644e085110db616744d885ed0e96300c48a4339950e1c1c5b1432d93aa236c3eb89dd065a2a3c48c88fd11d61d2403b80750cda2a041f5867512f201dc336824913a219cc49e8ab10e8619843a487b30a761b8404b809300ea01e45938597088a11d434b85a1092a08bc4da828304fe0d8c19c8c5507c52c9e49e897915621d0c3d986e100ee01d405c85eb07c61bcc37c878d0ed20e5246dc7b313ba0cb45478915122e24ac48c88fd11d6391433086e100ea393c4f0879511b61c1436789d50cda1bcc4e88b271915393e725877a9c9b1be41cb4e4b8e0e39264e88e478cda2752722ce45077a236c6e6c3bf13790cb63d9853b065a1d1c37087b30a76) (ReplayFast.packedGroup 6 0x23c43e247a7921e1e9a40ac90f10291fce48787f28fd3243c3f447c3921e1f0a44bc921112d20c649088308fcf24843f3482f923e20ba40cc91f10311fbe48f87ee9023245c40847e3922e1f8a43cc9231209202e491880a83e7248c0f94877924622ea42ac92310a9203e493880e8fb7249c3ed47d1924e1f42438c92711711f7e43887de836321c40d840af90e202ba42dc87110b5200643888008fc323543f047d991aa1f6243ac8d5117d21ce46a88b4882b23f420a42cd91fa0b3239fc90d0e7d20e6485873e9023241c39f480f92061cfa406c9090e7d14c644f8530882b21dc20a480b90e610523f1c87508291f8643c8414859b20e416641f3901e07ca3efc81103e51f6e40681f28363202c0d840af8fc602ba3ecc7e1015d1f463ef80ae80e71f6c03947cd8fb201ca029c7d100a51f2e3e580528f5f1f3402940058f5e00123d6c7ad00091eae3d580048f4f1e9c0024d658db23592574c03115d12a6e0198a9a90a702fc42947d78a861f5a720c0111c8137462a18dd09af3198c6bc4d3d8f2e34f23b2c35d0ec93a261ae8e88977f0c345df4ca18ce23282582c03d16090426018810881b3007c06c40db803e036a109c021042508e6019823888b300d422c445d806a117222dc03508b510ce0118432960319c45804045803a0112021c01d0085011e00e804681af007c06b4e9185563a4276dc0971db530e601e8c38887700ac21d4c9980563262651c0391945146604c851888f700f423d4473807a11ca23bc03d08ed11e601e847888eb00f423a443f805610fa027c037009d146e04c851a8a2b026428a45178132145a077c02701dd03c601380f081e7009c07942f1812e0bc217ac09705e90bde04b82f683b702540ed404b806e012a0eec09503b9013601b804c95ff00f457f41138072044a08bc039022d045601c8114848f00ec12342438076090a08cc039023103d601380f485e7025c17942238052088a0ecc09503b1091601d8244849300ec12444418056110221ec02b0879110e0158442844300a4110421d8052087210fc029043d3a4e0138e929147135445143b780560eda76ec21704360a8a76dc2a905e53b660cc860f1daf01941dd4ed5898e178a769c4c70df53b46263866d0e321bea767c4c70a113b3629d858e9d97105c3594ec998121972763c3db0ef53b1602481429d87089422286b29d8324743a7483f922e20fa75fc1bf07213af606381209d770a5c1c747d38fa601ca72dc44f1cb53ae616582c906993ade1ee8eb58c461df2759ccfb0cbd3ac627e86fa8f9f014c46387ce9d5f189c756c5270aed3aae172828491f723ec47e88d09d530bec07f83511ac215fa753c41d0df53a9611280f706a13a8e3e08cdb99b60012750cc3f071d21fe487887e9d3f0af415d834c9d3b0a741c74e9b87320e3a74cc0c506453a5e39e8d2890fb248443e4e958dd21d7a3b2c6e90b561d92749c0b3031203ca748c1f704413a3e02481389d1b07fc0fe838e9d171c1422286ae9d1301242d581409d0f17b432c4e8581fe27aa741cb2f1a513a062d587629cff0aac1c74e7d8e0a1e5273dc2350cd61a5273cc6e90b3e1d9273bc297072539d630b8daa9ce70a7c1c74e7188c2164a737c30d071d39b6214868695ef0c5457b4e6b8c22163a734c4610b1d399e31b87949cb7396c3494e658dd23602731c6e90ec5398626284269cbf149c5244e5b8e7215f2728c0730fa61efa727c66d0df9391616b86fc90a703044294881923e2202474c91711d21a52719c30307aa0dd25f1c5ed0bf619643098a1887cf07040e28b0887cb0f9c04083e4915b075c69483fb17c622b270bc6c9089e1d2c6a6857e9c0f39444744df785da0f141fc4ddb95d60c826e7c6050c06019a136c26f04da12c26e1c61b0cba13942bb4da380c601941d94d798d7a1d345aa86969a970d0419e819501e1351e1818cbf877e0d32482c9050e7d11fe23f8654980f00ec6034c6987be1e3a62ac027005615aa609ca27144a28ac5f8c52115a12dc6108843111c92d2e299859b0ad12afe26d876a922b269404348eb8382165a211c5e50bce108c26648dd8cc629aa454cc1304b11f4e48f87d291471064266484794ca169451d47d58e7e352c2bb47c7804e00ac2b647b3865a2772370c79d0f190cb644789d90dc21b3c4e8832d0f6617ec4e2851f111e27642f6874b18de244c48a8911086210bc4918917124e228c46788ad0aa61f5430e87c713c11f564ba8089127215dc32a865909ca05ec22d87c9956a220a3e3c7b300ee015c49e897913aa19b438b86fb0baa385a370c32d0f6617ec4e2851f111e27644ba8089127217b435e86630dc22a1c6378919122210bc47e892711511b8644789d90d7a2cdc2f6832d111e1ecc2fd8571138a147c4ec88dd0b6216b422286bd18de024c04c842909562a1c48989231146154c55f89e11222249c4238915122e233c48c88fd11d6115422b86630d121bb4370857b0c3e1f2434a87d512ea022449c87a180a61e843e347d592ea022449c80cb15351f265438915122e233c4ba80890e1601cc3ea89210f922fc4044893903aa014a370c0c5065a115422b86e112ea02540498089127217b407b8575013a04e432c8357039e26e417d8a9b0d2a0d3438283bd077e351c3c94abf93b22a1c48c88fd11d6115422b86630d7a)) (q (ReplayFast.packedGroup 6 0x14844958b6f10ee316c6098d371a42171c2e1847d085e03540668f749e8b3c647a28a5312a6263c5248a47142a29443be852705fa24ac4948c5b102221dc33286670ed617b42e385c302a21e9c44c8f670aed3d1678c8f4514be280c52a8a170efa08442908f4912513d1628f8f4514d2256c4cb89cb140a28643be82111e8624a27a2c51f1e8a288c4a38983136e1df42f7892b125224bc55d8c5b10ee1ef42a88d210aee15ec2e18659086210bc0bd809d1edd3d163a48f450efa3d5c5074f4585fa147c793c92b12522aec62d881110ee2c942bb85ef0b8613ac7a74f259e4e1e4478c8f45144e28d44a58987137628445158a290bde14847a38b6f10ee304c2a88d210b8e170c23e842f01aa03347ba8873185624bc465877d0ef219640d084ed05963c940a94f758aee15ec7b481a510f2054c17f8f738f4e201a7a3ca27145614842f789bb130e22bc46689290aee15ec32a86590efa1de4272819f05961ec43e6888710123dc42e388bd15761c1c7a34f71833e02940ba81529e8f289c51585210bde304c2a8847d085e116a7a2cf191e8e288c50a8947130626dc50c8a170bde14847a28b6f10ee15442e385c3086210bc0a7814b02a23dbc2bb8873125e1df43bc83d706de13b454b88790cce336a7b7cf691edb21e47b5c30915593da633186671ea13d1e17e8f191e8e294c5238a511492149c4c789c312a63d1443b88790cca199c3b585ed0b8e170c0a7815119b61e9c44c8f670aee21cc497877d0ef20f5c2768a969ecf13ac25a4f6596ba3bb27a5c7f31bdd3d1e17e8f191e8e14847a58a0f1366250c4bf85ef1e8a2dbc43c85510d023d0a7b1ceed1ec321e44944f4b9e321d247ab8f4a9ebf2c2c21384dd0ed53d762f6876a9e7f0bf479f83249eaf14842f78f53115e23342bb857b0caa209c04884e5006a14847ab86650cce3d3c45088710b8e3d6e0a58f5982a22ab27a7c6670cca198c01a85511a4210c40668f4e9eaf148417e8f558e7e211449b4f5397f624da7a8c03509d63d3e22d8f4d800a221a7a5c2110a42297c7a28f499326271c4ab8f429e8f3c645348a0514aa147c10889cb132e256c7a18f4592523bb27a1c2fd17f621e41928f418cca199c79fc0d51e7b03345564f3b896a3ce63d388989e6f0bf436b874f18f631bc4898911123610bc5b7887918561ef469086670aee195406a80cd006a02445564f3590f23cce3318a569e4f1e447934f319432184c50b4f2f9492184c5234f2d8cc6184c795ca590e2e295a793cf191e0a3c9c5058a311e52287a793cf051e323cac5138987137627f45088a2b14521b5c2f785210e9639d4489891112362dbc43b8c2b16ba1ef469085c70b8615ec3be865501aa03347934f2b9e0a3c6478e4f059e3229ec4b789ab13be28d452f8f0514a629a451185270e9617bc17e891318de2dbc43b8879085e154c2e38667013e05dc5564f29878a2f2449b4f27834a054c27182cb1e4b201454b4f23952e3c8644b84b49e3f149c2bd4f1d968a3bb249bc39b126d3c6678c8f1b8c2e187452a4f1994be184c5344f1786060d3278ac2910dfd3c4e31f864100213c4627c8503095d3c3e77c84210b253c362878ab69e1728bc1df83749e1303fc2bf4f07837e05b2782c6d7141d3c0e16d82df040d3c0612086b69dff0a7c37e4efd89fe1bea77dc50309fe109a77cc03d0072164a77bc1c3022d3bd627c85189de7075c32d4ef18a0611ea777c1bf02d53bb61ea877c9dd71444020848699ef283c67b8a709dd3190c28386490102070c39686a30b253b9e283872d1dcb02043254ee38cea191e18787468c87191c04186429dc301fc03d864a9dbf14dc76dc6730e8d3a4621c84a89c8310d42544c21838604624d6c66f0d5d26a6187874703f60cf2027c093009d26960038009062d268600b820309961c0a4cec56b032e159a4ccc3110a721d1a4bec013062225f24cac6b10d6e1254378499180c605aa4c6c029004e0d124c4c03d00761ada4c2c6bb140d26062e886fa92fb03944bcc341067e0acc10e49778a6a132426085d1087a159a4b6c5a512bb1b8c3b1493785fa08441904933877e0fe2493c4c9084d248e18183bf045e0d34490cbe507f1247e117825b1a52011248bc53d1c81243e35d8c208033256400c490b92aa242a484c96d1211241e4b48906920b25c4482490392ca240a47ec95111f923c64a488f091ab250446a48c792c2231a45fc945117d22ee4a688ba9173257445c4087927a021a45ac93d1169227e49d889e806f009401b402d926a00b2431c01b10c524360148e90859f0b3c76d404f804a013a025c02500950136012804c808b022c02240438116010a023c08b008d01160178044808700bc0214047805e011a043c937010d00460088086801f003c043400d801a021a00cc9950031242e4c88018921326a400c4907934a0062482c9ad0031240e4d0801891fb263400c48f1930a006246ac97d0031231e4ce8018917f260400c48bb9312006245cc999003122d64bc8018913f25dc00c407d80fa006203dc07b003100f601e8018807700ec00c4037806e0062016c02d0031218e499801880ff01fc00c403980720062029c86300a5001643180048fdb218c3f64073918e01ca3d6c8c70f591f3647887cc8f5f23c43d747ab91e21eaa44dc8f11135207e478881e8f8b) (q (ReplayFast.packedGroup 6 0x14943cf4ad18a4217bc5684fd1940a28042f785210c2e25fc4a182fd0ae20f141cd877d125624a4498884b1022215443b87bb06ea0dcc2e188a502a2053c0f8841319b61fc47e7c109069d3ee630880f716113ca67dc8f2913f6288450c8617078a1df449887bb05da2f3c4994fcd8a5e1e9a7e2c51114253ca67dc836f1f8a3dc47944fcb925624c441f884b0f760f141cd83f9124a093478b4f299e520bf4308861714ca2c247e4c0f71a630f1469889369f8f101422e4fc585fa3ee42a38a050c2e0f141cd877d125624a4498883f109621543dd837506e622940a5815107360bf41fc892506463a7c107883581b20a2441a87ea9f87166c3ae4fc1939e266c55b4fbf842236527dec0f719fd3eee0eb81249f73288c7dbca0f1f6b24dc1cd8bfb10ce3ece17689329b2b2fdc5fd86871b2a0c92652cca512213ec629688789f5f08b41148a989f5b16742b34be397c61d327d5c2ed19b13ea66e7876a9c4f14447134fa78a5e14b40a78a989f4b144451f4fa3912a2b6a7d0cbdd0aa12b0656089109f3f1ef432a4f9d8ed61db45858f949f371c1c6058d729f331acc1128f9787aa3c5a7cac1990c111fd63d587f49f272cbc3bc4f9181a617bc2a94f8f982a22947c6c7bb12613e2e7ae8d729f1308bc78b4f8785da0fe27c2c92b125224c441f88550f763dee1918375114a0fec0ba809f033a055406c87e9100d3dbe1ea834e9ecb21e47a9c9290ef1319e28284729827157c3b54be39eca2442438c2e90e6d0dbe321836718263c64438836f14423d4c506436f9e323dbc78c8c67144627ec4a38983136e287c50c86d70a4e2f8c3a58e751226244443b887918562d74184830b0aee15ec3be84f103560f5c1b78def0b9a10343d34c679e32319c53d8a0f1ee32e1c49b4c679e52282c3a783c518ce2442438cf1910e23dbe52f8a031e52285a7b3c11d0cb121c64388a69140a3ca450c4f6381b21eac3f548718a4e21c45118a2117c60f5460a8f5992563d56181881097c726dc4c189470a4e199433383c5182a24a449788770f7a1dac2f68be30b8e07547ac48718a4e0bf44388a0f1ec625fc4a182fd0a8e199433383c5073630544958929126220fc42a87bb06ea22940a581510f3e1f9479fc0d9064521c617e85270e923cfc7b7887114fa30544958f67102121c617e85271eaa149c3a486610ed6223c7b3877d12e229dc6e7893710761db443882ad0b8612cc3804f678cce1994293892b1252316c43b85770af6171c2e18035104e054479ccf391ecd3dbe2f6876b1ea73ca453e4f3f85fa149c2a38f3f101e20e4465883b10e621d4782857b1ea6084429385c706d624927a9c749104e084417e85270be234a408283251e9303643f487ca9e7f3cfc1ea8a7c9e7f3d4c79f4f458a22121a79fc6670cca149c3a488af119a15dc2bd8035104e06ac7828f5d0caa139449b83c110762a5c4388cdb014a171a792c6e30eb93c16048808d0cb9304e79283bd18263c14513894b130e27f45088a2b145228cc2f785210c263cfc51886d70e9e31bc4898911086210bc5b78c2b0aa6035406688770b8e3dd42e14f3f9abe3cb45138a2b0a423cfc7a1c2fb10f13cfe6af8f2d145628a43098a270a4217bc45788cd0af6196417d8a27145614842f789bb1296203c41c88a110ea154c2e380d51ee23cde3d788089e5b198c5168717145d3c167828f2f1e5a3cc479b8a550a3e3e0a79bc5210c26296c5018957138e264c7a24f2d9e620bf41de8f3714ba280c52a8d5f042214842f78f2d1e92203c42488a11ef53cde17e83bd0a3e184c4ad89971396281453382111e7d27364e68011001a003c45c4f059e0a3cdc5248a47142a293c29382fd0e9e244c43c8f7d0f193cde79b8a5b1406255c4e3899314aa285c10885211e853cde28f8f3713f6287c50c86d70e96244c488891b16de30ac3de85771ede15ea79bc51f1e6e3e0e4ad8997139628145328f4584223d0e3a78f4312253cde17e851f1e6e282c7a28f57901e2d027a2cf371e8a1e3279bc5ef0a3e3cdc7ab4f8187363dfe17689229e0b3c145008a49148e2854528852705fa357c7aa8f7d8cc6292c38b8a4c9e0b0ef47828a5d1406295450b8d5f0422148417e85ef1e9221247bd88a1101e198c7954f7b8aa61544069843113da28e42d5875d0dc62b3c52b4f05877a147c782895b132e272c5028a1914ce084417e8f3f9abe3dac407873f114220ec7ae8551085e3cfc1138e5306993dae3318a610e2e298a782c51f077a3c145108d5f0e0a3dec7b58f79860621e27b5c9b71306251c2f7851f115e233447385770af6195432c84e51ef222845bf88710b8e170c0a58151081a3dac41c4f7b8cc6286c38b8a1c9ef3260c4a385530aa2027408e817b086210bc4f280d7142616ac3f2875d11021e7c35c8e7b08b53c162f7851f0e920bf47ab8a0d1abe3d1443c88390faa21244668b7f0caa13947824f458cc6281c38b8a089e0b25fc4a189b30a3e154c2a880d3086210bc4f189ff0b561d743718df1140d304e78c8c131e8a3c143be892b125224bc55d8c5b17c21ef47a38f790a4e15dc2bd8f6f0e9e293a7b7c877164a17bc2a985c30aa2195432c817b013a103421880911edd3de63a78a5a9edf00d47b74f7785fa21e27a3c74f14c9304e78c8a27146a252c4c38a11145628a42f7877d1e8e) (ReplayFast.packedGroup 6 0x40ce286865c8fbb007c00e87dd024540c64218bf3024540861058aaca03f14ac052857a9f8b20240aa4de181aa0c9a562c5251589350e572880c971713c42bb436f8c5e317461b417586de05d45118a2113f6408450f83c517161df480f89309717184430e8a170ed617b46a189e503ae37844328b8b0eda0e641fd886d0f7a197c7e2859f1e4a3fce3838a1a9a8726e44a4853b0ed62af430085ff06ce168c7f985910e0a0c0c55180f71a8540be0688126a04328841e29020a05b1f4c54b8fdd204a353c2a8842f15b6032c66d502b88621212814c431204a31ba810c9fb0e9e247480fc7bb0eda0e647c350198fa62a5c7ee9019204a353a80cc0d115b53bb6333866519b5342e30e8fea82eb0dbc0ba8d0b141a29f480c89f701a625ac4ed89a705fa4084191883b10862cfc5ae8b7f203e082c77686230c42409c54b83d706e60b143bd50279fba32ec812c5230a4a336a80fc0d305fa16dc80f8a7920420c8c4218bf310762d7459f89db134e0f541ba8373182a1df43bd81a9058a297430886210a762a5c4029025191e048452180f70b3e1642812c1a903a6193c0aa852516ed408e4218bf316fe210463f8ad501a601042189007191e194c24450218422034c17e832510762d74554839f12d6276c4d383d50efa1dec31186211d722ada80fc0d305fa40763a7891317f60844192501b83fa0a8280cca0d05fa3dc453c83c5126e20ec5fd8b5d182a297429d85a3202f2124494834f0efa2e5e07b8b96a02b209412b4d0b82ea0dbc6858fb6a0270e6c7fb50118a3e297a807cb731a4140360aa8374a01716842348592a013022c047825ca00f10c436c85510e722c3a801c2bf0592095a800c40b10f13ffe1cc814506e93fb629280cd1a9d3cde5f088569a170bf41e2839b1fee16dc79b8fed1ffe1dec800861d0c42188c6858925108a24748014d0b8b6e3cdc7f690010c46188430e83c51ffe1dec17e839b1fee342c801c74f05fa268c4eb900310762aa459f834f1e9602941ba500385fa3c7419180cd2005342e488891d15521eec68550039346275c7a5900310913d2e1a78eb91e960422801c85506ea2f441b950018b6e3bb47ffc92b107e3c7417e89310f7624a442a83c507363fa41fc837506e6249419182e703c6033458c4fed85fa16dc4d9897f14160f141cd8fed0e9e1dec3be89130c4618845fd88551e3a0c8c1ba8373019a2f427e7c8cd1ae53cde79b8fcf1ffe400c3bb876d0732400449250039e6e3ffc80150058b3e3c92801c76d073224943d2883a9fff3f2c77686230eda0e643bb8fff20032fec4338f869fff1db41cc820b05fa16dc78e8323019a0bb438783f910ce21541ba83731633055458c82889ffb034c6d44fcf95463ff430e8623078a24ac41f8f1d1252215442582fd0b6e1db41cc832306ea03340698155100e1fcc7e74ffd9e6e3f2c3bc4ffb8b563c927fcc59f09613cde4da89451fde184430e8a030ed62af430085ff05fa0d9c79b87050eee0e6c7f989e31fef034c4528ff597fe0c8a7f9c53b0b4616442c7810f021a05ac2f584fd083a133477c8ff18cea0a5437e4f379fde188c4a189b30b6e0f1479b877a9fdf0f143be8fed92621eec1e28943136616dc7f48f369fd7147c2bd4fe987363f9e0e783fa9fcb03fc4f14f37925620fc78e892910aa0bf41e2839b06ea0c8c04f8f3702a93f8e28f88109e3b0bf41cf8d3181aa0c8a0bac36f1a6205d478e8a7c9e770044006803a9e3b3c7479d8a509fc3010412d4ca5994a1d3a79dc61d14ba18843118611141a29e429a874f12222aa44b589db134e0bf46fb839f194a1c143bb8f3b14ea29bc336834f069a03dc11289950b213c7678e8a789fbf2014418828906ee027c0aa4fd1808212220bacf8519c605d45274f3b8e262ada0baca01131e270c79d86230c421d3c489891d17f621543dd82fd078a0e6c0ba4df784221b5c58e89249a630dbc2db8df714a2283453e8fd10c22187452e8b0901ee0bf46984fd19dda3dee49887bb12522154495883f05fa0f141cd8f7a9bef37dc7c2cce314a537de17e85b719c628044e1898f1e76188c31083c507363e146fb877b10d2219c41f885506460dd41b9809f02ee2f461628bd09f0b0e6c17e892b125224c441f88550f7605d6191837507f222941fd809f02ea0b9c7c1c0d90fd237ba6fbc76d073237da79dc2fd0b6e0f141cd8f850ef93ca627f88a286df3ca41b78a23142a286418186171306251c77685ef0a4224ac494892f102221dc3de86650cce171c2e1865502a2138c79d485b8cd62a622a4c85b12610dbe7db8f2906de3f442a48f1d0c2e3e0c5244fdd8bea2ad27c1c74f12262fec5fb874905fa084436b8f831fb70c942a6c7390a9a1a1a7ecc3c51f930e6c7c345499f963bb430b8a490a9229925cfca6116d31c1c55147fd98fe1ff22a4c6171396265c4ad86210c460bf42a48aa307aa24dc1cd883b15522cfc407834f1d720dd43328667152e029466d45498c2e184417e851d0a922da44f785a31f9216425cecb9d126d2da610880d3064a21044218ae516fe15642188a3b0b3e3c942c78a61088a243a2a4c7390422193c2a58549173e27bc2d1875d0d722da27ebcb6506492e7e10883251082210c56a8bf30d0e323c35c8b9f14752b362188acc96ef034c5bb8cba9fab144457e4fd38a46))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4417083e30106070472e80190b3e165c35184749cbb075c07f8e5ca2cf06dc3c851618f2e1d840138025000e45842d18c21027245960dc81d8a2bf0d6c8af83b1075217b42fd85ff111e019c0038025004e25544a687610b56168c4a889590862147c2a888a116ba31dc4b89161184218f48b1c1d9027145866af879105c20f8c0e081b70271457e4c6876f111e2af28aec35b22b703ac19f515987320d0a8abc57d1c7738ec34b5155988e121a8a9c22f01fe113c366804119aa22cc45b8bb51002394c12d812507e60d4a8a8c45508ae2a628a7c3af0762019a588c76d0ed60ebc1d88b109f530eac7d4514d877e44f41a7514b90f222ba8a4c3bd0721451e2908f90a28b18442bb51438a3e034c5b98554a283105c23d513f8c363c2289ec879109144de222844f226d44ee1a78ac99592212289cc3bf146944de2568a44a26b0e441568396a2670bb436e8736a2631d1c05a8313007944be1a7911507921f4a896c73b064144ae33382ff102144a61078aaca24f199c17f8878a24b00d455a9118a2470c8c5ba8552a24318fc3908794a23f06ec089511d8cde446e3388902a23313bc88bc1af152d44561a782c706a1444e29484470af9444606383010645443e21c90aea21b003c0088038a217009c015856ea213164c2818c38a20f0c945b2903ea20b02440458489137d440e29085c6a20302c407750ffa1f60dca87ec0d320792bae5758322a1f7078c14450f98e1a112c6fe5031803e00744138b3b206224fa87bc801116d43d640190429583147c56050f382a2052c06c50f196fe20e2877c2eb07f143b628f8a00a1d71234874c4170879439e37d90e5883a13f423950e39ace316c7f350e196ea155286fc77921bb1c1c53550db86e63cdc3a650d98122023c39b43d787ae1c3c3bd50d584224022869c035006215f26f0c2fd073e37827f3c44f1f8f1a4c39c85769f6f3f9c54b41759f6e288c4fd8175078a0bb486986110c2e188c310861d1432285c29d90d514261b7c2888fc71c4a1dea7e3c51113f61b7c50b853b05da26dc4c18a230e0a1c3c38387b1143a286c443866d0df61d1c2648fc713ca168c2c880bb11e2080c37e4fc7a1a20104434888d1f8d43562cf858f088a11a450d86c7188b1c1c3bd892b1ace3112869c3c50efa24c43dd892d1c4227ec17689b71306251c1fc83ff073a073c86a86df0a22434c39b50d5878a1df449887bb13f60bb41ff81cf07f20e74868892d1c4224ac61389b71306251c86a86d30e6e3c3486bcab50f820114115825aa1ab26dc4c1894721a71c3c3868ab6a1a3075c1ff50cf8cd608a434a50cd8ace432e20c90c989aa10f2863c5e520d615b2862c3c51149430e2f68d249f6f20d47db50bfa17e24da860c7c30f9542fe5fd8867126542f63dd88d6a1772f4424050b98caa42de0d1865ea16b14842a850b3888e4282858c1d503061962857c5330b32159a856c09d021142ae2ce8568a15314d42fd856887a70f4c54b50a789aa17a2852c08f1265428e29985351e312e96388844d174a30da850c5290aed427e6b98a3a9fdf02447864bd19856222241ac17505fa082c4d9897f078a0e6c41a8a011fde184430b86210c3a2814501853b2026278c2d1859101ee405c1a78bfb10aa394c78e8bd112621dea7f7c39b078a0bf43be892b1252215443b8373050e3fbc50285210bde20442e1866109661c045044f7b827e05040c781d8906b05d41058a0d06ce20d430886170c3a281450185350bf6166c58485e50ad206ec05c906b01d205aa41ac54704160f143be892b125224c441f87bb21023dec50282fd07360f1442a837502a2052c1b98d6f06460b040f488349ef7151c2db8f7aa13b168c3b15099844a306284bc51f0aed3f7e02090969f971b8c606420b85fa3f2c1e2839b05da0fe4434886710ca20fc42a8b5d064624941ba877d0ef62f5c0bb820b0352185c387899713963f7c54b4fcb9f9642624aec5ab12b9426e1128f16a13316dc17e8c610c460f141cd82ed0ef60fe4387886910ce20fc42a8323124a0dd41b9809f02ee082c58c50979fa2121c215845c9543167c55050958c2e3182715c8110cc238ac359509389ee145a848ceef0bd1423e6b98a42a11b2d2c8358ca6a0df41bc2f1508b8fd20362844c50f0969421e2fa80d51a4142160cf834e82eb1e6c0ba50778be241da841c9310f7642061e2907f8736229283ec5111ae605fc32e507b8cea1d1a83cc28706e541de0a585c69f8f121c7e38fd0a0eb08945465073837e030a838d06b0bd141be0df85e8a0db418c2b6506b831202cc077505ba0b61d3a834c1890ad9419e42a8866a0cb01042438fc70911417e0a2905e9e8b00d40178f451315418e06290619a4a0c8a82fcd2506e94176333866515592f4617e832306ea0dcc06681a917a1416e48d87bd1e0941667ee8a96a0af393c52650558f760ffa829c445090d332e17e839f1995404e17e9012a09f413c1b950518086121a827c2870df921c63878870a09b143422584869edf0c0c7b74aab8d9608bc555874ca09726e40068011001e23c2824cd731489411e299856aa08b064c0a14973896a227402989730009410e0d280a502a9120e286844b090541060d7861b152d40fe33186c10d0d40f65c38322a077003c45f5039801e241a81bc74f134540d604e852b0af5) (ReplayFast.packedGroup 6 0x2ccc43650938016001c004819f12920d6c46a865722d625540eb90930d720c344a683bf06b222fc176916f07fe258443486e3111a254428884311fa145be0cf8949001600240038359117e424c3ab86b9061a25341df865705f208bc1a6884d15ca198c60c869512e22424382916f0f19424e32b916b12aa067c4a4830d129a0efc0058009000e0d6445f835b11aa424c8cac2ed0da625448688b978a220104218886916eb2234244419f8cae2dd45cb89410b46464c3ab9093033e25428c9c05b004e00947ebc143027e043c0ec419f8cae45ac4aa80070012002c4848b750a2211f45cb89410b4646543cb89710ae20be449d89350ec60d7445f82ed07963f5c06680d5232623644718bf715521eec47b834f07fe1cdc0cf870d1e95464e108893b126a006c82e8b0ea20f1994333879e9faf084417c8fd723252e5e32b916b12aa2e5c883859f232f10c44a85107800e0024005910711fa424c32b916b12aa034c00380090016465417c86e90dc622fc463821105da0c944208bb52309441e5cb865722d610c44aa4b9785f2195c8b58955000e00240058b7501a6441c4a89195172e1d643aa9061117e408e10890230649418602e802500520a0414282d105e52e5e32b916b12aa001c004800b1212034c0eb82f9220e25442888c050bda2e5c4219060972f1d145f987bd02422e5c32e510780160024003859f21261ba437188bf118e084488351958016002400386570d721b4447e859f21252dd632b8b750eba002c00380090b4623548b589550b3e034c48489510862075c2888f5d1809464e4a882f9042232448c7c431161e0c9439c90e096eb463c4a8865722d6255421880070012002c48482f916ea464446a80d30ed61db42f6839916e615628c8c5a31b4b0d743b04b75a31e254432b916b12aa1ae400380090016242417c88bf04222dd447188451b492dd6108843105f22c3c39c876b0eda17b41cc8b74a31f1ae400380090016242417c86e90dc622fc46382110eda0e641908841045e2ed48c3c2ed04ad46161178256a3071e444b84d2f8a3e034c6978d28a2bf189c6304f278736450a32bc9590e8a016c0158027004a002c00480071e4e17b4484918522be195c3b0856b0ed225544c688f11a8225048bbc143027e06d40ec4657a2be25640038009001624248c28f270bda195c4aa918312c2461c8bb8950a30f46142f6800b0012001c4ae86e311aa1d7c3b4898d1a8223c28c1c00b0012001c4aa9185159623f42d588d50cc6460a32bc5a90cad458e6048d728caf2564003800b00123c9c48485fb1172149c32b897111aa46148c3515f92b2195c4b880070012002c48491851e4e1d148af85fb18aa16a445c88d50a4e461a8afd1850bda255428f915f0eb21d5c849916312a1424e015802500be12b484984b0a2bf255428f805f00b618248c2800b0012001c8af88d5230f0be46fd51838a3e0be443c88af1a5145ee1868948a2ef147c8b1c43117f215428afc9550bda0be402e800b0012001c8af917711e1195e4ac80070012002c48491851e4e17b402d8027004a017c3cb918723060c344788c210cae25543048d410c7618f44a0808707be45943c7813b0e4616ac4638acb12a1195e32b89591e4e001c004800b1212461c3cb918505f21d143a185fb18aa16942d488b90eb6254446a852701fe34a445b8e5306a20d3c11283bd0f1e1c1428384730d66231c22786630d7e38fa32bc95923063c9c0038009001624248c38c210f2e461417c875f0ec21ae432b88c722c617ec2d285a91172254446a8527089e32d407f88b71ca60d3c1de878f0cc61c1471f51638012001c005830d11e217b402d8027004a017c4aa86091a8218f48b189408caf001c004800b12121e5c3b0875f12b23c9c8c38c21230a17b417c8027004a1b8c4a88511231e25542d7917b0272233c0e48656a31f1e5c0058009000e17ec2d488b911aa149c07f8d29116e394c1a78903077a463638b878ea307001c004800b230624228c5c6b10d6e46263718472a30f460c3cb879106f61db28c2c7450016002400386110c3a184c4b888b90f2e357c3c882e123060f841c480870a0217aa8c1c797134a1db25bac32116ea15428c0cac5041e03548bfc42f15593c9e003800900163c9c484517d85da22fa8bdc51f15993c9e672897112b2002c004800722f63c9c478517b8e8a1f1c4aa851f0c3a0be46fd894100b6009c012800b0012001c1ad8c61125624bc62d87bd1fd603dc09c81c922f219642f788b89e4f33944b889590e8a1f1c4aa851f0c3a0be46fd894100b6009c012800b0012001c79388b922f245ec09c813b0eb21daa8bdc745184204640dd85e4a2f31d140ec81b322ca17928bbc61d0a3e006c632892b125e2aec62d88110f7a15dc32a84e51e9d3c9e30e851f1e4e31928bac7191b79397627f85e8934b016c0058009000e269419591611cba23528b9c1bd07c545c64a4830d117545be3cb805b00be18dc8b5916d8c121daa8b5c7450b36315272ec797134a253417c800b0012001c4c6876107320efc72e861122da45ac00c516d8016002400380ff069e213c4398d291fd6149c4858ce3117145ae0eb86110016002400386370b36167c45c895512a217bc6b99169a17a0fea72ec9a5131a25341df83990f2e1d7c3b082f90e8a002c00480071abe)) (q (ReplayFast.packedGroup 6 0x17c2b5910b0a6a18328f3c12319d60d428f2caa91195463e10886d9231d478e8128a96a3c3090c35b43dd87ba0d3c0d6877ca3bf027c0a951dd87ba03ec1a74d4d9a9a15f28edc02b004e47662fd91d78a6a15b242fc7af10bd47562238a98a3a7166c8e8c53318a9473e33187d4a39b394c1a851cb8d6a25828e4ccb5118d471e083857aa38b2aa41a851b98b2e166423a51ad901e24428d2c00b0012001c290851f23593fa601580250016002400386b90d8a469275ac3c31fd10f661ec8eb4a3571c343178780a3370ffc0be83f8a2e30bac75c87368f530cac1fd817f02f63482195c185030234820cfc2f900160024003919b12222aa43d4834f01ee0d341958745126a006c0cf851111fa3af48b88fef020e03ec00c8941232f16842c851718f52002c0048007233624743dd81d507f60e741d091709d7b089402e802500520adc115823705e625144b086e704fd067e3d4919b123a1eec8c18ebd0bda067c3eccd2507f1067e02d8ebd0bda001c0058009232e22e48bc819f2336246c3de91b912aa24ec00d8fdd0fe2244455482f90f520d34112834f01ee30ac8c187d9126a009c012802905ca3a7c176894504fe471432e81cf03ae2a5c4a08109027615c48d585770b5a115c3738960a38b3af42f6919b0f5224743dd91830c9e470e69283fa9d7b466c48d87bd05f2244455487a9069e1f6449d89350036197c32a81a303ae075475e8e9f156e186c8e0c109156a1fc275ed19b12222aa448c8e211d7a0be449d893500361cdc75c91bd89e62ada8dcd1830e8a00ac013800b0012001c62a856d0bf617b445c865f0caa075c30991b88f530024003800b077e22ec18688f107920f1c8cd891317f624448de89552382143c3d451c1879625c419583bd0f2a1c148cd891b0f7a24647108ebd0e6e46fc1f985ed238219723d4c93b126a2a5c3e987a8a37f246c3de89191c421cdc1f9865ea37b0f2c4b8918306560ef43ca800b0012001c8cd891b0f7a244417c87450056009c62a856d0bda46ec40791ab003216642ce89511bd623528ddc00b0012001c33189030e2e25823d4c7d905f224ec49a801b1dda203c56d902501aa083c192432b865625c430887a9233526961e587050f010cae8c1800b0012001c3a1805d120646ec195876b134a1bec380871f236b0e0415049a58016017c8da432ba3760e640058009000e1d0c02d8027004a017c3c291650dfa1bec1c084ff0996253418b863d0c6e0efc1958119134a04e44a051bba3061d0c005805f0eda1dc43c286fb236b13fc2e884caa35b006431b88b8a32f1d140058009000e17b42f791aca307002c0048007121143e631790f8a2f71c8c0434e0d8a22197a3ecc7450016002400387d9020a03e400c89411c1a242c2ce8c549c1b1f6407c8941013a02a407b8e0d00160024003819f120e466c4898bfb05f2016c01380251a9e17b42f788b912121dbc1cc832322f2252419581389c1b002c0048007033e241c3ec80f91282041400c809d015203dc3a291b5233625c44898b6f1a9e15542f788b90c6e16442d091968fb3002c004800705f21d143ec919b12222aa4615834f077a383447e917b121631542cc89590a5615ec308861d230545ee0058009000e067c48387d905f2466c4888aa9069e46ec0058009000e45ea706c00b0012001c0cf89070a2238344aa8525086238548bdc5ed0ed62422706c3bd00160024003919b12361ef43a2802b004e15b42f686550c221e444b88e0d12113af60058009000e067c36789068fb33af44aa852505f2002c004800723362444554834f1856246c8da89710e8a46f48e1857b003246fc2f788b90c6e17940a283bf0fb222ec066917aa3870be48cd891115520d3c75e91bd12aa46fc8e0c6110016002400385ef117224243b883bf15e622ea8dfcebd12aa0be40058009000e067c483919b12222aa48dd834ea37b25540058009000e067c48385ed23773fb44a4830d077e253275ec2f900160024003819f120e466c4888aa9069e246c5f98c2b0e8a00ac0138c550ada17b436789090bf622e41df852f11760c3447891bb0c2600642ce88d503ae3af28ddc00b0012001c600857b237325042ce8018a36f2ad40d68a96a36b1dd40cf879aa3670b2455b51b187b63ae43bd51af853a1bf28d6c7c7121546ae3a2802b004e002c00480070a4e147c45c890b0bf615b28d4c2f9044a469e1e5834ca34b12ac47e51a39fa6203c3408554a343153c192519f96de21e433e8550a33b074c32f519b80160024003819f22d71d3c4835167838a06fc1c95093a2ca459c0ec4fdf81ee072409c4e0d8e8a00ac013800b0012001c2b685fb0c2e22e24d2c00b0012001c0cf8907131b075c32bc3fb1c1a21a20cfc19f1292424c4c6830d00b601741dc89a512e225340058009000e195c8b5895505f224d400d8fdf128a418437286b90dd2231c4a886630e0e46662188aa3125621446b388110d0e39ec8cacfd31027204c1094fdf833e2524849898d061a016c02e83b9134a25c44a683bf0732195c8b589550ae20be449d893505da0fe4491886910ce21944b0884b111a21545ae8f17069e0dd45518bd71d6e0f5c11280f7014a3d2c6f78b1b1656254464885111fbd424e0cf8949061a253432b916b12aa002c004800706b60d6446a88bf077e424c2cf9194a2df) (q (ReplayFast.packedGroup 6 0x67c0058009000e0fec66483992231411e3e389410b16043c9078955000e002c004805b004a009c09d91650b2214ec45c85ef0a3a07240cd82fb126a006c1e5861718c224ac4948931107e212c40888770f7634c41a7834d03da170c8818cc9082602947b98152962f1674823458b8f8e25040058009000e162c907890a927b24445ae83cb0f8e3adc3bd8bd7127a244455482fb1d7224ec49a801b20b1162e2c5897107961f1c4a082fb127624d400580090036001c58b85a3127a241c3a7891116ba2aa475b877b17ae3ae482c4b17800e0024005858b12e20f2c02d81d90f8e250417d8027004a04ec07b834f1092212c729892b123a1df43088617117214ec8b58bf70f8e25048c982fb033e002c004800706ba1d1c2c788bf0cc2111443c89030cda231c10886c10a9a2c5a49ec57112820bec49d89350016002400385a3120e1d3c7f6891116ba2aa475b877b17ae3d2a2c5c7c71282016c0ec893d0b16001c005800905f6067c3a386612306168c2ce890712aa1d3c8d291aca307067c3e3894100b6076449e858b0e8e00ac0138025027615ac07b918312a947b61c891c18f2e0eea8c1c0070016002449e8637234a198431f808700b63c1c0cf9183117647fc4b2518385f64532625ca87120d162e01380250b02162c09d493d8f8e25048c1920f00b6076449e805f24120e648f68c4b12d2168c3cb8d5f0f221dbc57f8ecd0c11312e1d087c71282483c4aa857105f60c6401380250016002400380290e9248343a782e507ea2444554834f069a03dc112813b027216841b0827f238222e429d8c4aa423430402151c18e9e246c3de85ef1fda196430c91c09897094c07b82fb0e9e24445548e9f12361ef448c8ae5033e24ec49a800b0012006c00387470b2e198434f844508ea231c2708693156e06b4625520f8b3a4742906c5710f8e250417d8027004a1d3c4898911123a2dbc55487bb069e0ffc07b81cf027616844a891c10a4a03342188554a38324ec00d91c0a413460c02d81d90f8e250417d89350016002400d8007240a0ef41e383c923e247b43c88795120e1da4382917b118e1b3c543891312322fec71083232412442c4aa8d3124163fbc39b520b950e246c3de891915ca24ec49a801b07e63c3455b86630cba13bc3495209950e246463f891317f624ec49a801b0b4216744a889550a2234c48df854f0902481e2268ab6a40b15c43e3894105f624ec01380250016002400d8007240a0d3c07b813b0b46167448389550e9e244c48e8bfb0f760c8c1fd9029013a073c7ee87f1021148160058009000e212c7298869123a0fe48b5800b0012001c2d1919306ba45f2814c3fb039e0fe42b887c712820bec49a8027004a002c004801b000e03dc09d85a30b421674483895112aa1d3c7f68913122204245fd8aa90fe20c841a681e104a640a28bdc72122f547b60cf805d0016002400383bd077e22ec1c791ed0f29207640e8238a4071eec664520185c20faa8ffc29d07be0e5a8fec13b023230840e08790a3f70bec1e48107069d408649d893500364082698c3a11a61094e1728225004a00a435c825304fe25128fccbdf07f547d6317844b0aed47ce0e4813a99930efc66451ed85b6021c38e82a2a3d715c417d819f0016002400380f7023206ec1a781c1077e44661c888baa0c324ec49a801b20ba1a1a6f1c67b0e9906d60da81189b8b1b943b14c8f99b6446262ac3bb07211f1e0058009000e323c483831902360d8c17d80250052075c3a78911123a2aa43dd87c7069a0ffc11282e504f645f23e3c0070012002c4848c8f120e1d3c48d87bd03ae1f1c6ad865f1b8a242c8ed88b90c2600642998c550b3214444a84dc5878e24ec49a83c9001600240038c8f120e1f1c6ad81d70e9e246c3de865f09ce1f3446283cb12262dbc8f58cbb0a4218ca3e3c0070012002c48483bf11760f2c4b883c9078e0ef464789070e9e244461582fb033e24ec49a801b00be17b43e3895523d643f42f785f500320e6445c8ab50c6e0e3c29d8a970bc61e542708dc48f8f002c004800723b61f1c45c851d0a66378c4ac4c8f801600240038c8f12113a1e30d9032991f001c00580091d0e00648f6859f12a247c48e9895501a6075c17d8ff707321db40058009000e1d543ac9061117e0bb464783ff17e621b28f6c00700160024743801923a625548f882fb23e63fdc1d0879712e2075c8f680f701f647d48fc86590c22185c2c8853b117147e649d89350036232c46b8b5d0f762f5c1ff91f785d62ada8fac93b126a002c004801b000e17bc7ee88b90a76164c2c885030c2218e404382b71e1a2a5c32e8c0917ad47ce003800b00123a1c00c91f123a6255406981d702360bec18c87610eba0d7c3748951086214447fb8bd5180947c60cf805b0016002400383bd077e0f2c45d89710f2e1e3c3c886370c7e1904783808723df0b6c1cb51ed800e002c0048e870032474c4aa80d303ae0bec0cf805b00be04843fc87f717f62aa4191834f07320e6c1de83cb117625c41c887970ede1e442e986089d0f075c17d800b0012001c07f91eb1216476c45c85270c2637ec2bd897118b61e5c4678e870ed547ae07f81d705f624ec00d80d30a3e04843fc87f716de2aa46158cbd069e44547f5857d0bea44925b9c0d316e632f2811c0d3204547a602d802b004e) (ReplayFast.packedGroup 6 0x250417d805b004e00941a780f7127a04ea129c7c712820bec0138025078e3a7c88a83ff01ee47ca015c51512b2002c0048007120e1d3c48d87bd122230ac55487c712820bec18c825312aa00ac125836119ba39f41e3822b069939f617d851512b21d3c4898bfb1a62244455491fb127624d400d8ab699bb147c01380250c36370c7ef8fea8057145412985ad0016002400389070e9e244455482fb00560f1c75e834c8057251417d851512b2002c0048007120e1d3c4898bfb04a6255469885ad12222aa48fd824f1176067c02e8025005200ac1a7834d020a089466e81e1046a0c844b083990dce09fc16782f307be0e3a66ec51f0e9e2444615893b126a006c55b861b0aee45440abc45119ba08e2015c51504a616b423e82fb12b2002c0048007120e1d3c48989550a3e244455491fb12361ef4615824f117624ec49a801b077a055c082834b0d3615dc222802b118e45443358878903b0a2c3ef402b80560094005800900be001c37384ab0a1619542f788b9103a18f431d917b010e253611f86b4903b1e5439085168d370ef43a7891915ca244c5b7819f127624d402e800b0012001c30886130aea410445c894d1a6e1a6c4b0879522f61c8c38b816705460e5a34dc93500361a6c335840b19b51a6e73e869a82af0bec28a89590e9e244c5fd8d310a3e244455491fb123a30ac5b7893b126a006c1a88feb0afa184c820861b100a37bc0ab8b2b103a253469b84051536116a4a6c93b00363f7240ec0cd015d094e28a89590016002400389070e9e244455491fb18561f1c4a082fb127624d42d3895104a20f1c129894d000614ac08283510af615f430d844f103a37ba4a6c74f12361ef448c8c7f12262fec49d8935129a1f0454b80430daa41324a6c5470fce25340ea83f11e7d253649d801b156a0e8419181831c19094e003800b001209441e3851512b2241c3a78911155247ec48d87bd18561f1c4a08319127624d4013802504960d841299041152e112c7438fdf0afd094e18c824b06c2001c0058009049e22ec12883bd0a8e14544ac89070e9e246c3de891317f61f1c4a082fb033e017402d8027004a1f9c4a680f704a604e41d081d903660c8c1c890b11fd30eec30991db11712536003800b001209441de851512b2241c3a7891118562aa417d893500360d44889822719b614ac2bd86110c261e4445c91db0f39094e28a89590e9e244c5fd80070016002412788bb0f8e250417d819f00b6009c01280f7020a04e406c81d903660c8c1cc839084a3002c0048007120e094c128493d839207640db87c583664462129c3a103aa195a128c51512b20bec3a7891115520d3c082834d23f630ac49d89350016002400d80071212476c45c85270c2615dc55a87cb0896111c54b82310f4d093e28a89590f8e250417d893b126a002c0048007077e0e6c127890b04a216a42d3890712a21d3c32b89131232244448e81d5039e2fec63f8aa90f7624941918f17069e0fe404e824d04a63a7c06c87e50fd61f4c3e2804320990946003800b0012093c485858b04a2241a2c5c5150f8e250402d8027004a001c8f48797212647f2127c00b0012001c484824f04a225a418c805d00b60d9c1d9842b8f2e1db2128c31900ba016c1b383b307360efc28a89590f8e250401380250e9e195c48881c9155247ac09d424f8a2a256418c805d00b60d9c1d9839b0f8e250417d800b0012001c127874f12d216ac4a8825110922dbc5fd8d31124a0c8c066890922c21e5c1ae876f117e17b469b842b204109463e38941049e1d3c4b485ab12a20e6c1df836705f6016c0058009000e3c5c112890922c21d6c1ae88bf045e25846b291bb0cc21ac2127c3bf0a2a25643e38941001600240038913123224445fd8c7f155247ec78b858b0b562544484839b124a0bec698851512b2016c1b387c7128224ec49a800b0012006c003916106ba22fc128822b049e413455b458b8736244c5fd89250a2a25641df891115523c5c11291fb05f634c448e87bb1856147c2a3893b126a009400580090036001c01485ad07f20b9474f824d156e251430d827f0aee1b9c22b88c68a2b1f1c4a0800b0012001c82385a3120e1d3c48e87bb0a2a25341df839b1992072490245158016002400387c71282411c2d189070b16483c4aa874f12262dbc2d089510a2a059c56888b88a2b1f1c4a0858b241e25540058009000e411c2d189070e9e14541f0893d12e114562c58081033e0174004839707220a8c1cc8fe9079614544b84fe98f8e25042c5920f12aa0bec0058009000e411c2d189070e9e244c5fd8323019a24743dd89111552066c2b8893b003644641a781c9021240a47ee87f08a2b1f1c4a0858b021e483c4aa82fb0016002400390470b46241c3a7891317f634c448e87bb12222aa448c8e210106017c2d0851512a2066c3208795038e1c1438b81c9118e11d47f48511223210048b8920aa08f1f1c4a0858b021e020418c819f00ba016c013802500160024003813b039245940db81b30b2a111482389710f221e5438291831992446445d83970722312c15183bb12321c5c8f88ae5118e2a0460f51838b161f1c4a0810f004a009c09d81b700b6459482389710f22001c005800910d22f84484879722d5312e0cf805d00b6002c0048007072e0e4415183bb0e2e1e5c62588c6a233)))) (q (q (ReplayFast.packedGroup 6 0x1c00d805d1291094e32f82518e6a1002012c01b1292002c0048007004a01761df8250804b002c0048007003625240cf802700520d041ad88d506b222fc1a18399004a094c00c91d30b3e25544a88c9103ae010428883fb10d221b43fd888d0f7a049c02e848884a7002c0048007003625240cf802700520d041ac88bf05da0d6c46a8343073203fc1298921069d0bc61cc88a4804b0094129c0070012002c00d89490606094645d8909033e009c014824f87520d0a015c42f0aa1009600d8949033e009c0058009000e00a401283bf11760d0c1d48908804b006c4a4819f004e002c0048007005200944258e5310d224743a7802b12d100960058009000e00944348be122d600941a68225069e03dc00d8949033e009c0058009000e00a41a0835906b622fc46a822f01fe258400c8b1b23a225446488b9712a901762a7865e804b0d3c07b801b1292067c013802500160024003802906860e641fd81c90276075c46a405b8cc21d1a015c34106860d641cc8f87117d006e01589710796006c02d805d12621eec49e405d8a2a25640158c6512e1016e28a8959005609444b8401b8a2a256401589710c3a0f2c3e38941127624d401380250036093c129874f12d216a42d5895512a2147c02d8849109e212c5b7887310d224ac3d48feb23ea1e0407b8107156a04e454b81c918e9016e17d87c71282093c015897100ba0f2c02d8027004a0d3c07b8139039207640d982f112621eec88c42f180b6093c01387c71282009417d851512b200ac4b883cb069e03dc09c81d903660724082834d23f6094c3a789690b52255428f85ab12a2017430e819f127624d400580090036001c63b878111763ae41c89119073221a441f8c5b064247d42bb81e123a9094e02e802b12e20f2c3e3894105f6016c01380251222247455487bb069e03dc09c81c90f8a0762127c51512b200ac4b8800b0012001c12782530a2a256401589710c3a0f2c3e3894105f6002c00480070b5216ac1ae875b12aa254445f851f19220bc41a7834d020a08bc4b084310422162c3828781125624c44288abb0f761ea4830458b8d6a1ac422286610fa90bc6427884b10e624ac65a85770f02258422287050d69094e28a8959005625c41e582fb044a0d34128c84b00bf24ac632405d805625c41e587c712820bec0138025001600240038251010207040db813900ba0894121834d06ba394c760890680bb09440db87c71282009401381c10272020428a8959005625c402e800b0012001c02f82f106ba093e48380878e9e24445ae8c6480bf09440db87c71282009401381c1027604e40cd80830a2a256401589710796187417d893b126a002c004801b000e093c4a880870b520d744aa88bf00be147c3828781125620fc4258c5b1a620d348fa822b156d094628a802b0f8e250402d8027004a001c0ec811907d6480409d8139010a0b4c16e805f849e017c4a8408792a200ac4b883cb0a2a021a127c51512b200ac4b8861d07961f1c4a082fb063200940058009000e00a42d585a7120e0d844aa874f04fe147c48886e716ba2aa461588c70f020d34348857680bf00ac4b883cb0a2a1f1c4a0800b08fa11cc02f894506ba021e12885ac80bf11f40158971079614544ac831900160024003824b19220d843ad86b5118e113c622402b8a2a25643e389410632009c012800b0012001c12788bb0056094c02f884d109e3884439858b12aa1a6c28f83df07c2021c08c813b027216ac1ae87590eb6254445f8243192230843c686110a0632d48e54c218e0a3f524b2c5110e6d162e01587c7128216a42c5469b8d360c64003800b0012093c45d802b04a61f1c4a08027004a308409d89650271308634d808100be394c48e80070016002412788bb0a2a0c6461081bb0f22312c3ca4965833e017402d87590f2233740df8c548d37017c42788730632001c0058009049e22ec01582530a2a25643e38941004e009408c813b027216a42d5875912aa25443c787910a3e45ec30891c880bf0c64003800b0012093c45d802b04a61f1c4a082fb004e009434d813b027216a43ac835d117e3594484805b00be25943b783bd07be0f84304834d010e18ec117878d0e4225826b2c319000e002c004824f117600ac12980270f8e2504012869b027204ec2d5835d117e25442d489550eb214544ac91fb05f624ec49a805d00b6006c1cc83bb12ca0ef41ef83e1069e0d3404381050456138454b8eed1ac925963c787910a0e3374043871f12c9337602d805f0c7a45b234dc02b000e14544ac831900ba016c08c8c21038247ac8e0879084a7067c02e805b03b206dc0d991ed212500ae003800b0012093c45d851512b21f1c4a08319033e017402d8027004a241c3a789111236247455487bd0f7600ac49e83bd04a6242c88585ed0d3604ec0e481d9036619647f483908d3700ac003800b0012094c485910b120e14544ac874f12222aa448e87bb127a0ef418c805d00b630848f583bb0ed21e42129c00700160024483851512b21d3c4888aa9123a1eec015893d04a630ac4898bfb05f624ec00d851f1a621a6c7f591250af91a6e28a89590a3e001c0058009049e22ec483874f12222aa448e87bb005624f412991fb12361ef461587c7128224ec49a8027004a006c07b8105069604ec34d81c91b86416432c493d8f8e) (ReplayFast.packedGroup 6 0x1644ee89d50f2e1dc433686750ce627841cc89d1116a11047258cad121e2b944968aa3137a1de4308861715ae2732656c741088a32b44e4858f0b26184408689b10796075c68c878099731d0465c523182d217a2917c2ed0a221cdc47c922d9ace35d2915c88f24531dac4ee52278f7a35ca912c41b0879488e43c884915a53d862938f610f892b867468242817b02f457052218732487e3d987709d4b1d344888aa912262fec17d8097012a024c6ed83230412031413f8ea50275487604a809300ea483a90dc305044e469a90ccb5d1785485e1c28770a42b08943595213952610f2907c141028602c408c520d81d615a2905c6870e760c92753c47b08423a9a737c3a91cdd432654990c8a4130c3419e9205874a0e9c03348f38f6223ca8fec3df23e71c7c3ca51f18dca2daa7e3cb1318563f1a8f6c35906b6012a43ac875125d47a629991e8a3d7150c31c81650bc947a62cd85669f9b14b47e651db861a456a0c3c18702d9069e43b85c322061df427681a7013e05dc16587cd1bde2a5c40487a71dda054c1848878a3ab0eac3b651d38a422a52896c851107e44b434351d1847e1ac28e7cdd31672070c08951cb8c9e195a8e4ccbf1465470600483050f4d46ee33f912ca36b0f54551834d0e0a31f272ec5351cba329a8d7c0d523062f74690489b896a226c40451a59362003c008800d11a9464e17d91cea31f0bec1a6518383aa17d432c5181832a03ba8becf89069a0d3c11780ff13e145ee4fd8a1b1efe28427c4ca571f1228a221dc49d087545b604b809322d709fc3ad827aa143101485051618e621dc41cc8400a28b1ae43a9891b17e6244c5fd8b6f049611f488c89b10b4245844e44b118632025c0498057162245144e886630d7a2a1c6bc8919044a2b9413f86930442243438281fb0dfa27528a2c74906322a3c4888aa9185627543368717181a1ac44e4822506c60bec1a685a7077a27143ca851f22892c462228b1113a2275433687170d5d2c460498099088a12ac214832d012e016433186bd150e244c48c891d17ee2b943dd86870412275413f82250d2a1c143988a9308821dc42d3839919b226c2003c00716213ea60038fa8a29f001c8a7510d800e4432898c00722613cee0038f3a80fb001c03e4ee1800e3b8203dc00700f500e6003803880ff001c03f403b800e00ea77cc0071df100f6003803c9313001c4c44f0f800e3c3a6e7c0071b9d352e0038d4a957b001c55e4067800e019a8b0c74f12220bec28f86e713a244a6331880ea23325d40448939204f034c0eb8c4b024e409c3e08046a0db06640c68392a083460469050218c4e1de25c3c5a701dd1dfe0038745007200f43bf85ed170e241c810874b12361ef482080190b2e2c8c3088d7311f941060038b87120e40843bf874b12361ef44888c2b00fe180c28b85fb117217b401c803d006e149c3098d730cb223f40e4904120c234a446a50618b4e04ea5c3d04d170e0062826c0070e8a41825c3c0070efe181403d860303b201fc28b85fb117217b401c803d006e184c5c388fd2082169425786e9117e0bb409d88d503ae196446b87bb080243441cc83cb0eda1e5c4824b87800e1dfc2fd88b90c26149c2f68743007600f42888d73119e234462d8e21196a231c35986b70d721b94382917d0e6d1dfe00387450e8600e401e876b0ee2413445c8b870f2e24148368ec10796165c30b877f003224ac497852718b61ef489488fd223215da894c007120a1d1403d8039116a16942b48567032a0ccc21c806703b223c407783ab1d1220d445d5119800e1d0c01d8039007a00dc2278511118e197435981c903ae1d543ab814111a92e1e003807d0ee2442c82687450e8601fc4838b870ada445c3808902a22f1354265510b855a46d2849c2b105e540860038743007600f435c86c320412e1e5c39092a09b001c03d8771209a1dac3a28743116a41b43cb8785120e262446386c30e96244c5fd90930ada442c18b914f07621354848510b800e1d141d58383075a17a426a8066a1270e6417c80c506660c8c478506d800e1d1403d807f0f36192c830c59b1df141363a285e515e6411e0c5816aa083065c30485650ac212a2814c2ab05413b060038ec0a0431acc4635003831a05b26edc2fb1bb61d327f4c4e7222d3cfe33687170d6d3b0638287071312231a75ec33f06860d6410e4e878cda1ada318c631079e1e0273ec61d0ca93596217912899bb17ec29a906c99232cc422a84b70fc131d62be84ef0af531c611690030d2931561068aac8657147c2aa8211189610bc192832906020cac5564c4b841e0bfc1924c4581fe04825cbcc710aa92dee28f897181a625124b4c66d0e3646ba4a2c6d908622dec4a24961889e256629386130aed255631c859092a311d42cb41b1829e0f0c0d8494997ee2c3a3e3c0410f8d24ee293893a928b08448c7873b161d250621686650d0d24f630990349277189c2bd493583ae04823e3c44909091f16313877c8d37149c309857a8b17147c2be45158bc6067e28386fa80bb1c7431d8794805306840d1877c804f0b4c179401b858e006a012c1eb03c20c8200dc2bb07f1002e6b0857c80130c1c2928878800f002c0048007004a241c02e801b1292067c01380290d9e0d041a18753073224743dd83f907f60bb40eb894506ae250202ec00b0012)) (q (ReplayFast.packedGroup 6 0x1af43a5891d0f76246c3de891915ca244c5fd8b6f1972230c64880592466277419686610132025c04984a9088a16343498697044a1dc41cc8d17247608bc4da827b0412376c39889b9073227741d48933137948ee4d8839913ba29fc0eb83fb077e26f41d483629a2f0e6466089c512ea0254049808900ee01d402a893900f2050409d80c51a2e0cdc82580f323060c8c04d873d1aca155265ccc910e82164491d8cb8a47b073432c523b99221d042c784210b22043445a867513a932e64d88cb900ea044a915c5ef139932e64ee832d14fe276466089c511861af43a0807700ea01e405c85e5139a17bc60048c38c223244344874100f2230c80c8cb90b1d40662108474997332443448cc114fe01e44ea85b50cea19cc71b88b4918748f453f89d90d7a33044e2874b123a1eec48c8ae50c2232443a0866112ea022449c88c30d261a5422284ef03c2163c2d089b1247608dc80c48c389e648f4342847d14fe276435e8cc1138a1d2c48e87bb12361ef448c8ae512262dbc3088c910ae21d043308975011232e434b84450b1e48ac44188c32476116454b840f0e2615442f78632a47b11f453f89d90d7a33044e2874b12361ef448c8ae50c2232442b887410cc22d4c217923d0d2e1a5422284ef08b2163c9158882a47b198453f89d90d7a33044e28b53085e11f43a5891d0f76246c3de891915ca32442b88975011232e434984ef08b22cac91d82371bdd48ee4ee832d0ee20e640d781a307f532e61648cb9035e068c4ee832d0ee20e6491cc73107f932e6279870513ba0cb43b883990c2225d40448a97245632e44f08795077a2ee2915c5a1136233044e2808912721cbc7ee919d156946e605c85e49edb108423d4c9194fe276435e8cc1138a27243a5891d0f762464572891316de27741968661011224e43b88399192226e41d489bd077e1ea41fc8f6d16a61f2c40a8cdd05da1a540f082129edb2774196877114fe276435e8cc1138a27243a5891d0f760ea44de83bf12262dbc3d4866112322b9428f891118562cc45548975011224e42178f6d061637c27b6ccc1138a10bc4ee832d0ee20ea44de8a7f13b21af44e4874b1226147c3308975011224e47b64c9193ba0cb43b8839914fe276435e8ddb14fe276435e8cc1138a1d2c4888c2b12322b944898b6f1236147c3308975011224e4342820f1a6e155406a80cd0f962b6c3d388950bde324266ec7310fb1330653f89d913ba0cb43a0807700ea01e466e841b198215a406289d50cda19d44e888b50d7a0394825874d12262fec8b6c7710732351271ac22504fd33064ea89dd065a29fc4ec866d13a21af466e84290cc22a1c4898bf70ee20e643438209123a1eec48c8ae500b248942d389b1093a025c04981d722c2100434a82ed044a330266ec9dd065a0264049807913aa19b43398cdd1c6a12ac857847a9c6b277419687410ada159c4ea86750ce622d406f89b114fe276403c866d13a22a1c48d87bd016227042d98e351c97184468f4cdd80ea01dc03c8cdd139a277419687410ada159c4ea86750ce622d406f89b114fe276433689d1150e244461580b11c9638d46f289c89c9733744ee832d13aa19b453f807500f2191485786ea99bb277419687410ada275433a8673116a037c4d88a7f13b201e403b807501ca412c33689d1150e24743dd891317f602cc3a185e90df233743b882fd073226f41cb83bd1149391e0b483949c6f1d042d0810d12a138d6339866d0e8246e26aec975011224e43e58adb0f4e20bc17f881c9a27092413d4ce18d9e2762666c0df0b6532b63dd8faa94ff29fc35d8e4894ff2774447876b14fe272472389d1195a026404980590eaa1e5c4f08e4b0c3a34644958c5b1ace243c7f384451382169491984aa94ff33344dc8a7f11b22d7444789dd0ed61dc43cb83a913c226f47258aa294ff32b46708ccd1372223c3a18661012e024c343820913ba1dac3b887590eaa1e5c1d48341050a27844de80c5136a392c5518a7f1a253336656888f0cc2025c0498057063233344ea866d0cea35741108ce10d0e08444ee89b50ed61d643aa82849abb27244e886731aba270422789dd111e1dac3cb89e11c96243c30e8e369abb32b444785a51aba1d549144ccd995a223c4ba80891272016447088e316fe21146668e35138a45b44e0859f0b5627244d8851f197a034c2fa855513aa277433686750ce622d46ae809b0eaa35943b78399065145b602c888f195a333471a89c511c22ccc218916d1362168c4e485110902113c724516d80b2223c6568ccd1c6a271421888e116660c642888fd1136a391c4ea8cad00ee015c33a8221049245b271ac7410b4a48942b64ccd91c22ccc5bf88d916260c64656866100ae01544ea866d0cea27441108e35138233342cd85a9139226c422785110d2e121c112804122da26d2666c055063238d44e080c5138a03d421885a3199a155271ac5ab0b4a03d2656ce4700b21d044478cad138a159c20d843d0ad20314214922b0132024c03b807500f2274435d89d50cea22d4072904b1b8e278465c8d191256214441f8d672416243c10884451c6948de3248590a46b075c6ec52338836110268cce4b0ef132e63a0807700ea01e402c86110c3a27242c785910c2e32e421089cd099a179433a80b9116932b62a3922b111e1d0403b807500f2) (q (ReplayFast.packedGroup 6 0x27226c2c8c30d6e01dc1b28243002607fc0fa8d4a9abb1a943518d849a7b496c47987b31382021c4f0811b1c0246e2174c08713c2275438b82e91a7a2762174c08713c2275438b88f3138a034c3d989c100aa046c3a491b90d721b9c4da8211151e244c48c891d17ee2dbc5fd8bb5241635ec12b842f0e761cf417e830105d2154c2fa8d5ca373230c04c809300b21abc60684630b6211042584dc1a37212c2479c8f313a9341617d835091e7021c4f087170f662704461807711e6005c23186af1d0e1b9c12148f3810e278438b88f313b21ecc4e08055118601e402c8d05158e14d46e04d0585f249545c8835091e7021c4f087b324b227023d9c7b324b627623d9c08713c2277428886d10f66075c3a9891b123a1ef43dd865d0c22275438b8795077a470a02acd0513821b444ea8d051382144411288c3010e278492b86b7088a496c4ec8a8f123231fc2408431138a1ecc03c80590df61bf420e8473099614cc31b80550bc91c564798714a4b7495c4ea8d3d810e278469e89dca4af021c70089e09b0b230c043925d13c13416461808713c208943d9807700ea01e402c925b24ae213c7298873123a2a3c4ec8d850dc6272435886b30d361c5c222846324c2273478484cd0a3a341292dc08713c2230c11280ff24bd495e04389e11186089492b873d24b62764547891118564974930c44508d215f44e45257844a0d3c1de925b24ae276292fc9c908d2497670086b6a4b7230c04389e10dc6380435852598b4a1b8c6e3875ca4af230c04389e1151e244461589d50e2e1e5435b8611088a11a478489c8a4ab03dc07f8b391391494e1a88bf504b1493e17d8ad2a48b0054077521d9ad21e028dcc4af082e1102829c6d90082075c17685110cba233c613888d04ba1a147e850338c4240ca68cc7c100892d8e3318694916b088c1034087810e26d445a8e0713a234644ec8b631a193c363e9919b15b5381e1e586630d8208bc70386949a33021c4da86d3116a021c4da83cb05da346443588651c422d7439b87810a2218744e08d851391346604389b505da277419683cb0fb122d64ee88b512621eec19683cb19b922d603a807700f242544e689dd0e0a0cb44ea8d1913ba0cb40438775118605d44de86fd0ee20a7c1c088b50e8d346603a807700f242544e68c6518c22724308853b1a3122d62a185411169015603a80551e1a004c14f816a9e1b01dc02b88b502d20a825e5c41d08e9021e1e58bcb13b22a3c488891d16ba1eec04381d707fe1cc4636408793b22a3c4888b5d123231fc36783cb010e27143bd89b107962f5c125897501121c3c63289c90a6616748dc89c11d6e318428887d30c221efc2c7804320a5021e4ec8f0d010e2722786ca8f12222d7412585711e1a27043bd91b991861c1438389d122331b9c6064f0d951e24445ae8bd7123231fc4898b6f0d9e144421884890902010c3df87c111023c345b0845c9e1b10c40448939081e344e7ee855097971dd44618097012a024c03b805700f2223c689921d179626c41ae85a3028649146318b6b0f321b9439689d50dfa1dc419d83a9203609ea5e5d21d1a2627141e58975011201dc03a893900f2075c5e586110c42188c30b89cd223221a446783fb07fe0bac54b8fdd0cbe144478689c10742493a88cc53b0236223c03a888d223214443688431090211142cb91b90225446641f87fb1576092c4e09119249f1ba42cf8b6b13712f2e0eb83cb18c224bc49887bd0f762f2a627c3cb116e316c3dd88cf1256313a90ecd13138a272430e851f243a26c4694805f98b6017a90ecd13138a272428f824b0796022449c811b06ba48742d589c10a221b44218924f114222242a88489008649467ee87c0a49f18744618b5d18561e0465a85770e0a274422286e50d5d344e92789c10a22344c4e49251136216a41ae921ca4a318746ebc3cb03ae2f046d9c8cb0cb9344e4478097012601dc02b805923d214cc2cd8b4b087a005c20b85931b66375c3b182210dca344a927c88f0796230c04c809300ee01d402a80790b4a2f64374904b095e1d8c17d844506ba26c492789c90a662d2c07780b50e8d493e30e8ad31ac23c22926c0c5064603ac4dc524b85922a5a924c72d0df906ae0d5857aa48f147c6375245812a024c02a8143028202c40795243844a463a5c2cb851a6d490654d86969c5338a42e1523b878a3a0c3be4ec787d607f41cb4ea58a821d1a724c70f1d8d2e2e2798b8a95af150c56b4e37879a1c4c3bd4d7d8dbe2f360208bcc9a33230c2f28747061a35f2660c3cb15a532e626485e294ff0bb420049338d6e1abc13386f0918739244ee832d14fe276435e88c30e96246c48e87bd0f761dc41cc8933136232460eb8250926724cc53f89d91982271465c89e113aa19d433988b511863244344807700ea01e42d08e37138218dc9158d8a84a3094432e4cb994fe276435e874b12222d744618d18926732e46488a7f13b21af43448cc1138a277419687410cc201dc03a80790e96244c4888bf7155224cc4e09019161e10c42c980f70ee20e6491d9241209608444da86eb1d4949064ee83a9137a48fe1818cfea4770e6453f89d91982271435e874b123a1eec4898b6f118632444ee807700ea01e44d88d1713720ea44de90c51ab627842f786371399345e87e80d3187524ce53f89d91982) (ReplayFast.packedGroup 6 0x32c0a480ae965b1b9c596527d8e461e528e0c1bb238149ee3118a96a4e70714939527982c20e5293bc2970df949d6232858e86db0db42e35273837a1792938cb311be149be1178235042549b602485b0a3bf172c2e181a923bd49ae14382b4a35b147c18191aca4d3044403d52678382030a139c05504e6012a932c0ff13c90d561ea830306a9498e085807aa4c3073c7f7525f8b3e2f2a92ec23d0501496e1ea925990f224a43c15257a3121ac292ac4c908e549361818a10a453135c2665221842227f290fc1c107c547362f585e3031a05aa8e1c0610c1d470605c816a9fd301543c88fe90f1946e63688e1b8862386a886c055001a44328dac6bb0d252abe291820f155d13d627a84d30a2d468e1db85eb0bc6063426e860ea327043c2c8517183923a228b0c1d7190a32ea8a8c0d31269076e0ec81db031e012409f43bb832a0eea40ec2fb0a3e198c8c9873f10f2451422b8455115e0efc1e383c91fd637bc039810515d21e9c41b820f1039451628f87d50e7e115c22a8e531be144fe16c86fca23f24dc5ff8fc8a23b18fc38e878ca177147c35d844f0862144485d8cb4a2170b84394506385f603fc06981d715a633ac0904ac995922b4a814c055001e00440068908a04712b425784d90881406e16982829fd3070457f4fc180920a0a7d7c2df13c301544f04f75a1a63dd27a8c30323693d3e28f8f4e9a5f092c7a84835863220d2393c2fb1a5d1c9602a818900cd182e39280850e4d181e30380630c153dd680f8f749ed31cec8e04f518eea05d279dc6d9204531560108c549acb00846b24f0f806a454241ac77510693c060198fae93431d0c4d04ea392be3f0274dc40d1ea138062098f689b9b141c77e4dc78e823c3a6e0c0911fd134f63388f00974719d45d14ce185ae406a5e5c4fd1795335e101910a99a707dc8144c898172447a627c66d2239301e02a800f001a00444634bc399122d6a5c7c7170df92d6e02a800d0022003c4c44b1180aa301a4f0c00f1e7527765288a7d1a1629724ecc80111552756062833e93a303fc0eb861d189e342a4e4cc811a29271630e844f09023f1c44449c186261d1a4dec1cf19ad26e62998746936b2dbc69b49b1818e0c92461c2091bb5223e2bf8b2f1829217e3859058903318845e145878b46050a196c3cb160e318204bc0eb012b0d5c1a04093969602c4584408786ba1d8a03cc3cb231d01de0ff824280b308945c74057a39a23ba02ac055111e48a402a80871b8e278202ac05913ba015c03b8079077a0efc4de805513720ea4737830d067a01d60fb821c80ab021c4f08079077e26f41de8077136a0bb44ec805919c21d2c48c8bb512262fec02a89b111860254049807505f6084412b8ddb064a2754112822f073203144e8813902861c5c35b8af70b0e046203cc9dd13b233843a5891d0f7601dc4da82ed24420fe203bc819137a01dc4e289b880ef277403b822513b20164670874b12222aa44898bfb065a01544d8809501260bec1a880f720c604e203bc819137a01644ec8ce1012e024c03b807500ae01e413d820910be27041de89c5209608844868ddb06263a6a4e2c9dd065a30b242fc9dd065a0bec42f49c18126025c02c827b041220644de89dd13b233843a589111552244c5fd832d00aa26c404a834f01ee04e4062832510bd20664ee89d900b233843a589111552244c5fd832d00aa26c404b809501260efc181834d069e089407b827b0272082466389b906761dc202cc9d919c227743a5891d0f762444554891317f60cb402a89b1012e0254049807700ea01e402c89bd06060efc1a6834f044a03dc4ba89b506ae412c663839b1992082410783230036075413f80c5013a04ec40c8b111a7a270240cc0551362271406c85a70fca1bac40c8689047125d648e87bb127334947d9405993ba0cb402c885f985a26e2044c85f074501664ec8ce10e96244c5fd831905f60d8412589c9138a34c45ad8d3d1382016437389d10cc60bec4ec8ce10e96244c5fd8d3112222aa448c8ae516de01544d88975012a024c044893919a61f2c56d80c5019a04ec07b8351225e08d438487a70133114c34940598132024c02c8dc09a7b246463f8ce100aa022449c84310a2248442444b5b85f62764670874b12262fec698831906c2092c48c8c7f00aa022449c8ab50f82010c5888b5b13812c4604389e113ba27648a28b109393277418c836104960bec4ec8ce10e962444554891918fe38844898bfb065a01544d88975011237341cc8ddb249a34f42ce85a7139227048fd851122e21a142408489089639440214d3d812a024c03a85691a7a04ea6e6d21f13b936162d385689abb03ac1a14b4f8a762d3a69ec5390a660462669cd3112ea022449c8c4b064a468c56d48f38086033475147b38fa60ba622b913e80ab01544ee42518dd212c202ac08713c20cb402a8ce513b1015602a89d1150e24743dd832d04a2075c3b88399075237341fd425180aa2744543891d0f760cb403b807500f2412c12881d722c1094602a89d10d762a1c48c8ae50cc61a4c5b1891d0f76246c3de8bf3065a022449c87710732075c128801b114a44941a580ce80ab046c3d989c111e60ba44dc925b13b234f43738a8f122230ac6ae8d8508d201544e4873d01fe498202ad25b13b21ecc4e08a8f12222aa402a846919a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2e186906aa7132a6c1a6538780ce4e1626086faa4f3481493c538385ba0faa9c0c1bb017204629bfc5fd16952c7e35e8b1f16c532e618a839687a7150465c43d187a20f4a9bec5930b22140c80c533b801e4cea9bdcb0f155f2b142ac8aaf0aa1093e186824ea6f314d472e88a30bd14dde98a8342a07b15b4062903ca6eb432437d53739a6e15442908a54a4bb085c92e5371852a1c029b7c30b101d4db638b8794a6d71d0c1a053698a7e04442cb53678cda1c5c60653659186167490653638b3a4d6c075856909ba373c8a7936184360d129afc58f0b2211c4087910ca42307540eb9210a6bb1f04021535b81d62c5a930d26107fd4d662f68cdca6af1bc435a531d88d24c729aac2dd04854d4e1db84aaa69f19049a753519ba62ce4320863f22194d3e31f89e0a4eb166493a534d8ad62674077534b8dce4b5298bc01108d64c5a9a4d01313e14b5639092d4a68f11bc01e533da6724cf29a2cfaf0d654d0e23786b6a68306543b94efb884e3bec267533f990a154a99ec1c50a0e0b8499dc00d0022241299cc507038a0b84007502f83a240ba99bc0c918a94cd629f853d12094cce38d871922194cc640a87caa65f11bc238800d00794cb6008800d001e0062995d2d316b61a7c3a08596a6530e747f753278f3a1e425f6c6dd17da4bea992c19701e14c8e1418281055e0bca990c71d0f294c7e338866f0071352e6a580f100c2087298ec6e70d6913de27b8472a6371c84391910ca633013c0a053179e2614f42cb4c0b9816196a98ac311061e24126a6c51f1a9a1d2a989c5210bde353a987d30f0bc94c4629a8ca7261f178c0b084c100cd4c363a086faa61715042a188c6a61330c463185ab0ddd4c1e1fc8bff06414c162cd8e0a9d770eac75d53038eda1dac301914e9f4317bc2188fa11a654c0649787bd18914bfe10b833ca5fb24c43dd92fb85da4342633c6b118ce1aca461c5331186297279ac3bf06e5378e14d800e92eb373c3b848c38a66230c514897514be0f14367853514aa1d344888b5d173125d629985370a72230c51489751bc6285c367874d1226244442a8aa91e6a4bd61df909a9e6b14cc51487451e6a0e6497a4f358a6614e429b80190e821d141038287077e3cae18183729bc71b3c00c87450a3a1d0417e839b1e6a081c1438df71bc61d34501885712260dcc43c83bd0cc6295c52c8f2b150a3cfc3588b1d8dce11ca4bac5330d9e230c514820912ea285c58e8cc692eb14cc29c85370032085c50182191b9e230c5148975151d3cd617e8df70e9a280c489823d1e694be63a28219075e0d0a6f1cbe1107e0bf46638de310214bde391878ea1b70f1486d52f5868615743b852f3872a06f40b652f1810a0faa977c3991b414bb63b88e55875a38ce1d5806691871d3c4888b5d0a6638cc4618a5f14b23954975c7410df94ba63b683ab1b9d230e2998a5d1c661d3c48c8ae50a7214dc00c85350e8a1d043678a590dfa2e8c382871d1e56326c5b18787044a0e3c73782070732230c50b52e7867a36641a14e338a6614e429b8019053e2962542c7410e421e5428186b68183169c2b384390ad21c94060843511e203a42148145142205c40b58eef0ed6020c2f188a30cea0a543b886fd07321c145428a1f0f2e38cc5114a858e0a077c4db89471c66288c38b8a1b150a198c5a98f7f077e084c32b881703aa1f3a719caa31252215471952e582da019c0de83ab25c70a4c1c740c181824b7a970c78f0f220b6c283800ca5bf037c6c251ed8d7a1b5c503405580aa47b2904c0552411001e02a80069f5301547d4514f80aa453a007c055001d003602a800c802301540084f1380aa3c4a6e7c0551b9d2af602a8abc960b0154582404b80aa012a026c05500992bfe02a8afe80cf015403352dd872a0e3c96dc1bd20054b6628f8f56a5af148c2928a9aa5ab119c35a52d380aa27840068011001e00f435a52d180aa17f42fc8066a59f1d1429b85390682085c01c52cd81d606440c9915b0e8a15a20a3c7cb028e37ba965c2b304414a2602a9288a07301540089038922b015431d863d12294b263088790a58f163477b52c58e760d42961c3cb069d4b0629f8112a57f2d143e2520580aa481295ec2b3257706641dc52b980aa1b8c25584a70b56012a95bced116b54ad62c785970b42044a959c055075a0eac1bf8067157a13042f3503b80aa004481d52b18c2235ca957c501255b14ec2f58b4f0bc64aae0c691c0a5534a9c2c885330a7e03c2953c0b102254a961ef838f05b61e5275fc1c51d7d22a6454903ea54711342868486a54308bc360866304221a1c46c88e3155220b4422834d04ae0fbc190529f8e861acc4d6929d85be090a94dc2ed21a227dc1ad86d307f20e648cd89db134e25ac331822f253628cc18691db067a29441048257104a208c5fb8b1315521a1c34b834d080a3da43e5529b8cc6333c8cd8f17109a2b9434b869509e21c2c55b4d698f0235a45b1521d8e0e487460c52998bf217a294bc61d1bf54a5638086fb05b60a82949c055001e003400888baa51b1bec94686fea5230efc6f8528f8fce1fc2946c67505b20a82945c0550bfe4a268a7876ca50f065c19f4d7f95ca24b46bf52858c3a37fa941c22f0d9a1a5a839c7430e82070c839528189fa1074265527f802e131415141498dca1ac2057cab519b6) (ReplayFast.packedGroup 6 0x266403d542fa5a217ec2fe85351fe21e343ab942f00f625f4a19ca33144250c61cd9424a85f07641f1814327aa506403e81170e861764061542d8bf614d41de879d0f1a0b841f1921f036e06f409d85eb0de650b44cc8ee300f550b65198a79144227dc1cd898ca857030c03d50a789ba429c22143ed86fe1374875853b07da18dca1543ed916a0dfca1681c50ba250641f6542d8a760dfc26e90eb285750ac24e858ea85714ec26e8443219617f42af9428a14f14d486590a7087950a62ca91c10bd522d61bf88b5284f17ec53a5425946629bc7bf8a0ca847198435b88dca83b020c0de88a30bd522d61bf84dd076e326491980150a8222d453a85eb07ca150400b80150f121db4a03d14f1a754f2e4708ad516fe24649ccc74b149e34dc52d533d86064b62946cc990a820edc853c0151c7322d42f54c8194a229749238a78916b06340de816a876b48141a1437f876a38e429a88b50ee20eac1d6837f214e019a45ad4231c724f4c1da928d279650549cc88b50d72320421a890899034f4ca0a86110a6a0ef4865941d0bd21c14283933d0716004438088fd190219843368c070f0624ac6b38c57280e4cb2a11ce3927a64a349e587890c7650863b59028a7974a3471c93d30a6a0ed49cc88b5010a0b841ef93cb283a432c24e848d25be15a49538b230c954a3671c93d3076a4e6445a83d315ae329c03e807f06fe1dc48144e39876a4e6445a83bd076e4f44918928d279650743c585070022184435c843f00fe38e4a0fc6e30e59507637d86ff0e820e2c2f453cb85c22a4c03e528d8bc6179c3a0838b0e0132060068c809dab150c76a800c87d306f403d85430bc90ed69cc88b5251a4f4c1da93cb0ed643243c483e8a7970ed445a9399251a4f4c1f683b5116a4e6494693d30a6a2a9481450c98a6a178c2f290cb27ca4f2a1dac8b527324a349e9853508520b849ea94191526432433084c100fa1274246856927ca02c46538b2307ca039429a92df05a60b641de86b90f121dac1da8209043e1ba45a98a1f0d0e2fdc9c8528d876e4f44a0c941b27ea178c6e6850724660194946541b876e264400885e908821d040329294a8330b8478a928c990324143088c809c73241c71c890499031df46408906a82f2b5ca0285e2a82b003427f92318a8648c26cdc3111b35504e2cb858f0b463222a08c72b16b55026a048a32a81f28c453d8835143d3e267c48a02a81b43c469b540b9462287c17e8374876b039407183b5056a019aa04c83514411f763ee893ea7c74ef45148d2913cd34fe17e8d3ea7bf05d451a50fd873643f259ecb3d12954e669cc93df27c5501e2cd8ef8a80b228c20c807ea7c74e649e9853514ea4de43b593e52152127486593e30bc548869108a10a807039403e5401891a4fce20b8472a7e30d5c19f5399a7e20edc53a93990ed61e249f993d107d5478637291e0a7ff0e243a353fd801a240a9f9d3f1076e22d49f085e902d20e249f9807ca7f3212c66853f388361d1a9f8c3b727a222d49f893f327f20fb29fdc175145d4fe61db93d127ee26449f385e6a7e70edc9e883ed076e4fdc4c893f2a7ef18ec2f193f58a82150c03f53f3a77240a24c8c011001a264422053f1876e22d49f085e314ea4f9c1f253ef90a64fb68238770a7d747049f4c18b0ee14f9e3c4876aa7cb02cc9e753e38f120f929f0c5410a8601f29d8c49b09b2110a9c7c06300ca0ee2848c48d082e10fa45ad38f116a4f4c00793b1212222d49efd37906fe4e729eec757135142469c788b527a6424400753db8b0a11ca9e9c1c5037a329a9dac7990ec1424684893b18cea4f52848c081116a14d400b801326f205ac9e78063279610f26fdc299040d2bd61ef83e1001d22d68488313271e005c1de842908820edc21f806300ca2e8c24e84a127a607140078b1105320f7c9ed8af50dd229d461693dd11692bd60e2800f07be0a64588861117460c4c00986b9276a30b407993dd040e0824111826f15ea046409f8a4d143a29dc9d8874d14b627d428f82fb1bf54ec646e93b095eb14ec2f4879b15e94f763a0877106fe17a29dac6b9077a2e8c9da53db8c221ae437193b3a76629da9ecc74b14e54f4e5d1939914e9424600b801327a61d0422083b700c642442f153d78efa1dec38393a8a7ab0b8489f53d3a71e005c22083b727a2018c00782e10df60f94009816b0bce1e243b58a74a7a307140de85e6a79f06240b553cd82ea28ca688ca5f14e2344452253cb893a15a29e4c6b703fe1d1a9c7d38f278f021404183e2a78b281c5168fc914352e5e5cb874aa78704fc0a0818f01e54f068098a1ea77f28b450d907f13e14ef6514851f144d4eee24e848d0b1d4ee631d85e6a76b18449da53b7943a084450453b594fa4ece71c8a72a763244c5fb8686a5ff0d6497f53af86b20cf29d6ca6f141a2884950c2fb25414eae53e861d14b94ea630e8a56a71f4e3c9d3c08501060faa9d2c61d14b54e8e3388746a74329d49cfc79b0ed54e763b88a74a7370cf41a1835701e14e3e31d938f273212e497653998bce4e5e1bf8770a72b005c375843f0ce2369a9c7d38f272a18ec29a85e30a021e329cac3b727272e8c53a53919092244c3a589f5249e296a9c7c63b002e1e1c9c785e30a6a110421f84d9091a14229c7c4c714e94e361d680669d833b043838c4f118d)) (q (ReplayFast.packedGroup 6 0x1dac8648399229e03149f281950f360ecc72e86370f0a0ac41569489249a49945188a1f120e4b7c1df832317f64e42932d41b25be00341718753044a244c4888bfb15520c8c1a89265142d506e46388f115d62a1aa00c0b100714ecea0e8441076e018c2f185e9290a05ac8e0861119060514009863b0c6e506c38f86ff0ee20a1c1cc81d902764ecc5188a5b149e27d428f83bf11594ece3a589111856244c42a93e306060efc1b8539584d6126ca0e837f1da2525ca5086f12192127424694992936192a4c8c51f14b110ee1b2897884d7126ca0e947704d61bac24e947b08820edc031843b0bd10fb653b947127650a9639389f484d709ac24d941d273d09ae24d941d28ee0dfc31d8637114617a4a4283ed0ee242a43b5818b093a16cc3c28cb31e6e10f437893950e8e08fc0328da3054a0d5c171826b26d50fb6a008441087e264403180650dce1c8c65982f71a7a0fb224dc37f14ea126c3a085350a86326422083b700c6019437d870113924a54a4f8083295e1cb431e9326a95f1c1435c871714fa29e43a5891116ba51cc3bd549f82d6378c28385e693931bec16d870089371ae44e48611093629e4a4f874aa94f24a4630549f92222d74970cc6114f9320e64c8441076e018c03285e920de470477780130b263b9c32582a18dfe0214150449b94ea527ca5086eb091a272431e849b1d9e0dfc9708a79295e1d0c64192d1295a40a2641c6b914ea527ca5086eb093a2724246849b1d9e0dfc9708a79087218f42b494a7190552be53a949f29421bac1bf89c9091a126c76792e10c7a52bc96885d1205252ee38f8f14a95f1ae453a949f29421bac24e848d09363b3c4e4863d06fe4b8421c94af0ad2320e06294bb00ce320c1bf8bfb20521c7c177829105c6098415a924d07320c8c51054bb81c652e681494b78e3e52d6a44807ca95f529c2b294af25a1529e2b480e501da019c814871f1fe201f2970c63d193211041db80630bd23bbc79b871f0dfe1e7497049c994ea527ca5094a70dd6468c246849d0d72382c53c8a5d14de29f438389c8a967085410354b181021cb2a57c21b06860d041cc8357146627dc1df898ca95b1c7ca55c2910df952a60b2807aa94f0dfc99354a594f2528e58f8a6ea9431b9c768866d292e432c21e94750df64a64031871b037e3cdaa4fca7506fe1bc4376848d292e527ca4dd49b26d9527e376866d279a52444cc8908a93b3fc4033549b8cda3b448c6863d0f0a3cfc37e82d716b552663368ed10b1e2ce431c910d26661bf435b829119c1525e3368ed1193211041db80650e0241bc6f19294a92b1c8c11f86b6a927086c19e5491861e4e8a45ac8b526f251e42b4548f8a02228aa46c2ad06851a863a583030d41522e2c980b11df1522633a8de30df94dc633a9370a90f056c0b2948100cd52162f194790bd1520e2f290c90e4a02cca40cff100f551fe52e8a6f196a290a926c2fb249951f652c9471182951ee9bc90a928f306fc9f2497d88aa15da0dac14312fa06d409f54778bc622d41db5475a19610f426e85e2a8e70f145195471878a28baa2fc211144150762fd8c98a7ff18ec31e90289e6f00340b548b58bc6432404188a28d433cdc1bb443b90a605aa1f6c2a505c61a843a3437f87da517c45a837f284e0fb4a2f88b50a82507420d841908760dfc26e84430dd215049ff947114ea0eac1f5946728ca1d1aa38cabd14e9517ea38837f09ba10ec1f6842921d6110421e85350bf64b4424d86e90dc60a5ca2f94590e8619d4a3985d9072a48149d654738dfe0b84a0f8507187b30f403f545f87be0f84a2f546b8a6a4c14a358592a8e30dfc26e9427088151961869464a8cf0b6416982b4a7ff1504a3093fe88770fb421d88b506fe509ca3348b5883610642a0870127aa2a4c1c585eb038a22d2a33c37f276210ec20b84190a820fb4a0e8a75157a0eaca33946d957a0eaca29546787be004431d85090f0e1db2a31ca4d14b2491c539546187be18ec008545b852e1c029ffd3ff0bd510ee1bf945b28c21374a33843b0d7243ac21e86e70bf629d4a3183bd28da51be3a68a78a8db24445ae93d714f9518e968946305c23c542e88e0aa8d718d4886541d838a5072a34c747062a0c4c77c546786fe0fb4a2d94610bf614d43768a750cda25a41f58747062a0c4c03d54658626087aa15c7430cea50aaa31c3eb038207142ca546186fe516c1f685fb09ba43ac21e849b07c20f7c53a945fa0523b3e31d871d1d9d517638e90289d9b18dc76643b5861a0ed2a2dcc9906fd51669ea82970dfa1c04263872ca8af0e2c2f5545583824432a29c79b0ed9001e3cd8006a3ab475455e5451870e0dec15a544f8ba21bec283872c8877157c21d544d9a2a28a2a25cbe525f5512619e8345062203c271cc5411c71511e923890aa88b1d1c771831100f538e600a84c91c71510e6b98a36a883294c511916113f150fe0e286351622004417086b6a87b294428f8a5ca8770c3c1888ef8a7332aec5f09398a873065c0cc8342a86f28a407f89e6a86b0b843c6540fa81e05d4a17ca27277a31baa16c20700f94a365138a53106a285245ac50700210fb645a837f07da1744a0c81c507c50fb61f2837f116a429c94684350aca128424e83ed0a6a50b437486e3285e0b843c383e3243e1d840db81bd02760d7c2f58ee30de6) (ReplayFast.packedGroup 6 0x450aa8fc8dd0e962464572869514d5517ea2f8a0c950b4ee4542939eaa3b08446ed4a858a6a11040328563087e1b9c1119091076e150c135837f29362a1448153b98a6a0edc2a193b904d5527e03e807f00f650429c9c3850bcd2a163a28741291e4e4c7468a851bf54e4e3a2874126d60e5c10385dd0d4a1e5253fca7f141139fe14f83968ac709ac1bf830d293e158c26e856525a2481473f83b48ac7527c29a826b061a30b4a8f9393093a158c3ad90cb06821d1c91881fb12114e4ea4f85350ad209ac616837f2a3a432c29a856901ca30b49c9551d81ca03b4a8e5393921230b49c9551f84d630b4a4f951f093a432c91886eb121214d4a9255278e0a36aaa8fd49f0a6a15a41358c2d2a3e03944849525861a4e8aa8ec30d2a39548e77c8ee0aa3f09aca4f853506fe30b4a8f5521861a19c410b823d1bf5547e2b480e501da0c34375951d88724814033838f05262422a4fcc99293d54061a181370679523e0b3863d291d527e13583b7185a48c49dcd39312114dae1c28299291e4ee49b54dfb9bf6003a9b5c63d001d3b965d1807f05431bec4e4872c84d710a413594f9054250743b883991dca368c21e86e90dc645ec0ba8eef93fa4a845164ee584d60a84a0e876b0eaa1dc48a784d51dca14d4a4290a89dcb0a84a0e826b0ee20ec48a784d519660ebc1cc876b0eae53e421f86e91dca1d1ca42950126d53b9637186e92a2a1d0428e853b293e23747728c6112562044641c303145d0a86a7c826b19060a8437293cd0dc6432c21e806309ba32cc37285352a36158c3ad93a312f13b9630e8a5896cf021477242a184d6320ca7c8b67219610f4031806509ba14d4a8d859b0bc617a48378ee71dde192c00982a110a5546e29a94850ad1546653e951794de2834a83c7071c0d53ee03e9028990753e4135843f0dd2320c9e6549f8dc627246d786fb252a1c042a1941f0106527a655c8111955320e135843f0dc61ba424e844100c642441db8c9929f253ec3a085e30bd2320c4298eeea9f70edc0328063271e53eca835515946a29c47bf8a0eaa2749345198a6f141a51cc11787071ada2a8aa88cd7513f5543e29a948526f2228ca86c08327c9542e5358f7f141136be4e485151b5d541e65994f70686150ca4254f984d60dfca8594f90dc6432c21e843f00c6137429a8cb3290a1d1c2b4869d2a0d542e135879719c632643b554f986fe09aca7c8b670a6a432c21e947500c6137494c863d0c7652147778f370ad2214c38f95078eaa1e3a5b3c26b29f2541c21486b90dd22d9c5195509940e24dc50d55078a6a541c865843d0dde018c26e938f06b232cca42833eaa0f1ba45198a6f2a0b2834a7a9503877e212c434929aaa0307ec4bc54ff9efe280aa7cc26b08521ae464c8441087e0edc37494f8a9fb147c47254f9946653e45b3ca6f141a2884331821116ce24daa7cd38f00c632cc03294f90e8252141a181fb1d7953e603287470a8653e4a7dc21d03ee1c0453a54f980c64e3ca7bc343067a0d6c0784cb38e8a17a48378cb297c728cc53e8a5d0c3a2f8aa7ac22f1a8d53ce5378a5d1c3a290aa78ca3314ba27dc680c3031a0147168e288a0a9df01ec81454ed81fe3dbaa75c3c5144953a62818474a9cf47042f254e5945e20d450e54e3817200e2a70cb3311fd2e5629d8b94a9bf0f1451653a5a74a29eaa6ec1bb0b2d40468088a52a89b2a8ca2653f9a7f224aaa6dc2d5056953662ce8c890b2d145626385149bc7378ca16419f898e067aa6bc61d145150b637e8faf285a1cb2a6ac5e50bd218ec451437786ee0dca59bcb371969534e1df8d3ea9a32bac240834d013a11342248a9aa99f01341b1827aa99b295c69489f0a997296469489f2a99328c4a63ca0b1efe29b2a47c795291e179a1bbcb3f11110b0e1bb837505860a22a62c6f7052a179ca61c15b00cd5306006815f295a019a59dcb3b128d52fe1b08138a97b113c94154af94520efc7c454839496291c65a8a3689371d1478193e087db034c5cb426b893650743b5879b07da020424d826b0e8214d41db94830e02334c2a1807b03fa0a1c37d941d088210fc0ef84a10ee20e64848853b06fe10a435c863d2936179c3768da321260514125831904f60d5ca50d4a11462296c4fa8303077e0dc4569884b10ad52863a5891b17e61f7435089bb144e3cb4a1785f529332d4c998d3310425525e5cb818318dd520e24d941d04d614d41f6939f0ee20e641db86b90c7a179c0a28a730e96244c517830310aa3c2a1f6c26b0a6a11040328063076e150c3a0849b283a0fb437d8701293e4a521f6c49b04d614d41db941d0a861104031816b0bce184435c83ed093609ac29a83b7283a150c220806302d6179c308843f094212743b8876b212214ec28e87410c761e140ec8da3283629cca4180f1066e483aa41c6b90e96244c4888c2b14b215ec07b813b27c623747bc541b96b634f44c4426b893650743b5879b09365074135906f076e432c24e90a9018a020c45184c10ee20e648a790eb03360dfc35c863d29363b342f2948302ca41ac38286f300f603043a381df05f22bac4b389d7146229b452d86630646210441d8ae515521a543498cff276708dc9cac1051e1d2bae575874ca72319d4a0052658a3e48ea135c26b093650741bf86b9272a1bac24e84a1091a4ecc3b884392152))) (q (q (ReplayFast.packedGroup 6 0x44a5d8a74aa7b44d43a19539a8b629d29dbcdab054a174c26e85ed06fe10a435c953d157a17eca9c8b67002e106c22186e90dc6513c9db82a7854e0bd49fd914f056a082446e8a4d29fa29629dbc8dd0d722efc5268a590a3e4edc472553d9b560a9426e8b672a7a48cc22186e3289e29d2a9eca75054a4b44a9c84351b5654f4372804f083615942af86110bda2a4c559819f0e0a0a5c32581c3037204ec847d08f148a283c82989f8a11f513449787bd211d54f615292d11dce54f453a5539854a174c1bf9538aa7b0a942e88a930dfe0a5c135553b939229d2a9cc26b2a6a44d418a8ee0aa6f0ab41715227944a27fca7a8a3c9b5736ac91386370d7229cc308874b12222d746308a76aa5f0b6c16b86b6a81f18ec31e92f70021489e15292271b5617b421486b928c54e660e78a9695e30eac57852279b56509c1524dabaa5e106c00b82a50ba2137421486b915262acc0cf89c90e0a54b4008863d1b56489c94a8061055a514c3074007800e503a913c63d0c2217b414b8abd14fa1de49cc892a9b5754bc15285d1083627240cf80110c7a2a4c38286110bda1ae421a85fb14fa31846d5892f244e2902a97c2a506fe09aca0e84dd0882174c96895352a5e44d2a9ac31305260e5a950d2a1144154ce2d4920caa631dc42f4906f0e8e0e0c823552d8c6a18e4008546b8c72166ca3555258a0e1caa950ca4314a2283479d89f696f728fc5048a59143a29345bd89f297c72f8c53942a5854a10642a080152a4a4a842f4906f27d9549695082a5083610642a085e92287450c3b8549b942a08445004e338ee210dc71947738ee628faa10ca1d149a45444f952a1854a106420d851514e94a16a4a86f0a3fb03fc682514387061d1a6fdc2d105692a16902838e8ee729345358a590a3e32d22b1c28f22860ad228ac54120de14544e48010854b2a1413587731bf60a94950949a854b37ec3b982a5150a09ac2b1837f0d72184479492310bd241bc0b08383070a47f41d5876b0f2e1d543a386612a464e8c100860b250a18d400782e305ca0bdc3749420a85b36c46c6542194ee3e9486e8e259c4a1de2942c3ab00ce10a435c9421087e1ba4535928521ba293452c851f0ef224ac62d8d6710223fac1a48b62a84310e4971ca6b14ee28fc52c90dd1afe315a8fec77314e937ee3b98a8504d60dfc3b88dfb282e526c18992e29bf737ec79495329bf70c4c1c78de3840a1d1a3b9ca8504d60dfc3b991fd15ae178c2f2930f2a5a2bcc0b382b31bc61e5437987469bc7131c13589090cea37ec6f151fd8ee60a94542826b06fe50b48fe83ad07561dac03387970eaa13549189522a3fb0dfc135942d0ee654d41bf826b285a54cc1bf826b285a0a9454284ff1c9a432c37192490e8d1dce135837f1ce61dc43b99524a1230e34380477386fe09ac73987732a652216380838d0e8d1dce2ef9530854b0a948488a8504d60dfc35c91fd285a1dcc4428e4d246217a4837807d00fe0e1437f872d0f0a5082442d52b09aa3954a1688852a6b4e84484477386fe09ac15291fd285a1dcc72687712a6748c44844773a1220dfc13582a523fa50b454285152a6648c415086fb0f0a1dcc4845533854a0dfc13591fd285a177c3b89531872254be18a8908a85b2e8c2ef8e7e9c9b1d0c2ef8e4c9ce70c4c7394885aa56177c73f85150c2249241cb8297053a019c0ca8885285a5052442c907118e22144825249862a0e0403e9248aa4f0c541c08907120a549c37e552b8bd253ee1c287009cff0c4c73f542d8386030a9d0c63d062a05a48ff9414a3fb0a948488a8504d60dfc56b85e30bca4c3ca9684c702ce0a5c8fe838f062653ea8fec29702ce2b5c57982b323fa50b433a8908a3fb059c8fe9028a72708ec17142a5a74209ac54294d502c2059ca958313002642442b1837f08521ae4375849d0942123476693930c2218ec0078299071e0e6453a83ab00ce076421c80f32702287409d952f149e0a9452d552f8e9a244c5b78a4d1a2e27ca9c9c3132726526aa95c26b150a505c79492311205526e2f185e509aa0584033509184d60dfc8488ed112d2526c189829f001e547e0b38396a9374244a4d866d150a09ac35c952b2a3e54b6542826b154e4c3aa95d091293609ac3368a850d725494a8fc6112a3e54a618a8746aa4b2b5c484549b9da20dfca4d8717091a399c239551f920e24147608daaaa3b29cc50e951d14114246542826b21224de40b493b91205523e28185070d6d4ee633889c0a7270a4c1c792a1875629d2848ca8504d6158c220843f076e424403286e7246217a483785e304464a849d04dfb8ce237ec120800ea54318ec9c9874325414e4e48186711bf61a94a0d536b8626527a950c74707060c4c3b88908950b09ac2b184290a6a150c5428ddb087e0edc374936b174623c498592a1117d4dae29a8563150a10fc3748ddb085229ac50e92a114114a1650792a114453b969428a3e9bb71b8c21f4a8584d64ee43b8876b150a14d41db85430e82376c37d87011dca1e149c94ddba772376c9cf514384c20b8a6edc4290ac61d142a1853b150a09ac9dc89030dda1dc41cc85350882018c079843f093a0edc3a0837f0d724daca4781d9072e17743ca87052a3e081c104826f1d8a28746ed9142aa3f1bb435c822504ce3b1450e951f2287293c52d89f505f6) (ReplayFast.packedGroup 6 0x19d477f5585862a4492ac1c71108ae1a4a988d2d1262148ce33984c924655606022825caaff023404783fea79f329c1e9956523ae521c9e7503b801a40ea9c6d5771d764e32abed14f0ee155de1c8838f02c255daabdc0f70241249e3398926845b08b43898b62aaf308bc12d5577852e019aabac03500661a5aab9cabd261d55c626084de9f6f2ad40448fb680eb0aac03a556f8c4640b2ab6cfdd2ad7075432f556981aa0e841945567a3ae169c835556581ca475aab1caa3142155861818d3f19fe06940528a9aaabf1dc4260914eaabb169c544555b8cd21a4a544c535151155660028530aaaf165c24a8590a0a31f0c8284df5889e37d472d5555a616383c46353b18a6a03b49d8554f835a553aaa9c80520855546a448038aa9f068c092554d879629eaa9cd2d1194d5056a0a8ad697c72f8c9fb55279486113c52e54e1a3aa1daaa50c31528db150c3a3544d85f62b9c8d3542f86260e5c1718167001d391e18a8e46a853132421386fb0a0a0a829e5cba3053e081c26386fd276f0b7c39653b1a5a215b21bfc30d02d20dfc56b523388c2109a8e1c5410bca178c0b084bd00cd44960b48ad7226a0e442f592d10332135c307511b8a6a4b442b68b870acd2a7e54f807ea073003481c50fd8e0a3fc2847c745072d3c9e9ea8e9c9bf32f2c2cb4951802244344a84c818ace15b407585b2988f44d49684be3898601fa2e7c4c30021110603291c286ff17ac26b9205054b2f4c1ca82d90545001e15284dd054e001c2e793b70bf60dfc220936d14e92216a708fd088830a9c00386e30dca013c15284dd276e17f429a90cb0b9e17ac22091c10aca157c21e801502d606cc09d90eb260a17ec2f68a7515261c149d5908e88830a9c00382a509ba4edc29a86e3244a432c2e785eb0bf62212003c2a70b9e0a9426e85ed06fe10a435c800726da11042fd941d088615049dd946288830dfc2e79327000d09ae2a0801102ce17aa003c2a7054a11042fd84dd08861b9c5f1826b082e18042a085cf083217ac8e0801502d62e542f684290d72001a5f1c2a528da11025f0c965148911062e782a509ba17b435c90eb088209ac00a8541083217ac0c691c102d62e545f18a930e0a311c21a8a7d289a24ac4978be10f7a1d2c52093a51ae5311e21486b919012f8e26e90eb0a8210642f5818d238200540b58b950d722f8a220c2a509ba43ac2e7837f0d72553429a855f25a2163c62384190bb244d4a0287430881311eaa68535054e173c15292d10bd605a4a9c841b0cda446a55cc851119d110614b9526854f173c1bf954f1bf22ae4aa78df90b9e311c15284dd088611042a093bb0dd20edc2f58601157a005c00a92330bda10a435c8f2702d6020c04082a1054d3c9e2e78c47054a137422184410a824eecaa783b7157a48cc2f6842928b623743a382f9149a296428f940c9bf3311c1db82a509ba11042a085cf2a9e17ac0a28abd0c02005c00a84430942127491990eb0bda10a435c93b11d9a50a48e0816b010206cc376946315262acc14382a905561d1c17c870504963c9c18c824904f60d5c87e8a4f14b627d451883bf1a6e03fc6fc50fda7961c14a17874d2aa224643318c23163e388434381e121b252641ce94a09e4f4f2c079813b21fa293c50f8a5b13ea3c9c51850fda85e1d2c4898919123a2fec7108ae50f764364aa8866318461a4c5b190fd248e28544f5839b18022294665801b224943f65238a1721fa27b2aa8ca4b248e295aa14c6b928b6518a9d8cc47076e0a9426e84410a82173caa785eb0c020054221849d246643ac2f684290d724ec4a14816b01060a84a3153b1988e0edc15284dd088215042e7954f0bd62af49d8923321d60dfc1d5945b02ce1bb4305850900220bbc2b1554d854a1374aa6554f854a1374623954d888215042e791a2aa970f5489c54bf809e52faa80d14f2a0155263a285d72269551e2888a36aa7f481418694f6a88f40e40079447265953e653e833914dd49261178a00988f173c15284dd06fe10a435c85fb2a7e49243ca870521d64c14aa394f9086a29745218a6f2a86311ca795547aa7e173c15284dd06fe17ec96885650a6a10a454295470dd24eb2aa3d0cb244a17ac442c88514e9551610d8340a493173c15285fb0bfa14d4924826b002a106420d85eb02d6020c1508a74a4930a942fd837f14ea4b44924829715652a161da830d05562a12aa1c66318ad55061df8a32aa7f54fc15285cf06fe17ec993553f854a17ec1bf86eb086a09ac9248a74a96708eca5952498bf64b4492487430cea44d40b48908a493516c14b85d9098e54d489a9249072554f601e80390b2950162f59535226a0c54a025527a5a21c042ec9535226a0e4c18a95270032187448253b78dc6110a6d5c2ad0e01173e6d582a50ba2184426e86b9276e18dc31a85cf2a7a1ba43719233054229dc86e8a6b18c224ac6b38b63045e2822a9ec5cf054a54ee26e8442a8d72b9ca7a45cfa76e18dc15285d30b9e0dfc2af92d128d610d413591352a6a0c54a91546b854a17ec6d593b70ba2137487592252a7651aa9dbcdab054a173c26e93b72a7a2af43cb876d075653e400a80170836501a711ca39140635cc28882ed1c462342a9ed3b70c7a18ec15285d109ba54f491984412a760042a9ed3b7054a4b4431e863b06fe174c2e8953d29f2)) (q (ReplayFast.packedGroup 6 0x198c96c4dcba49a372a9b7d57f24d6286c4c18a15128e285c3318d370f524b64217936ea4d70bf4663839b2b5a08241b982e524d5557eb22955f1d4f571419c8abd0bfe1da410d80071fe2592404185171d4e249c03d831106860cf406e82792bc9592610d87952c8f519c1f15645ab8a4eec91995571cce3b8c90f80390172179455e87690436519a6e5d5571b96399aaafd55f0bc54106820890aac4b14d42fd9624ac8744cc5045641a71e1332b1fc5050a02109c03f563d8106020439456398bd64dc4a5452af8a0a4abab1bc461256946168c289fca87714d491985992aae26e42b5899d2876443408780bb01dd58be2328ecca98305141bc4ce9a912530403e40af8f3a1bac19c86b912d6269c4ed8a6f1466198cb1b8a510e962464488891d15ca30ac674870516c61a4c1818e7b046e57bc52e851f08ae11545748feb0c3e02bc54b55efac5e1e42674c6b90e96244433195ef19d158de51986eb06721ae4b1b87050e9629bc33189db134e25ac35c891912222b945548693088a58e452e963b88ae115494856398b323b32b1bc53514661e7437583390d7257bc3c98a5d077a1d2c181891115520a9c56989f70b4e55742b58a21018a58d61cd8aeaac671c74769563188ae5752b17c2e10a7657e4aab8aff255e4432948c30325210ee637e82ad077158b690781b703820502b15c53b0bca06ecaab56298e521e52b13c5f90bfa14d42cc8d1daaae3b348e084611a3958962f184c1194e0f4ca4390c8ac471304a4350c9a19257d2674ca3314a233a452e5621a9ea29b2b0fc44f29ea2b9c941561d87c6399ab0dc3e100f656162a19584ac33135c2f55617944e492478b5615994e475c0de93e4ac2714ac30f8a9aa35b293452c874b235a28ba9b7c30926dd58461de8792ab43273cad089beac1f2af46164c478ba6311ab06c0150999582e232937b2569582634b8349101d5806b008a58ac0f28b45148a25277a32d2b02ca4b148e550c51b5603802a005c2128d3a9e6f3cdc0088d1cabf318dc0e081bd2bf217aa674c51f19d158064f995ff83ae3112afeca33144257ee1cd82fd207957e6aab8df89e6b0a1c79a55f7ab0e01f2afac5350bca4f942b645158ce6132428a4e598e8205a472c8e4691bf19d437e86fb0406237a9d8c061276157ce1978edeabe324445548352abdf18dc3c649278a82249aaf6c63d07d157ae1f08af5002257a6006890aabcf043401c55e58b6212a2ae9c6370b4254f40869556a3ab03a46c250dba1b62b6a665cccb15b5436e62583251fa61a142aa50b98e161cbc85c8a96955f0a5caed8ab312090ce686d8a7b06721bac376879b054e2aba7c2c0cd1ac92abe53895c514462a1c48d8bf312262fec5b789ab12de277c23e824b155e27e48138f84955f2abc52985fb2ba52abe3b58a712b8a288c543891317f62dbc4d5896f13be17b48ea8fed146a3c746638d65155d578e7a684589ea7147c7a955e18ad256648359378abbf14ec2f295570172411aaeec4f50a2e13ec37d55db852e391aaecce550ed9575e16b81fd04913d4e7bb8f52abab115457455a582d201faa29c5350bf6569286dd0db14e6436c535879b28a6436c19c90dd150e24445ae8aa30ed617fc72a8a2eaba714d4ae6c5a70acd436eae6833921b629b4a2983990f36574c3838663143e268c4b38a31078a0bf4551892b125220fc6b3881110aa3064487840f28160dcc05681e905821eb441b90fb1b41574e72a85ff0ed5573e264807c9b0b14d46c250db8f36436c3b58338aadf0acc158827aa3c7130472a50dbab9a0ce435c85fb157a514c1cc83ab0e9a4934489891912222dbc5fd8e2115ca2d7459d956f0e0e1c3c3868ff32b9e273c4cd895f149628b4330874d05fa436c1ec89131fb621e40f191e2a8a7514c19c556fa1b22a8c4c38a2d144e2d8c1e58e7b1b1a08dcab755d1859e0bbc37e87010a021cb2ae7c7050e0e3fcc37e8a2d050e0e6c17e90daaadf2f5cab7544984365122ae6d5c90671572e031957cab931e6cae255c78a2e12a2ae2d28b0ed50ce619c8a7c863b0c7434355c3853e081aae0cd31156d0ce619c8a6eab7f063c0c8833e9cd339a4a1d4b6996d2279a19cc33914f156f62d3920ca6df4dbc56d540d94a6297c808940ca6df3f4c9b7879eab77111460e55b9843a07ec0fb9278ab6f0c4c1ca55b599ea1a1a5b2c68716ca3682ad9cfdb11cd56c616c83909a5b178c69685e6ab5f03146905529851e0e3a7edcbf717f63f6c43c537b9aa654a267ac2fd041e4dec67a887887db0fb402155938f82564a806cabd0ba2174c7e2c3ab052e516c3a183948147198c3bd892b1252214455d8d6710aa1a1c2ac855116c6028c39e85231f8a07843d5831f01aa202480655ad87360fe2ad5c61d147156a6048808d0cbd569e0a28d3eab4b0a9c2b355a38e722ba434b55a18122022c4e3844f090d567e2278f08ab3b08dc5b1537b88622fdc5b7937aab3715642a880d519e5566629a8566ab2f0e9410d830d06793f1639e8525232a07840f18b630eee1c4c1bc83730f9a05e47e25595842a0a5415a559380861222933c4c11745449618a912524ce003293cd27909821c02943d28700cd49e6186927900cd564610d82b4ab1f0bec408558d8ce62ac2a2bd4570dfd562e29d8169062a44945d883972b1318e414e800cab0f) (q (ReplayFast.packedGroup 6 0x287c17e839b077e44ec7538f0f0d26239c4778bfb1ca636848c78209044a081c3b88da32989175655e85d526e1410697a80af07d20ce438f871d20721c1453686630dd628c435c800720823b8c83c8a5b235a17ec55e8a4f288e147c493830310f211144738692a35b0f4ca5485e4a083001c97a80af07d20ce438f871d207229b433186eb1462287c17e904124e217940a28fbd149e46b41df88571a7d49c605783e906721c7c38e903925ea287c8208a6d14b628c41cd82fd0e0a198c35c85b70bda17ec52791ad0a3e467c1df900f10ae21a44738d3f06e63a9c06a8e7b033944ee175823707f22d8c5898864a1eb2dbc65e50418dd602bc518962b2aae043c2fd89f5149e33a61df901287d302bc1f48a72882b03547c243e9815e29b419c92f52c4a0fa43a08dcb2abe1e541de85410a86241c29d8a5b1b9614743a08a4f1462275c4d18967143e0bf41cd8ce91d4e077c33185b70ee21bf437d8ff12912368c14384b300ce066c0b987cb15b6200c3d3842f08293a9e08280cd227510563d38155082933a6263930c87d30ce475385e30982179455283d3015e0fa4a438ce920710fa60578a3106724bd41df8303028a0f4cb128a4f14da198c37586750f2a0fa43b883992bbe46b442cc85706e910561b88455082a2162753d2f5157a3fc42f680af067258945278a6d0cc628c44eb89a312ce1ae42db936f0df63b4c37e94ad09920a1c81c89072082026c7538a5b06060efc50f851f0736403c06a90f51aca49c287ac39b077e0c0c69b88a115522cfc56d8cff21ea0dc29b7d2f5157a17b405783392c4a29b437587951d4e293c3398ff1077a28c450f901313ea574c52d851f0606198c4eb89a312ce20748cf880f0c3621244508df1085e34da753c3392c4a1bac37696451d4d49c66d094fd108220ec2178ae5155230ac93852f5815e29e28d6cfe314b546166638a1c9e6f289c508915113cd347628084cc9a1f29aca7a8a089633296456989f28faf075c4f942b98bf657d2057c2b90d7202bc28e874b122623747bc8a2e894b442c3c840af85721294b1e86eb0d7202bc2f285e30a022c648649184815f0ae4252963d0dd602bc19c86b90bf617fc3009185255e1f5a58cd557238202e403192b508c21332252c6ed05721bac05783390d722c6468e8d0f0e96244448d8aa917e64614a3b90c92b32475cade8081094a0314796877106760cdc84992f504f53cb651495ff13cd347658c86ed015e2af41d7821b0bf60ae419c86b9230a2af473390412c8d2c6615c86eb015e0ce435c8b1928ee17940a28fbd1a1e3494517874d1226215492695669a1f4104aef8770963302bc30085ff157a17ec2f682b90dd60ce435c8f2d010a02043eb946311ba49342f68a2f1a3a343c1cd87692c222c6268eca1525b2285a58cc74d123a1eec1fd957f12262fec6638aeb02f62c623ebd5571a3a16843eb81129e5b02bc30085ff05720ce435c8f2d1e6e41042fd918591ba46b2820d5f91ccd3cb60578abd0bf617b415c83390d72020c1f187931cce1da4687c74d12262dbc517891d0f7621545fd8911077e4dba58cc99f1f0a2932261c083002a130c0b585ea85730ae437646a1945a27f4176918485730ce4687871f0e3a02bc35c8b190e821d142a085350a76150c3a5891312322b9482082b91e5a592c03d82172b964e6cabe83990982179c3808145050e1a82b25c7712afa0ec4af2c4c11a593cb6382894b145a26ec5138f2d252628a445d8b630d26066c0ef823700123c3a15cc6b9067202bc687871d0e3e2c6429a853b20821d2c489851d2bca1dc4926874b123a1eec489885517f616dc1cc88792c9a0dcc82f82b906e957967968f431421410629a874b12262fec2a1853b0a821d143a085ed157a18042ea870126e2334c15688bb00f6218c9cd904b2082331a58ccd0f0dd602bc35c8b190bca178c0a286f309821d1c00387712afa0be405f8399208e58ac3a6891310aa3ef4b249567ac9a0dd27ded5672b312c6619c8d0f0e3e1c7437580af0d7217b42fd8abd000e2c647718fbd20f21d2c489885506065934af284c9156617aca60c287298157967719447001a301c99695e51215511ea2286f32c7141e6aab9079205b04448864fbd8e0a252c4c38a2d1376289c79692930e96066c489891912362c7c5b78ae50f7a08d411b8693205a143c2778654963302bc2fd83391a1e1bac35c85b71f7a57bc3b6874b0732244c48e8bfb10aa1eec92696492c9a0dd41b9964f05730c8457581e3013e05dc0cec3f907f60ae40ce8b189f7b02bc55e85fb0bda0ce468786eb0d721da4926874d1226244448e8b6f17f621543dd94471f7a59349b74fbd8d721d344888aa91f7a555aa23d24d0e9a244c5fd8b3b12322b945b78705130e28b44dd8a271e5a28447ed8ac51a6239ec6b2959aa0f348cc01c9556a0831d2c4898b6f0022511c996889f005a4102687c339015e589435c8d0f0e821e546e590792abf4e14abe50799b9614ec3a5891310aa0ef43a0924d2c921dc437e839920f1417e3318a1a9b971d042ea86fa9a1f0ce405796250dd6557c19c80af0dd6343c48e87bb12222aa4489885517f62dbcb12924d1b965924b26964b20be1792b27ca1b142a579450b564bac962af2b26c3bf2c91592e2f6878d0f2a1da41de936eac9328b45138a292bcb) (ReplayFast.packedGroup 6 0x286c50a8a171426594628f9199889e144445850ed973a02bc5ed8ce5015e2e745ed879720f2357c37795ef0f220b841f1819b249a0ef438286b90bda1db41cc917b21da27f49109198a1db45ec92690ed278b4f145ffcbff2a1143b67bf894312fe26cc50090ed14063a9c89d900f01aa594458ac20f1cf62c546d056518cc6593e7878e3f0c362adab26c211260d591eb1c87410e0159063b081390b5d41e65ce80af17b63f7e3cb928b19c92f6e83c8b9d015e2f6cb2386e92c2241042f68abd0eb61d542d196311fbe59029a4ca4b2692286a7efd6310e0e3f7cb25ca27142a0efc4f58aa307362c1ab23d07927be59160ba89fd2a0e589aa56ca23148a283c79d89f897b741e49268b9d015e1ae45ed824b0dd2480c5168a4b14e2286c52b851f18ee24ac41f8811073646ea901d4ad138a28d452f8a452022294c85d844f0a22386c45888930c9e480a5edd079173a02bc5ed9626ac8328b45258a1b13e2537c80956319446291452989f9086256d628895ab81a6075c6024fdf809a3f7cab1ca2529d7284ca75901313d13f7e38384310eda55bc1128c1911ce2b945b7892d0ab2558c0698b689ea72aec4468c5b0f7a15547ef8488938b198c38396312b563d4c2188511138a28a44ab89c713262a8c495892910a256d2ad5ca1729ce284a7a9ca25147256ac7a95631948e35fcb02562782ea28b2a24d0f10aa141e65ce80af0d7241e43748359289250ec5168a4b14e228f452b93a907aa10c4288851f182a24ac4978abb111a316c3de8555091253347efcd0b0cba031401f8fdea877092cb1350798d721bbca1d847d145a292c5388a0706060f54b18907914d558c653889cf1336257c52b93a927ae147c495892f184e316c40887bd1a1634a43328667020a336c3e082ed2306011462a825cac4f0c64a56c663295a297c522901114a644e422785111c3622c444488930bda2c4c3dd8cdd0d2552b6383961f145252b4512561f8e0e198c551892b10a2223462d8d672b4255d4b0286930d2a308cb0f95ab147258c47f5561f90a22c3c0f08303232a2042a24c0af06b21ba45ce9611208217fc3008abd0b46453ca2455578a3e317aa73c61d21755316ab8957ca95b35fcaa1543b815e2e74377943b17b614ecaab859f0672163c20e84fd099a018c2ff94e6a87702bc5ce907917b72f6c51a93cdaa0e27f25edc6ef17b64eee50790ed0e0e2a8c3318f5897b71ae4331822f29ea3dfc1df8849109a213c4258399073a2fdc57287bd10d21dc45ed8c192aea33dc6ba957f0bda2ad427890b8a3330bb498350a7819a41725cecb9d14dd2486490918e9a87350c62b4b9d815e2e7429a90a70b362c24982919927ba4eec93a84610ace15acb13940125a219d4a56943aa33302bc8cc94c50dd24f32a62c0af173a4dbc853c0af233253148cc86b91466290c52e8a210736429caa188e711da2fec5998da10d0a53ca853d19914421ae40578b9d2c3e28cc17e839b077e290c52e89db134e25ac29a87050e121e343ca87552c82429c2b580c50646210441d8c7f155258aca795641a7a64322b15c42d1be155861df9560ac4b083c0ce561f948629f452e92e3889e35fc4874b9da33202bc9718b9d27ba53163749432a86350c451953dd8a7653140574b9da332493405793dd0dd228cc5068a21045e2e748e453dd8d724f72b08c53b0bca178c5e59412aa27119423084cd06714b8ea8992e2abf30b7412455df8e0e29f2ae9c5eb0df602fc0b594b1810652c2a89c0af0dd2466435c93dd2082168ca3bca3314a229f44fb8a2128e6404a9eec85f14a12dce5298a5f16e627e2971d1992a2629f28ccd19928ee4b8c00393dd14e9551618789a90e8e0804ab753dd815e14d4771835927ba1ba49d895452ba62422971c0af28ee1ba48cc86b92bbe4dbc46e92e2abbf001c05786e926de0d6429a93b12ba655147718908aa8b559418880e52a8a4b42ae9c927098611e2a82d5050f21571e01e807f2b8d559e86e8a76aa0b1e349e3910aa2ab45543494ee5a5c6296439c8ee4a9fb045c06154879ace316c523861d1fcd4666a438a5129fa02bc3748a430496198c9ee8a7d0e0e269c4b58a3306321ae41819198a9fb521c9ee907914e94f7629d80af27ba1ba4a62d0410eaa1e441f4878d2bf244741708950a7bb14ec05786ef0b3e555c2c78e69067211942308fe90e8e1d5ca6286752c824f72a62d40112f152a62188a44a0f31bbc29d80af0b3e163c23084651cd2555c9dd8ee30e8e0ce483c824528021bcc37c83e505c60bdc15782b1068551aea358d74a90f02bc35c8a5110be1ba4a3b485f94ba147c4ed89a712d6290c218844f0a2242eca7988b10c36187c4448b1310be550aa3bca332a0a02baa23cbe529e906d6075835b0b5206d29b7c59b20814c360fa803a98bf113c62f50eda1da280a820c53b2082164297ac0070acd25264a4888aa5570054089527187aa289a820c58f17960ce2251ca372c3e28021f4c78d0f224abc88543398bc64aac2f540af815e29cc05783e90dd61bb45188a6d06721c7c97a90410e821d142a085350a76150c5278a5b120e175493882172b964e6c003957d0732424c18183bf098255c438085e709460a1c0fe814504f60dc41ab885713ea212c5695271920e077c52d871f0e3a40e40cd87050cc628c44eb89670d72))))) (q (q (q (ReplayFast.packedGroup 6 0x271635d89c49d0702bc7f1965f162a0fa43a491b3145a28a49de89e70e0e18747418d8ca367552c67993d71496295c9d4892b0a3e316ca664cf38e0e2a8c49589311096359c3dd96312366255c4e38993192a593c1818e7b0cc60e746798810a3671c1c551892f0f7a24ac62d851f1ace212c383861d1a163c142bb882708ae3404a824fe3962a0fa40578fe32cd659127f1cb1507d2128a70dc2fd1fc5128e92684a32a9659a49eb8bdb125624c428f88110f76198c9df4b1587d2297c5298a7112de26ac4ef86630d762c548cc8a450bea113c85d8e1b0c36187c4448b131a2246ccaa14b15815e2c5423e965f07d227e45298a5f2407075c4ef896f146a44e468080ff1092213c4258b6f17e621a409287a925f6596258ac3e9015e4aec9ef94ff2cd6291453886c50496480a564c3e9015e2b2458a909d1d030d741ad93fa8a930f1455185491a7d2c561f48a7721ba2c545168a4b14ae2a8c28f83031252237443c4b15815e0fa45648b1514ee0d6c7404b15945e0fa458a8a76a4bf212c9268a152c2e521c67f8cc9146e03dc8b8513b8bca178c9f58f558b22497c2cb4ac995923d5429d96049eab28bc1f488dd22764374551892b1262212c3dd9513073258c47aa964fa18a27b2b18ca471a0227aaa89d2bb15921dc289dca5f146a27e48088303227a3402772c77103160eca564c3e9015e17b4564913b06b64274517951321ba2374551892b149a3b9452b8f558a3e3d52772c35b2a263a0674086bb1dc9544e1ad8e81233144ee564913b25762af42f683e9015e544c29d8a2f14ee43745358aa3125e1ef44958d67109627cc0eb865f0a2256ce60c890f044a11142c787590b3e0134913821b0501544e2f6874914ee28bc86e8a4d14b22a8c49787bd1256359c62d851f0c3a342c73e8f050aee209c2878d292a0b27c435d95d516c553fe529928914694a5e52b8c95138946668cc8a529fc70f145518fe317b54a2652f896f1356277c4fc884314452b261f480af15924fec1ae909d14ee2c544a589bb145a289c4c38a291422187440e4b15a1ba23749268aa3125620444c8c99114992b2695d85ff0bda0fa446e8ac90a762c542c8858f2a26410258ac3e911ba2c54564513ba57644ec3b54b7396e6288a89dd2bb07d202bc89d928b2cda4fea8ccca5f14e240448cc8a44a2774aec2ff92890bda23741f480af15921d7458ac59f2c6228bc86e853b07d2552c551892b12621fec6b387bb277e243c222859701ee5082564d24d094659a4aa58bdb0a3e21e4407892911424f5c2a989f901a6288a251ca29277a28d494b89e687d34aec3cb95c5257602bc3cb875d07d21d7c6af879105c20ef43828749249a541438e83e3033633942f685ff0a2e1db41cc8ac906ba16ac8bd84a3192e44ec5168a29277a2c5289dd24d278a53fc28f8b14959349342d7913b17b6289c5648a10a27749345ed967b1592370c4f24ac98a3e40c45648ea7201e27c44d7897b01aa198c35d913b2c9e083cad98e7a97b72f6c50b567b948e28544f59679a0fe2f949275505a5761e5ca8244a38946292a742c80302a937e67428a4687d31e341f48791223a1c7c6fc559394a2564c51056778d8a1b1c4ff4eaba9ea28321feceab07f959d623a8b4e9a0f14ac68354878e0e1b14a434ac981a62b226f9c22f1be635d2b39c35d0ecd416610483449b87147c0eb80ff1a0221244278b6f17e621cc69b81250afa10a401f8d2a90870e6c17e851f03ae034c8098caf201e0f0c1e0883b108630ac3de8dc320b159c606e833eacdf27246698700acdb0d743af565f8b56597ab35c5ab010d59a65238a53142a599e4f583c521023e3460a56659fde197ab31d3c70f2959865f28d00acbf0d6c3b1565d888a142c253565b8d0a0c9a95dca3314de294495d959314420d641ad8a0d13ee0efca23d44725f5564e519839b19d227dc1ae9424a577294451980af0ec6595c4fb965510be02bc3b18a512cae27dcb2a81d714de1aec3318d812b26290c2f684410a2210c495d865f180a233c0628851068a0824587485f877e0c0c53781d70d76276c4b58a5d10be2b4c07f847d1092213c4258b6f17e621a4092929b0f5259668608046acaf29bc35d85a30b56217ab2aca33144233a45285653860644f4a7a4df98a76167c4a881bd038237e42f54fe39fc624aab02d6110bca167c6448590ab8331847bb8928ab2702bc3b1859f2c213d667ac8c60a7bb02cc0c480f0a5eb168c043526594ba4eac6a089f6a48744e4876c9f92026288a83cd26513ed2e7633184312891128e5138a470cc6128a057c0af173a22c429a8ce30bf61d5497a4bdb9452291c80989ec916341e45ce80af17b6357c3cb879105c20ef438286b921da1ba49ee924d07c6487c0cd81b719ca17b455e876d0732594c4588a4b14ae28f4831900f086214444f880c51a6e0d74b2088a7007e31fc24448b18732490c1ae95931fee22c428f89ecab27289cb0289eb11de1eec83f52438ec216bc08d92432b2628a49de91991449564e1cc824b0cc6490c458851f12ae271c4c98a39086214445b2820f19ea4094445959291632c544ab89c7132628e421885110aa222c489d88ab089a2114ae04b158cc646644a7898b137e3a9c807913b01aa2c54b2752438cc628dc52395472c0a113c8aa88ef007e394c921956eaca7) (ReplayFast.packedGroup 6 0x56563318a6ea84b3584927529799a61bf270dc2731c36295c525851f145a184494b95c114e14a5e52b863d0c76292c30889cf145a257c4cd884313e246bc5378797180e0e6c17e831914d61c7c3c783bf1d4e2c4416993c506ba1d943af8a3d0d7214442188b650412083c13d803f09122224615925fa1662ab27c0c00d0022566270dc2731c3618445148a271376252c4c3881c9c3709cc7c086110632497c0ba8e1b2512509494b8a5ea84b147cae090bb14894a262d580490dd23c4432581c303723a2270dc31925121c1c70d525f84e63e04308863b0c7a497ca128a5d192a0e6c3cb932d1efe280c1ae8765147214442188b650412296438f878f16220b4c13d803f091231fc4688f8aab270034008800f11f950961cd8319284a1e5cac9839b1efe26cc4a1897f1039564e3b290bb129e26fc4c5881ca84b564ca1290bb2cae398c521525f84e63e04308831924be0efc5ed525f85fa40c492f89af12f6552e1df914497ab1c9c5ea8d40a4bf0e6c3934f818c220c647c08a53078a3184b34892b12621eec92f4f8194a2552c3cb863b1f0211e452695950ed55666007890a9ec73684191820f1ec5565631e863b0bfe174455e844329764dc449395e89f031d947c08a00aacf0e6c17e8caf126e278aaa5c319077e59eaaa1c015002e0c5aa89cfef0cb9543e29484550fa953fe682868f0af9539e1e989070a8646b2a3dc0d50bea154aa30cab51fba50fe06a855284e7028c518831904e5069e29081a6916b14d445a4df58d9237d290cc01324314dae18a936aa7b717ec9ed5211811a48429b2c46f26c94d8e3399362a6930d5c9a4542b8e2e19b48c68c110f1a19049ea8b5aa7130d3c083810527113edeabf8fb6834f007c0d3432b97760caa48fccb5123d22d645a8566a80f3954a03512582d244927d0c51f1f414fae5599646a5cb00dcae35219a5ca05c2060d5bd018122a636088a88c5f18bc90c436f88ae0dba7dec5fb1f7946560109194a6d71d0c9b542a5861a0a929edd47b1f09484600e9210a79319c49e4532ba21a4caa9d4c29f25d546be2fa91ae8f8f1b343e342338cd608ca54fd3f5153d08b6360822c950b019454253a18aca543a9b2c66f287d4d8e3a0942aa69314cc9b1529f802e4a7a699c5ef1a654ab631b92aca5ff0bec67f4e698e8a39a28eac5fd23a94b7e38f95f6a5771a24ab35299a7422b5a919c541246538e671c83d2a4ff0714a30527b861e4bfa921c53925bd44ee2999274a22f15c49b24ff98a6a4a627f1c3672a953e162fd959889371d0424d4f558a064f6a741c08524fd061e0d9818699eb106488b4ac9956a2b6c54b82330f3d195e1e181cf0cad0266543891317f6331c48e87bb1d6a246457282fd0d860e6c57580d5019a264c4e389570fc21b0c1078ab715b61c2404c879e93ab0234047840084e7028c5368a4f14b6287c17e839b138a198c13949c581aa17d480748958c3e1f8e0e7865884671c2c119869484e716dc1cd82fd149e296c28f8a6d13ae268c4b38a8104e603343f1832284e70e6c28f82730fc7210441d8bfb15ca30ac4338b311d6a2b6c3e987e18e16006c34a427387360bf428f8323124a083c7c2839b15b62ad444a879f08aa09cc4348eb507d223b434b86930036128e3848a9687d321cc3f085770c3612da139c45518b6359c3f18b31096d09561e687130f01028e05792bb07d22b24251853b04e6571477189c52082168c3ac96110bda1da474180a3144e279c51288bb03ae10c4288831104a9028e95d83e9159202bc13984a30a763b8cae289c52082584455e87691d0617b467a85a32a963d54b0885ed20821d642d180a3147a55544f884310a221d0c0eb825593aa3012051c707154624bc3de892d1c4224ac6b3888d1096214429d80af0b6e198c35d8c232b66243caba90d9086214445878d73089a122439b862304aa028a7aaca4b13d6551c38381d70cbe30266048aa299eb4aec56482732b8a02bc25189c520821d642d1853b1dc60fa45298a45086214444fc81d719ea0f4c2f185e5120a02e47aa4cf5ab8a17b43b48c051d06031498a833e938b14ec2cf85910ec60ce402a84f5076e12c2139c0af25762b24251853b04e641042d189c5144e279c5088a250a22075c0698431180a17b489d4b6d8e0e144435d877b16da33d4496892f130626dc4f28e210f7a075c39b865f0cba40cc1758f539fba49ea741c53b0ce60f4c2648de70c02574a67ac7070cc610c435d877b16da24ac4948851111a2c3c8828f4519e9271695d8ac9015e0fa425182732082168c4e296112a9605d42f6824b2692493438386630d762a8c495892d1262214455d8d67102238843dd8c23183255d486c964b162a10c458781e12b36465258aca13210227a24e2c3e9015e4aec56484a304e641042d188f394a6490c51a42738a76167c2c8858f0ec61d7419c846109ea0edc7fc812f06be3224139826d0bca2af43b49595056a54f437c80bb1bcd128e1f48b151d06128c4798a2d1496295ca6f93a9147a2714288851f27ae1b44218835b12563d4c49748f387d22c5474184a311e60c64697c7071c0e1aecb0f49c587d22c543a491b291e7289c51494e71449128e251811b252e2714516895f1336292c50d94df275228f428f8d2f27ae144421886d112562aec4468c5b2256155424490b311e5)) (q (ReplayFast.packedGroup 6 0x597c4f84aaf8d76198cac1851f2c0a27743a481f12bca42ec5bc8aaf0c3a1c1c8d78c711a23233c782943a955f344423e8aae96f32eec5bc8c2298e31aec4288c27184631c468cd0d5136531c642586bb0cc6147c30e87072c3e38fa557c6630a3e1aecaf2896f13be283c1768d1910d2233c47c964f18e2186c30f8aaf0e162a5c3978fdd196f55ac55a4aaf85da1aec39b865108020ffc1cc83bd0ee239cc5578abc98e30bb468c88cf0cc6147c35d95e5235e31c438587090e5e2ad49cc865c98e346bc1768d1911f20844331851f0d76579439b8e3f0a1e115455a8adb0f8232dc41288af11ce31c412e8feb152e03f40224cb790f2449c65b4d198422198c28f86bb2bca2aec613883f0656518412e80d31a3142ee33195830a3e1aecaf2960521ea54144678d110c3a1c1c8d790bb1e0a253ca1d4d118cc6147c35d95e512de277c52290bb21ee186c30f888b11122dbc58994611a22492c70255058d76198c28f8851111a316c6b38c232b422cc487b8a451a16243caea8c18a1ef113c8dc50f58cc6560c28f86bb2bca58143a4847d2a0a21a446788f92aae43d430e8707235e3c14a1d882721ee24fa87ac24b0cc6147c35d95e512de277c4fc80d303ae59a430d861f21ea1c2c54b87d30f7e011c09387f916de518287ac1d70cc6147c35d95e521ea59b62fa83a104a543d630f861b03ae034c56d8ab50fa61f0417580470e6e049c32690f50ff159a64fc965f81fe43de8a890f71fd5593e47c86630a3e1aecaf292bb21b229dc30e91af12c650eaa82c47d0496198c28f86bb2bca214462d8c232aae591c30e8d0b0e0e147c62d86630d76359c598824b2bca1a4ca828f0511f64362a82cd67204e5412b23c9df204e27e2b0fc4572c3d560eb028a471496294c383861d0d76198c4e189531b1a24ac4258d67121e560cb0fc4552c0f0bec1e59388ac0b27743a481f12bef1e5ca70502795761fec41f902697ab418c5ea95eb877a4b22af2c035006200cc8ab49dd9442579452e8a6f14a225ac4d389db2bbe29f49d5851f0cc61aec8d78e3f2876115c22a8c5b1ace2774af4cae9183157963a481f114ea574ea4392df2b8f40a4ad9c3e12b314b7e96f831502d247faaccc1671cfe5656040863d2a96586aaabc5ab010f1ba4043554b899209aa96fc71f053a4b7c339950f89921c0aa43c63b00ba131c38e945796064fd4a2b547f87be57aaa1dc6630a3e1aec71f8457125609543188ab6a78b0c5475f91350776030a9d9c84b18b647ec8c7834f276615da9ddc7790e0a561a752c6731d494e5620a8320a40702040b385e50bd6135c76c84410c1e0e540cb91252406133400b82a2a407132414f807a84e7041c9ca41f184e629b433181f0a3670ff4aaf42d1850a0a041688248a0f32af43b4821b067a0a14140830f05de0922458c1d71a0233ac62243fd8ba252ec55e41f184e607c450f8a4f14f2296c83c86111162184428f8a3106060efc41c873f16fe394c3dd96211a02282c4fa835714e646cc06285530aaa17b432784310ee229041cc833b00920ff28d9d5c523660c44187890707a62af43b49360a367571419f8769236541e61398a4f14622a0453689a313ae259c83c8a5aa3670d0419f82170762453ca7395e4a0f3147c1818839101a543c3ea88730f7a2b9422b8feb23063dce0838105159134be285865e992b2aec2a94273814618440f882731a5e266c525895f139e295c64a8a7118c224ac4978c5b0f7a342c8c1810520b934be3318272995739444f94273814618440f882731496295c516851f192a3d645384c9594363f7c537427383e209cc5088a29144e26ec4a593bd0146184464a8a350e0e0f2c3c0892b18b6359c6858d292c0e15dc4f3845708aa4a2457489fd0d8e1a5264acfdf1465217e3cb8a3284e707c4139885f014618447b98cab142e297c630892b109653d45018c9523664a24a1d4cf39ad63182655cd2f03e2028c139885f19563dcc7738b670c2242ec9dd907919e60d6c90187430cea19cc4bc80dd1dc1480ea27955ea0f329dc95d8e069a5f07c4051827310be32ac7b9907928761b146978a44a0f311f49448cf399e6480c4fc4cab8a3e1844511924d19553dce42f80a30c223dcc83c92892a31217e051885f0c2218ec31e8797278a571450b4e9586b23a529e2d5c50a3e26dc4c1904b056e4f144fd8e5113ca1d9485d8a129ca334a46b08d0090bf028c31e863b0c2229744ed89a7144240a428f82b7278a283442f947f148622cc45b8c5b089e14443628c7f1ca6233c71f84870cba34043848043039e39429e2c6c705da53d4426884f10962ed4572887310d22cc448f8ccf1ca1217e5ec85ab10be27da83ccfe314ba29f4aab8a429ee7297483c8a7c84e7028c0f88a1504e6294c1e28611243a31844959487146e46cc944924884e73f7c52841f183e229b433181f1149e296c518827314da0bf44d189d712ce1844aa54e1bab1e24aa448c0ff13d107c613986110b6e386c39c873b0cc6266c525895f14ae28b4aca839b112229c4a6f8c61235e24ac4948c5b10aa342c2bb837506e6104480f904303e23dca448ca4b0c7618f43cb8c07139e28b44af899b108627c415b839b0e760c6433388dd0e3e1e3c1de8ea7278a3bb4125835d0eca1f0440d875f147a010c11c86b90a2210c48c788910911) (q (ReplayFast.packedGroup 6 0x158c31c952d06ba54c43008abd0ba603cc0ec8af105de514413881428ac714ec1898ef90b1e1644806841d08d6043c88685ff157a501c2f582ef0712158a8f3c0d323cd574e42592c2ab1335cc51e5531aa62513e3b884bd1ca94ede29d858f0b22107473ccc890bd5231e0cf853b118e0c3477187471d4a36bc484958b02d250a45d88639001a480414e8e47240a130437f48c7833e231c5258a5114a61c1c73c93b7289d52b61598222a01b14ec2c78bcb0bc530ee16a8282918f067c61d95190a76231c3a3900d0b3e51b2463d4e10e86231c0b4958317620e54ac48e58918f19d433988bf118e2412806ce790a761d1c17c94ad201a0c5418988bf118f231c7608e069cf353842d1853b28da379c75286751df204340b495830b222ec4ac48e469877067c73c93b70f3229bc510896b14fa276c4d389f70d76577c06981d71876290cadcc59f2ad31ba43ae4c3b8862144460285f518e22aec41f8c3b21b54edea70819f0a764edc3a186730cea55a42cf8ef902d2560c7238e5907220a7431c83eaab071da472a84c1246155a60cf93b70cea19cc29d804d087e55a43ac8ef902d22ec428c90192b06164c2c78e4703860a7488655698cea19cc3a1853b2ad205a45d885192b06391c72c8391121a0b3c31c938304f5560e3b495711ca955a677c803b00fa1d5499153b78a761d1c189946d0eaa1d642cf804d05a22434110945b2ba21bf426393b7050539e6125811b06ba55a43cc8a6f144225ac53e89db134e39e433186bb2bbe290c928c4310a2231c44288abb111a2c3c244820f00864944acd556986ba168c29d87630dd251b46f38ea50cea3be408681690b262ec423a546d8a760c4c18a8ef9201b14548068dc8a50f0f2c6b650f1aad2516a6b6cd6d0ef53b768788cba98bf01d41c7425d9dba01d20cfc74903e2097462f819f28da4b7c7ef948727965654996419f98be067c52c4db59b6a0d3262fd2870e9207c412e8c5f28db51b453a4a7f8fae29faa9fc3070f4d51b61d4842a98bf4a1c53a8c5f0e9207c412e830d075230b48ccc0130c022af410c94f698bf4a1c53a92870e9207c412e830d075251b46a986770842560ca9f816702c253dc03a821d1cde01941de8c2d0eda17b452683eb010a145c62f8979018a34844508b5d14ee1874adc4c5f949a147c02a87590eae29ac257919921ba381c62f89feab071d240f8956d04b951b63a481f104ba0c34a36874903e209741d492872b0654fc61685d71c3156e686e8780aa7f0c34152839500ca018403a953eab071d240f8956d87520c34ab693aea85305a43a08e59285217aaa2cc1071fd5513e7038a008217037408580c2a7974b7c0078af52b314a1e0cf825d0e9207c47ef95d2833f1d240f8825d033e19cc33a8daf0f324a1ca8c538780ea08741598e46a50f29441ac8e950ec2595c2d74daf861a0ea4b0795db1d7601f4aea419f8e9207c412e830d033e4f2c3a481f104ba067c10b82192b71067e3a481f104ba0c34ac19287033e0cf41a1835b27ba0e545e98297053a0fac6d7808300f61cb40709386833f48142608daf1212150c0b485eb033e0a82943c74903e20c34943821d00ea0acca2c838ea50f1d240f8830d06b2086c6d7890924f24a1c0cf864b05423afca14c4c124094a1e0b48543061a4c3cac285eb06fa13049434daf8a8213246d794291392513c8d15583861a0ea4ac1824f067a0d6c9ee87471d4a2efc2a195e5a7c2575603d83eaab070c34ab6821d28b23aeaab6c21b2c1d55ae31e961aaad317641c949658d8a2592aadd2df00ba566460355058bda1f62a1dd0bd0cbd414663f90511bdd4e6689a82a2a4970e847f750f5878e0bac1ff50c18a2243025f0c9df135625bc8fb8be0a18347dc39b505588aa556a775c44f1dd5401e6a889e49b6f18f41f087909af70bec6574631a49201e212ed60504ba26dc4c189471436285c50a905f14461aec28f8ff30c3a38fc31888cf230650ea318c45508ae251c4db8630998747dc82a49dd83a61962318cc5b1ace57a4685425dab0658144ee863112ae271c4c98a5714be198c35d870704ba1444638885119862aba638c8cf11f21cdc1758b790c46188454b956d23ed2de649588f9119e31c432e4aaf8862144435d866310a22aec41f888d161e46e4244820f0892566c2f685f51fba1dc456d87c107321e7c888804284bb18c4b02958304ba24ac55788f9119e21a45bc81d52cd92de652f86210c46295c35d87071326271c4ab91f70e6e19447f783cd07fd2abe52b8db714bd097652b8a5f0e0e1aec4c989c712ae2144613883f1ace2abc501821105da433c81f825d085e55a455a8adb0f821e7c02283011af52abe51c824b0dd259ac4c989c712ae409c4f64631ab0658144ee8aaf12be266c538861d235e2de450386d3218218c4218821110a22aec89690c3200d43065038a710c3a46bc4e7899b12be4304318c8cf0c621c3c386872f1d4643560e7865c8c6324ac47c86d305da187431887810e6e0f347f750c18da60bb41088abb184e20fc195825d01a6430402250bb880a1a1a5bcca710c3a46bc4cd895f04962de428886d1176e233c47c892b0cba073c638870f0e1a3a8a638c78107e61cda5dbc4310a3e214455d888d18b62edc2aa84892166033402187bf220e1e7c1078b0e96f329c430e8a3d2aae) (ReplayFast.packedGroup 6 0x242c45f88fd11aa3cec478509994fa33cc755ceab146541ee29d830d0e8e1e9401e8169285218e4963800d01860cdc83cd5b107293cee17d8f3a9cf329444fb92a114422834521873d12e139c677c81131ce12f861cc8b648f4b0c4c83d424d81a6049a0fdc53b0b1e16445e58e78815b07ec05687a5049a28d489c8a71141e511c4fc424d815a1e94025819f03f6028c31c86350c2214ec6309645125624b4497893110a2212c4468e210f7a1eec5f087071c0e354c1ea921d1b2e5464222824d244e167c2c98d6902264a9c651801312f21d5cae2424d8d76198c288896508622c3c244865d049a48426b4c4af095a136428b4be1a9be281c97d89f08f4b02b40fd819f0a76168c3d28be1146a4f7c5388a0f2a2a29dc1ad94f50d8e0bb411783991dc61d8c4268663176a2b94153869704ae48cc222820929164dda5f0c7a5033e168c05681fb01461844b22835b0ec6318449887bb1256359c425853b1ad21c1c6a98d0f0a763b8c5f04e07a4e2492490e4d69a9be281c51682ed1ede0ffc07b81c90b2612640a04be18a762f844874d539c0e27f23d2c19f0b4602b40fd87a527be2db61ad8b698dde1d8a3d2c11b015a07ec0518611033e16dc37787a5155f0d6c84e47a598c224ac425922710a22fbc3d2843102ea589c9289221207d1e9652592712c2d1d9e0ca8770815b07ec0518611033e14ec056859f17b2103c4798c61125624c44258d670f7649343b39229121e11142c980f725851d9e93889eb142a41fc513440f8dd24bd2056c40f14fa103c2db819f03f6028c30880ad009a29d431a8639205229443cc824b0a76318449588511ace290c3b38ee306b21d843af858514de1ae43318b0f054e0824493807d06220cf41a0938f032a019c84c956e8ecf48a43688aae815b1e6412585710236168c1ae8c630ece1ae40568a7c881f07ec0518611081e1e9453b8ab9a8ce31823d2c1fb014618442078d53009a3bd4125819f0a762db477195c506b21d5483c82d104121e945388a5313f2291433186bb03ae14445878ab90cb91e963d28a4b24e227acaa387070f02075c76447a586322da43d28c611ad228f23d2c6bb1bae1e9446c4dd78cc61a1c21494c496d327c435d8b689aa7103c0cf81fb014618e4308853b1bae46d422285930226328c6a98de69baf07ec20780a31dea092c3088b6d16d6375c51a913914e2294c4b789ab13be27e452281d70606144432e88cf11ae212c44687bb069e46e41fd83ff01f611341ce91f69baf4c044f595471bad4ede7648c60a6034c046308a3d1ad227c2980c6b906322da40eb8c61125e1ef4aac86589ad3075c9804b698e0e279c5b4897b13d20efc6b44b6d91e62db452587072c952db691486bb155f2abca7583c516d9103e0fd80a31dea092c308819f0a76168c1ae909d0d72103c53b90df21ba24ac5358d67276e11142c980f7149a437c495884b1ede2aba8aaccd11429103e35c811b049614ec2b885b7081e3b8c8aa8a53148a5704467888d054e46e42228593124e043448255c19ae655662f69195800e53126b4c4311ad2198c49582351eb221448ca8686a2ab1ae48aa960f1495455629d915524e2365c00384450b26249c086890aa2ab1ae429d8aaf078a365c5f0c4450b26043401c82a7124d2abe3838a25086214446c68b792c0a24ba207c0ad146a44e45388a5312de26ac4ef8a451446103c3848aaf109622348c7869123712abe1cd8869119e3ad41fc918323ed103e3318a450a22277c4d5896f155e21a446788f919923ad48c18be1242211348aa40adac22292c4a9898f24e228545138663243a1c1cae082350a92365c20780ad2ab15846928960f98c228f4495892f08621444b02c88d0f7a5812af4d21109114946926925118c224ac494892f1262212c4468d6710aa1ef43dd95e9142610c428896058912484432e55e9878a1c1c1cd854906e6332497f8e7b03aa02940ce52518e0e252c4c389bb144a28443319250abab0f3c7f7556d944a3f544fe552d93c24c8a914d4df13e2286c8098a2c97df59dc50386df1479231e151839283f707ec4638a74910b17ac91485e483f7231c0cf853b26f607ec2d1859f14ee43745f78a4d192e22125f7c19f0b3e168c5f7861121be519e49794518f7a45aa442ca3f13e628247d28431110a3f528b5c7d71f4a19725f7c19f0b3e168c29d937b2c2217b42ff8601157a2fbc72a80f1088a45aa5f7c8dd21ba29ac35d869317de501e3eb8fa50cbd45ae2d1859f009a504c2cb8113010207041c99535150a2434167824922d5182e2f185090bfe146a0fdc8c7033e14ec0fd860b0c2218e40898593088a46d653b90df1256359c86e88dd236a29aa9dbc8dd0d72408e3498a6a8c1714ec2c893b71912044c2f585e5010648a22b1c4ad0836408a13bca3f13e6414c50441fb918e07ec53b90dd14d6381c50441fbaada231c0cf835d213a1ba46d2860b0a76158c3a181fb084a106c210858f2a5a3bd41028abd0ba61da41478394840b1dc426f8e5483f71d0c53b860b0a7619dc0fd8205280e18d431c800f2032164c07b945104ee2af42e9876928ce44d213bc5e91d2605840ec814304ee4e5c9c954518c22437c495884b0bbe0e5c50e83bd19a1501e29d858f0b22403423a810f0ed202141f5838e8ac7067c1ae909d0dd214ec3a383131df2)))) (q (q (ReplayFast.packedGroup 6 0x150c5794d15ab622c4457f86b095e7028c70c85e50bd63b6426b84c90c1e2b840cb831520f2449224dc0a309360a3c05194a115e6005c18993a31bce37248e290f10dca1b8c027847328361adc0b381c1036e07f41ca83ad0752395407985ff0bce345458550f1851e028c5798313274637248e286b11622059c87851c585c21caa878c0a3051e2bcc18993a31b920ef4112823d03fa0e541cc83a924e2182e511860b141d372695985d50ee12bcea508af30a825792579d4a121e21d1c1c485eb1b92527c20e8af305c20b7435b4dc9870e372437e807b240143c657085410e8e0e242f58dc9083a5192746c11503ba071a570c03b007a1aca54ec5e30bca059cad8841d007927062368a9c8e4f313c05145d9a75629744fb8727144113de2a080a327c200f44c490f1283e423a147c0a3051e14ec57084f72b0a468c54f85d91da227022ecc0a3051e14ec27b9585153e468c57085d913832704220949f268e109c26b860f20da54bc15145d9ab0a14ec76689690baf004400788fc89ef028c1478ae10a7617fc72a84f708e2163c2cb859f15ee2a7c2eb44f78bfe14ec27b866d1ba22a7a27bcabd0bfe14ec5b98de71ba20c4c9b584f7268e50142ec946495c314ec56b85e509ee2a7e337867111f913de3a38313268e504a147c0a3051e13dc3a1866f0ce201fc0b4958515ae44d455e44f7851e021404180a309ee1b8c2338bc309f63a345709585153e005c5808c9925712a7e9fa91a3153d2b8674685ed01460a3c042808309ee1b8c5e187052ab20894ab784670c022af457081d92a922c043a385eb27020be418a8e89153e10a49438a5314be27e469b80ff23893a3614780a3010a020c27b86e317861c64aac822508ce2b5c8f7807f1d1a2c041cc9345185a29d29a2ca7724e328741e58a090c170bb449044f7851e028c27b8ed114ea175e0518ed1010a020c2ff8abd088655243a38313062a4dacb1f846d0b9e182a27bc28f23de13dc051828f0bae29d28f7c085010615042e785e289ef0a3c21f91ef09ee13f410251ef95ae0a3c03f80a3160247bc1d49270a3df0a3c21f93450a0247ba9a2c28f01062b5c05185d700fe04649a28b01009e1adc74683ad03b203cc68a876a92e3294c5228a23141e25c44fc534581460a3c21f956f0d5e47be27d82048baf2b5c38c83d32b0e01fa147c0a3051e5614627828f2b0a028c9a294db0dc653aca32846326d6527c3a38fc10bae47bc39554ebab0a3b344b48011001e00f487854db851e29d4ac280a31d9a25a4008908ea8cb1acc35782df0e554d161478a752b0a028c76683d3211e1b8c878803d24a3561c38d800ea1e34d14a0d508f88e6506c38d9028851f028c147849b8cda0b542ff8dd1189d0b560518ad7189d0a3e16a80a309362af45b995490e8e4dac14786e31bf7118c94f428f89362dcc0518abd2a921d1c9b583130c0217fc6e882d51caa49c4079804f08860a3c2ec841d04d617ac040938103b21db468ac75502762dea2eccabd2a922dcc21385d915e22bce39591e0851f126c5b980a3157a55243a3936b05aa51942ff8e551a2a09ac1478af329b61ac2579c28f1bf5126e16a80a315ae4e3457986e329d61d142a0949f1f821cac8e1849b071e0eac73782229f831ac412081fd2a3e4b4a579c0a3271a2b5c28c8af30e8a1504239843f293e2edc395908f0bc208125dbc6b7283607f4a8f42d581461b945db82d50e8219bc338866d1bfa17fca0e85171ba200f401b84aa9bfb2b5c2f19417007a00dc27a84aa85ab2edc05186e505aa2af4aa4874716e64dac2318d150d6608fc1354b738bfe395455e829721e10b560518bb708fa1b941258ad7271a53ac28e87450a82527c580823d088a1ac4382872b0102470c24d82d52a420e3c1048fc1073257dc9288b7305f6288c6fe8a1696e72dcc6fe8a1716ee27b2928d5c105f6494450b55c1ab8257de5238dfd14a557069288a5f142e27b41e58ff6a4a317d46fe896f1356277c9288a230c3e186c327964723ee21a42004dfd8c3a37f2a7dc763092e0a0aa75c7470bc61794ae0936aa71b2bcc3a2938d09821dc4a7d85e695e71d1c5798770976f028c5db866d189e37442ff8ad6976f028c37295f70bfe2af422195490e8e0be41898315061a53ac6e48bb71a2b2af420e85d90d5e2bc43954bb781461b94125826b084e08fc22286b10e0a2874b0d8b3b149a29644cf8a77147e3e9430e8d150da22edc495561b9082584663f960f949a58168dc8a3eabef1b9456b95990a82178c2f295c1883a059cad8c6b31f5e1abaaccc6e508e62c04a75556f8a0213f43574ae18bfe395457055598d62141435954eb88e600ec35954df87c20f7c8144fc18dd20d747e05467897a137aa14ca6f14fa288450695df05f608bc6b64c29862a30a29bbc3cb05f64c0611787071ad94b1e8498284a4e30c345e9838f02c205a403a94f6a11f470c84785e4a4a3294c52f8a230e4e27e28e1cad705320a3c8e1807c9fd320ec6d04ecd833e059cac28e7f00f5067e04080832a95028e0cf853b015a18dc05192510b3e3b342c884651fd21e5c93892a1221949460cf80ad0c6e028cafb9251033e02b431b80a32bee49c429d895125434b7c53a527181062b7c1f095992c794946a438a74a453020c90151b592c6267c4e98ab691fb00f401c859691ab) (ReplayFast.packedGroup 6 0x213c57288731cb53c2630886370c76301c8d2932d2b26075c22785111e12500e571865ca78b4ea49cc8ce3283e4f14a018791077a5042a01cce326ca18ec31e940327524e641de8ce3278a507ca08ca3313ee2884b3c8a5ca78b507c67193a926ca3a5469180af0c7618f423c93c52807500c3c753a9a6ca4ea46db94e125be52849b293a929c25354a08878ca9ab18eca6f54a180ba40a2a08c71d29bd4ea69d48ce328654ea6671941f26ca4ea4a08541f9f8618dc3c6859b2bde4102a08c7910f1e017431e94038e3e40a29d4c53526ca3b8ca0885a50eba02bc31e878b07c60b649d485670ad22a4ca015411a78e11e49b285350dde1d749e2878d1c721c7ca3a83e3243e5854a2281bd0ac24d8a9e2c5351dc618f43c583e305b24ea49e29405a1961bfa9e2c9272aca01f29d4c5d10dfd4e662d48da4a7030d64acb405780ae1cf48a9536b87c61e2c0de85eb2c0622129b2cce314e94d162d29568a56714d4a6a91d6975f18ec5d74eeb8d8e3baa02bc44f045e03fc02b9282a3a31c6c8e852a188e656c2944ca250dbe27f2943d56f083a56c26a5cd4b12f147162a084c92399468e38d87029c4700f401d807d15c21ad4336872a898717ac2f1818d0985110e0518223088618f41f08db7118f4db48c5442382ce0f8431e8081010655ac7638541061a17942118441118d110e11180a3088618dc31d8e230dc649c48e291a2a4f32834521905313ed49c600b800f08e649463918d3ca347088c22180a30c76468c9285265940228dc82989eaa4a30044914c9e1007a480e79f89029c47088c221863b01463b6471191c5801a468e1ef92df25ee462e3cb8a74a3130d6c4ae4fc186b253ea76cc6710626003c57a87231f81388e11184430c76028c71187971c220f7c97b4e238446110c31d80a3254238460088c4f15c1158e391807d08c626b2221c223014613dc2b18443001d1766adf81d88ac7028c2b18c4f0ac6028c11184f70bb200445ad87171205176611180a30e424fd403f89c11abe468a2b1c0a3044613dc009854302d22b5c00685eb0e42131c25c8d5f0bb113de1ef927c88871c846af84f6866f1c8423686ae8447028c11184430cde19c4336833702ce07146e4412f8e8211a42cf85630b261d8c097804a866f028c19b8443189e05a433686710e86088c7118b6720f2028c3718443189e1a7c372866d0e82088c3088a75075239541d58e1124622c2c3aa8593021a09da708cabd1db10cde05184430cda19c433787430e82088c3088e110d52140c01e92d30c9605a42c6858520f2030c3b18399018a0cdc53b8c6112562874770c83f1a89384605184430cda19c4337874304463844042807f02d2388e1f58ec69c23384458891c50d69384670892d30d6a01f416b8c289c23549416d8c2900f93726040807b062a3b1a4b8d01112e12f1e03c8a20976f140c28386ae8887088c0518dc92942110c00b83132746379c2ee92030102071473f872b1f8246245db4443a942088c22185410a763b82221c0a3088652846e482230c22388c0408167038a01ec5e3872b1c2247843718445231629da5e3cb73178d384622182231b92388c31c80a3294201ec3089465088a118c20e906f0bda462c52f90111c2229128c5cc6112562234b074ed78da22912711c0a30e8e52841118e231dae5384325875528d93b5e05182232942527ca08864b268e4d94a97918b15e20e4c55e8ed71ca9462ea5085d32a613b5e25e85e88887372411180a308861d142a0853b0bba3b5c9018081038a0e5c73f81fd0e56462a901c00f05320e5c68a82e10dc611cc69e4ed7888614ec2a185411dc2088a221c0a32772028c70c8dc90446110c53a89692052059c76b807b0992423e37d80070d46249a711c64b268e56c2221cdc90446028c53a84430c9656c468a958b268d110e53a80a31c32088c0b381c51dae2b84264906f1db21bec1c8870501461e643ae875f099241bc2f686390c222944221844508c616bc1ae8c971c46147c2bb88af18b62dbc49585510ef252a2221c0a308864a7a76bc1c3038a4f12221c6390992249c83785ed09ba2944221928924ca2882763d399072d374616b82db0d61372611180a3010a523c28185070d5e1b946e480770e8d372604280830e8a4fd42ee8ec689ef13dc53a4af394be288c92789f895632ac44c4449b82d2126c56b472788a21e7a211ced90846183e0318ed68bb3110430782a30332391a27bc4c70e322c0a16ac5e7062617fc55e8e55051f0a4c1ca4223851e4e9c05182230e8219b439382d502d2126eb0c8dd08447126c53a80a30bb21b8c37284f70626005c009849b053e2bcc29d908f02ce0e549d486a5040e0acc93c822295e70c4c0518af324a1176614784f70626126c0518d1515e6176453a460b9f0e283a2ecc0a31a2a059c18983bd053e0e5438083990f32028c3ae853b0a3a005c260920527521c14305844508e616ac2ec95f68c171acc58082250c161dec495884b069a0bec5104af39c32480a27bc49b15e629d424d8dc90a82150c29d807b09ed372605186e309360a3c914816702d20e2c5598dc8a453028c371849b051e17ac2f284d70992183c9ea8197224a01ec6e4c8fd211d2bce24d828f0146345457994651b9243c62a0854315c137260b380a31c3248a42f5841d26d52bce0b3819f00f6)) (q (ReplayFast.packedGroup 6 0x48c429a87471c6636da34eca75022e18dc31d8479007614d43a391d91f0a4dec2d98db701d23c2421385df097a2bc40334117822e1a7445a863704d64db43368535154a1794b0a81bd000e345245ac7170cda18dc27b8ed315be4caa34ed42714ea045c31b85350bca1a742f190cb2bea06ec8f58b9508de00f454f8de7061e34ea34ec1170d3a18dc29a88b50e42126c54f94270bca2a740b38ed8916b18dc27b803b0a6a2b7c37092d30bf60cda34ed427022e18dc29a85e30bca432c34e88b50d46537486448b58c6e3d5234ec5350c6e17942f1803b09ee2b5c0b385cf11fa1a7400787210dc1045e45a81170a6a2ac49b68e3928ea4db4b0a826b8e2e1e3401d826a9c8b391479f4ab18c7618f493888b50cda1c5c634803b250a11cc00a8ab0a50b4a14ad848b5a84e00ec45a81170a6a178c8658c811a7629d28c5c66f0ce201ea69dc5350bc6432c2f291d905723b94059808300ca133400b866f1a75413629a85e3010a020445195f49eab58543ca48b5a84e22d25f1c723047e1ac4a1986b4916b18ec31e927117c619bc45a863d0c764ff245ac03b022e18ec5f1866f08e622d439186b5044a08fc5398a2f192e1d4c4888aa91a8d33367d989fe97c722d431e863b022e14d495095b1250e105ca4291d914e922d6a13863b0c7a49c45f1863b0c7a49c408b803b1eaa19bc00388b500fa33348eb4f5594ea045c01d93db250a14d47aa8417083a52148ec4117822e19b438b92df18d23b4c9b683e116b531a631d863d16b527060729548930319bc4e08010822f045c0038c69284e00ec4c084f7022e14d42f28ad702ce1a74370872120511a766db87470d3a4e5c3ca4db786261dfa634c98109ee00ec29a866f138200446db816704d617924c0c117000e18f431d927113022f8e78493fc930300ec31e863b24e214d41ef92f704d6260403e8169256633342b3498180760f7c97b826b022e1bc477a866f292a1074102879c84d717ec3ce41178a6a045c4c084f728ea432c1354981822e18ec31e8f291db24fccad8866f2ad248c403e92d30f0a1dac9ff43378bc62b5c3c542698cde0cda08bc11709ee14d453a85fb0bca178c56b81670b9e09a43c5d56f0ce22f8a134ced91205045e13481171f0909a601d863b0c7a1e7463487232051045e01d85b314ea17ec31d863d1db214d42b680df022e31a43c5940e822f3bd43c292d300fa19bc9438204807709a4826803b0c6e374a01dd04d0b4a09a4371875d0f2e14d408b918b0cda1c5c56386af0d62118c23381ff007602d44cc80bb0ad615a4247898126da0ef458881b7027650429e4ca5d141a28cca9089f69bfb0efc4f34117a09a169413486e312da14d49dc954b279213dcab580830e42119c96a8bc3135a090c3a18dfd00fe021c1328169022e12b42b280c2aad714d424d956b086a00dc01e8d68aad714d42b385f925ca145c23184a6a793552c29a8269277241342d286e30eba18ec31e87890f0a4b4c2b1831502d2311c9bc8566a09b09a429a93c90c6e2c24982847108de55ac8e08717158e4db405d904d07ce52228e0c339099a221403191c0aad709a431b930508de11c42cd85352772552c24d8ef8a79309a429a918b0cda1c5caa593c90c7618f4ab58b5b27e654bc37e53c98e2e19b49b694a11c7211cc79f86af27920b748f0556ba316552c1348535158e1c5c336863b0c7a26049388b5b0ada521405a95ceaa9709a429a8ac70e2e19b43d292df062a406c4c48f092a954a8631d863d254109ae337833704d555a62fc9225000e56c2aadc1d507f5503ea07890298d331a49695549861a0ed41d282ab072954c620e89acaa43598497d54a18e42598aa19c66f08e5462e8c59364a78b19bc3a3536f82ce3a3288fca0d1466447c5105141a28235a2784c63b0c7a0042134cf090f2e09a49e28fc18a6a4b7c3d28fc12052406e29a863b0e3a131c76985eb0ce656925d7cfc125be14d45d7904b0ce658ca0c7c1d9031e064c2b44fc1810656525d7d2df2ad623c48258169175d09a67e08269015e16a43b1835d1e121e5c54494329f8309a40578f090f2e406c584930526de03dc2228a3314de27dc18183bf03ae1aec1a7884d10962b944348c1d25f633241ff8225141a28841728fc0a03709a478487970a6a28cc53789f714ba0efc0eb8d0101fe5044427884b17e621a4092929b007e283480d94a0aa3f0efc94954eba0763dfc94954df802a005c18b8edea9431e54057835929420204b1e93231dc60922a50c795015e30ec02e85010bd6214c8e64c3baa5a3ebc61d501b815e14d41ac901b010206f499195392a8a092280dd3c707c62c4480d42699e121e5c31b863b0c7a1e243c294a1151216a4510902928620d74043876314ea25dca8d85fd25a24594a6d8269241d536e14882ef05c5535606f856a951316a41ad8a89000e1d8aa50cf090f2e184431b85470b6e28cc4fb8a5d077e075c68094111ca222c442783190a561ef432c90b10bee036ca0fc7ed11814f168c58f08a75328cc1df9410a1c716945ec4f09a78a4ea49cc934526ca36dca7092df1e121e443c7805d2ab6184431b8705234a564c0eb932d0d8a144487188cf0cb93c269b285350f4a4b7c6db93a927324d141de8f090f1a4c44382871d2702301c00691a52b2600444a8904b003203fc362924f109a) (q (ReplayFast.packedGroup 6 0x37d45188479026e14d41e98ecf28ea296c640844f143e0bf45d787051c0a239c4768a7917f62ccc8ec8771090203141cc965a975f04dc23c83d3175d3d562fd8a7892ef00ec09a8df508f204dc4bb8a789beb04d423c813700764c4496f8ed3154e2d26ad99038898728947028a28874b3fc429a8085098e130c03f86ff1b7a0394669948c83a706f43ca4135969204d41d281d31f061b0c3a5891b0f7a04dc23c81170a6a3b8c6fa90410b3a27dc52185111eaa020c76785ed1bd13d5609b84790a6a3b8c6fa803b1eaa40a27c1c13708f2045c29a8ee31bea29ba7aac79d223937d629a85fb235a25da3d9c0ff222a1eca59dc1650bd5074e01d813708f204d41d281171eaa2cec5a4853514de40a44b589db134e290c52e86c3033614442278a871232246c63f8ae51bea1ef4a7984870e121c2c2148def0fa632043e185ed0cbe198c9418adb03a6010a7aac5350bf60f4ca3a8c80874b04d45a4813708f24c441d28065061a55dc1f08ed3154e40a2769c71d098e2c0c80d4ecf87a6179423a81bb169d396e29a90c69c9b25943318b1f0d260aec9034df595ca290c7028a5c975f14d42f196230bc92cee23c8137022e14d455284c7098617e423b851b1d9d04d65d7813508f204dc08b803b0f3a37d438e8e4d16761e4471c81c108ea2e5259dcbaf026a290c08b8baf026a37d453786c30e962444615891915ca1c14510896b14ba28cc17e8fe7077e2cea726cb49175e04d409b945d1beb2ebc09a803b0f3a11e43c64135822e11e405781370a6a17ec2f285e312ee13040ad91ad02ca019c33a877107320ac415990cb0e8e475c2b382f903fe03bc09a903d04fe45ea5d7c13708f24c445538b49022e396c3618e4d0e0a1c749e595b3175e4434008800d05f600b4b3a95930e9624644888c7f15ca2aa461595a1265a2e247f390551bea186c6f84e5b826e11e49888aa7022e393438e95b3180d393609b847926222a9c70bc03b0dc12a9e2fd8aa6969300ec23c813725be1c7c04089770dc12cee361874b123231fcad089111552269c52e94f30c3658aa4bbc5350bf60ae41e9947491e31744a5d44e98e7a0dd223cc03b0c6e045c31d84790c2204dc274896713ae290448a8a6d14b64b7c38f844f0d8a14444bb8481085223c453c4b29a5a2174478a49778d8a113c4448b1318563f1c65a90b30afe1c24ad148f18bf614d48ec8f85124e52142d984c101be03a4a4e807c89d318442748a43165218dc01d88f10a6a320427481370c7618f401d879d0a6a3b8c4bb8f09001a53ba4bbc1370e3e1e3c16c940491e313a43088a4311e225dc594c5ed1b1523c62748637022e04dc4788a6f148618442148b3a92ef04dc27488f10a6a57f2478c63d0c76195e96f902889d317ec3b585fb1dea00ec31b81170c7a18ec30881370a6a151c2db87851562195c64084291502432c47894852a3616cc3a5891312222fdc55484e91bae082437d8743012a489a274c74b123231fcad0891b0f7a13a44ab8993265a0adc28884810cba11344de44e98e96246463f95a1165213a2478c99b139e28f452b8c07056e144436d8d8b0e96246448d8c7f0f7a120483e865d0896073c69d4657826e2ac431e863b0c6e184408b803b0cae23c42d9897691e304dc01d81170c2218dc31d863d0f0a2ac432b84c10992432c2fd853523b2037c07480671fe223c232bc5fb2a3616cc2a385fb0a6a52148ec842902362d2470b898b137e28e45098a252b261b0c543839b05fa0adc488891b0cae2bac61587bd216240d406c87e50fa61c2422b8fc69c2f151c2fd8535290a4764214811b16762d2269dc7b1118217da59dc6c90e96246463f95a1123a1eec4888aa912262fec9268b3b09d228a450b92ff0a223ad41df839b29a113a6364874b122230ac48c8ae518fe113c70b90b3196a12047e380a9020e1ce427492409693266c4e78a3d14ae286c5168c070db614441cd874f05fa0adc6c5865715d62464488818318fe30ac240903508963e0a558c7850f1217ec31e853525be50543d28f090efe1d1c72686ff242e17a245ac21b04fd173e22780ff19aa444c72d87390e7a14ac384869715a612961e48a9a826f04dc01d8a72826f509c09b4201809e04e209bc1170a6a08042f18bcb0bca129453a803b0a6a08042f181370b9d1a7636188b48b9f432c34e4137840204dc29a85e50bc62b5c0b385cf1b6e485c9cb85cf071e395425c8a9f801e240a252d4d9201904de0428201022e00ec09b879d094a1e3209bc0850a6a08042f188a30102179408b803b23b23e14afa818901660f7c8e18e6f01de167409b813507be020404288dd0dd62a043a5891915ca1e5461d8a9e91e322ecafd88f0953f29ac52c8a3f297a282214cc313001e0a6457a838e953b2d2424448b58db628f2100d427040218f408b8a9d26f24fbc53a469d990229cc51795fb14390806a138a750076045c45a869d0e862a7c54e841b0cee0a641c7839904022a0431b863b0c2214d42a38e6f1f521e14539942f0e960b9448c8911123a31fc61587bb143a2964ad082fb1712100457580c5206a05ec2b485b302363d2254ec117007618dc29a91d7018a29d454e8a72953f18f431d8f09001e19da54ecc8115021d2c4898bfb22da287234ec69d116b18f431d927f07be2bd49fe469d94ea1a749bc81611e52) (ReplayFast.packedGroup 6 0x24644888bfb15ca2aa46158a6f1fe21c145b180330f65195ea6195388c8f02bc54084290b4e45040248a7903ff29bc3a9891317ee198ca2f868682d7030408b8129086a52e409b40c18076045c094813505722a0421c8435085204dc29a85fb0bca05ac0b3815b00f606ec05780670cea1dc4926839905620acc3a381ff018241ac1b1856904fa16648bd8eef298e12363a5891312222fec5548925295e084468089e2818302bc29a85fb0bca2a042d38d8501821644062914115d60124a64416b8a6a04d42fd85e50252045c21c93e900ce2a9c0b542b9822e10e421a81370a6a09ac9b6866d0e2e2a949e98d1521d6506a09ac1370252045c21a81350c7a18eca5b93fe826b00ec31b8117026e04a421a81350c7a18ec29a85fb057212343238363175e15a424f86570f0a1c7c61d876f180e0e64a754657886a2a0432b9489120d195e926874b12222aa4a5a932d234a547c5694647800e04a2246c5fb022e04dc21a81350c7a18ec31b85a70ed6001c3c29141291200da09ac63d0c7619b438b941b18d226242468646825304dc08b803b0a6a04d432b85fb04d604a4aae879301ca15ac2cc8c531502327ea378911155253c2629c53525be3b4c8924793825204d409b81170a6a1e4c2cc92331dc654f23c9c1170252557409b81350cae09ac2fd85f925a200ec29a8793015e3db428b8c5320523ea43828cef094e158464f4cef950211147724c9f924e12ac7aa807b043619d41878295068209941034c538102471423d8cef1ea91e4e2fd8fc1026d04a609a865718a6045c29a81290f2649d42cc902d0b211e4e3c9803b026e04d432b826b150214d408b8129193e17ec6298fbd0e0a1c74863800d006a066c8b64793807604dc09a865704d614d408b8129193e17ec6298fbd14f22a048e183bd0f25470e926874b12222aa452e8ad313ed3ef676995b30019327e2d394d48253195c29a8137026a04a49a681170b32327c7b6803b04d6314c2fd8a812052066c7de8705218e00d48b6ca7919971d2c489891117f62aa46158a6f0f6749344b589db146629744fb8a210f66332a863ca811dc9413660f8a6e9f7b195c2fd813518a6327c29a81371eda40a47d4d2d12b1a5202778c74b12222aa452e89f723fa288264fc137026a195c62985fb1da6571a094c1350cae314c09b826b0bf617e408b803b0a6a169c64f8f6d0a2e3bc48c981289edb020c26391cc9de32a040578517094e111423d8f6d09921bec3828ee594f2396e3a5891915ca380c5374c9f826e045c76993cb2b66431a629c1370bf62ac601d89958e3e1b82094c0af022e14d42d3856b094e12c406f8129238a164423d4657826a04dc08b803b0a6a2a941e985e30bca130432b95bd2762559485791d700ce03144ca8ab12bea585403d936d0cea0c3c10c8295040e0894abe93cf0e0a528c6294ab18076059c64f9038932b020496f816a8caf04d472d8116826b2ac409a85d125a204dca5d93fe826b195c5588637026e045c29a8995026a56f49d8956523ae521426484c109ea3bc4033863d0c7604dc08b803b1eaa40a4677c07d052219d418794b2826b18dc4ca86570a6a475c06281170ace169c01d8ab1150204d453c4995826e19b438b8c690cae04dc38b866d022e00ec29a856723ae2b1ca4280b5099201f47d481ff1329195e558863d0c76195c09b4ab18c7a18ec31b8137022e00ec29a85fb1f0a47642d382b9290a13242608ab12afa0314540813518a728c452d88b113e904d63a5891b17e63cb4afd813495632b1c3368717016a1dfc5ad941b092a191a15ccab129c104de08b81371dca10e453a81d38bf655f209bca751dca314c09b85350bf6179415c81d30a6a17ec8ec95650572462c6774ee5807629cc53a81171f7a314c9d08137007614d42fd85e52152178c8268d85093e12744518ee5010601840b5801322da2a043a5891106c609245548a2f2646343a8b6cfbd0a6a04dc2fd85e31146314ca504fbda84e3ef288dc4fd083a22127dec137022e14d42f28fbd14e9074eb1e81d29cb714d4ae68e5aa0370f7ca944c5394ea314c80d50c780224b92823c3e102ce44d280dd42720351e4e3ce8792a03704dc53a811715ae37d66fa92ec993f4cb48d2874f03ae246c5f98c44975f46043b84137807629cc09b878526c904dea1381368c8f25dc64f447992ee37da09bc63d0c762ebc08b8479026e559421c957d14e904de53a81370c7a045c9ed8647086a4de424e848b00fa32849f746478a6a00ec08b84790c8e18dc80d91d68c8f1ae4540856312ee191a80dd5bd018a40363a98fe792362fccb004ef1883a3bc2677ccef0e8d3ea6373823f0ac619c43584df788c6109a23cc137022e14d423c92431f5210e49d093790ad2057c24e849f00ce29d431b803b0e9e0d8c50e8911145e2aa452c87710ed60e6415882b3055a1e246fb82e3050a08948fe89e29f53005431d853523ae52142668a751f07368c3b84479826e18f423c9379208e4e7223cc11723ae11e40ca939c9eab1bb402584aa9beb018c21c8478975f3c240068a9e970f1d1c4bbc66f0ce201f223cc5350ace2e1c8eb413794ea18dc08b8c2d0ee20e6472a83ab075a10e488d91d9248603143a7891312362fec5f98d45026b285caff89e4822f00ec09a8f55022e00ec09a8a6d12ee020c52085110d8a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c1128f3f0a2a557c23986e70ac5195e4888c2b212e2972323ca5b142e3dc45014563949e289c50a8f711401129672889e282bf158c01d815f0886028c31b861114b228bc28f84a50c8e4624655464794b228bc4e9899f12c628743238a091086555c4f944a58c6e00ec2218a2f014618ec2528a090c8e28747ef8a748c8f0bb417e839b04224c1c53a83bd0f2e4bda2e9c51f1096316c408834d212e198483a456380762932252c6e517c5057e0af8a7288f314ac39e84a52711057e31b8a59007618440af8a810e96246c3de8f05122230ac48c8ae512262dbc46e8a4d0a3e2eec84b8feb21a629ac8c18b31083711547b9415f94e61b3c0af841b0e4600ec31b82b70c221d2c488891b123a2aa461587bd0f76293452c8a2f2306147c84b8feb088a03dc69e93e106060efca65810714ea0d3411286b70e8625dc06e80c30ba655f40328479147e0cac504821d22b23eca23cc44b2369106e39183df061a1e3c20d879d177e05a45c3415f94e600ec308863702be11e22a7cae90af511e65408103856e28743a5891b0f7a3c144888c2b12262dbc5268963133e296453590870a3e425c7f5845708aa2b6c8da81030573449c3cf415f94e6057c01d86370d9e18443a5891b0f7a3c145268a1d0e9624743dd89111856244c5fd8b6f056e258c4cf8a59145e4614843909707360bf41078adb156a3ad45758a97019a1c9a0afca730d9e057a102cac10e9d057e01d86110c6e1d2c48d87bd1e0a24446158919176a244c5fd8b6f0e46057c1028a4d133e296450e851f0aee111415c8a0906571b9c4a642b984220bb419582570a9e0894a118b52840b00ec30886370e96244461583df0e46057c31e863b040a3b642b18c2905ae1ad42228a4d212e2962102c15f0e460f7c3c7879d0c6e00eca318429040a106c3738b8702d241e41cc951c840b106c3a18315062601f423184790d6e177c25e82d71caa0e4a0afc03b0c6e1844102815f03e21a74323415f8c6e18ec308815f0bda29cc24f86b917c6325a0afca7505724f9c0af42b98c6e18ec5f1863d0076013c2d68361057217769078b7a857307640c8877082bf18ec31b863d24e24f8439182050de208fc15c823f0e8e25dc33787711b4613342f4815f07660bbca9b42b98e861adc239841d002a4fb42f4420587be08143c28a750bba1daa102c3df08361e3c3ce85dd05724dec1ef878f0f3a177420d82050cad177655e85d315e1106e3a285dd15f64f82102c3df0f1e1e7477a803b0e861dc472a841b040a519c2ef8afb00f9106e20d843e8caf1e7432b85e90e8e0c4ca27807c8caf450c3ce42b985720f7c31d86370cae0054614847305ae1ad232bc63b0c6e18f493882b907be1e3c3ce8ef500fa25dc4d6928727e6081215cc3df05720b3e3ce878e857318f431d8637057249c437542b987be1ae477a803b0c6e18ec30885b727c2001c976806509be519c2ef847300fa32e418a82cf05ae41e41cc82b914e6191e3a5891118561dca15cd357044229cc18a874b122230ac04d94cf0236127c15c80c5018603dc3238feb14b1191e0c180d9283e17da24fc74b093b246c3de83a59f4a195215cca1d05f62baa135c1c10f2907fe35e827f044a1a545aa8a8683a704944d7416ba3da1d3209bc04920c104d688d85ea82530f843ca4117809209fa085c3df2a69030668c89b6807704dc08b803b0a6a04a421c80c1026a09ac540816b062203940e9849d03fe0ae40b2810b0186044464f42b9801a3b5438e83a525a107fe08b81290872030409b813503a62ac20b5c03b022e04a409a826b018210e421a813703a60ae4382816b00f6195c33a830f052a08641038225294905ae09480c1026a07fc08b81370872074c0b59028857304a4060813503fe04dc08b84350872074c0b5902900f63fc432b41ff826e045c21a816b010252da09ac0c1022e04a421c81370a6a18dc31d863d026a0c44072800d0e3e2ca49218ef70186177c0af8f1500cd04d631e863b0182045c094843903a640a409b8117025210d431e863b296d030609a80c1026e045c01d8535057207fc93a85990b2204444ca800c83ff127c01d8129026a09ac2148117057204dc060849d14f202bc54085350c8e1c74006819b02ca17942af914103fe012477880331995191e15c81351c2d127e01d82b9026a265409b449da5be3ef2135c117087204dc29a826b26da19b438b8aa527a6122a15cc1350182004c08b8129085204dc01d85350bf617948d692992486432405f80b3158e42a42cc849f057112366e886fc89172c4468a90eb0d6d04d609b863b018218f400692df026a18dc9d48117025204dc31d80c10c7a003421c91d5248623c40334135826e18ec060863d001a1c7c96f86370c22004c0948117007617ec92181350916493454085fb08521d344898bfb0ee2001c1cc82b9091a127c19180c52151123648e87bb12361ef464889e485732a041b182b90917287c5188a5b13ea0efcb3c42b98ee20e6496582d122f612347774135822e14d43368ac7016a42a4245849d0d5d030609b8135018205ae29a8ed31ed9030601d8117025204d415c8a81086a04dc29a80c102d656cc03d8a790c8e1e4c2cc858f0dc211143828e5a8c8f14d409b8117025205ac06095b3026a0ae401d85a72326191a3c9c4390cae066c540874b1226) (ReplayFast.packedGroup 6 0x4b7c5354103807615c42ef810303e2265696f8a728f271a441a8454f8606467a081c54f0bbe1e4c08182b70a3e2a043a589111856434c537891915ca276c519866305b62cc44ca47938206055c1ef932685b7187c8e34103807615c42ef810303e22a043a5891d0f76246c3de89191c420b6c048808d21b226ec32f83bf26b10b6e2db82b7007615c42ef854f0206055c05781f115020b6c552851f0e96244461590d31226246c3c9861f0c361ec46f7889d15622b061df884295632dbc5dd851f0ae2198cb2483e980120c147b48f0f085e0fa23c9c2b7007615c42ef854f03e2147c3a589111856434c4898b6f17762aa43c94aa58a3e1d2c4888c2b21a624743dd8aa9123238844898b6f139e28b41df83031a0232fc1a789f1044a041c421857711e2143c22584f122661cdc51e8a0705ca01241ab828291e32eec4788a9685b71d2c4898b6f177624743dd891b0f7a24446158aa917f6009455282db011a26dc66489ba85b7186c30f924d0a3e1d2c4888c2b21a6244c5b78bbb0ae22a5c16d9648954b147c86985711e0a1e4e2bb963b0f250096926851f139e28b450d83bf197e47ec1cd8f1d1d4e210c0128576932b2a5c4898b6f17760b6e1df899482074b7c539854f07be4b7c28f85df00760adc54088dd0e96244c48c891116de2b946158bbb21a62a9416d8e6f020629ac598851f13a6287430f9461152d2a961ef891582ae1e52081c571020518ee3a9891912222b9455490552521153e01d8a4f0bbe2a0c2a78a2702ae02bc31d861b13860adc4c7861f1bde1f0c52589530ae202143a58a4d1232244438f8c7f155258c41df94f51a024a44b0b80430806342423d8a37009218f4a0c87948c7b13d49a9463b8a9e177c01d8a4b149e15c415b83fc8a9f00ec96f8a4c88f3115422b84790a9d177e391815724fa177c16c863b122a18f24cac913123a2dbc3dd88f0922b0ef415b884291e31ea43b948438c36187c28f874f1226244448e8b6f18561eec5dd90d30f5255fc54b8773aafe2ad234ec0150cde18dc35b463b8bbe055c93e82dd09ee18ec93e872305b218f67278a728c771c8c3a789111856425c2228f3f28464cf451746378a8210748e645df82ae49f416c87230076415a20dc7c305da56020abc63d0c76055c0078f09001a00f420d803b01462784901441b82ae18ec31e85df180e2454784863d0c760034007803b1f022a1c44f88630c6e4cb4308891118563fac84b891b0f7a00b48c18457150e246457286c30cc6106a2efc1570c7a18ec784815f801a003c91441578d3a057c0ab803b0146195c2ef918d0f2e19b438f92df0c6e184452e8a33141a0c0c1df82ed27921dcc2229097116e394c3dd834d069e3f241ff822501ee28840e486b123120d6c3d9c75526311dce2ef803b014646343cb86570cda1c7c96f863d0c7634f4ad8911f27c2001c707892728351a7601d81570146057c2ef918d0f2e294232bc66d0dca47422efc03b014619b438f863d0c7618dc16e82d91a2a3cfc38186e324a9124e5438a2c84e7147c489891110f230ac335909704e63faa0abc03b0c6e124c0ab861102be4b7c0f882b714de0ff4361874b1226244448d865716de2aa43de803514ba115c22a8bbb1e0a4a4451943fd8d3a291a0abc15f09261dcc0ab86610e821d0c3398675150201f401d86110c6e0adc0af92df03e21d2c4888c2b12361ef47828793123a1eec554891310aa2fec5b7809b0f6600d41fe8a5712ae460c18194f5197e08d404c9499080a2ab21fec0350076184431b82b702be4b7c0f88f050f26026c38f851f17763fac07b918310860ff4b1d8611299a0efc18180dd018605142ef87710dfe0e64143837090873fac01a924d2c76286c1df8107004a32fa3d9c03b0c2218dc15b815f25be07c43a589111856246c3de8f050f2624743dd891915ca425c52b83bf0f65055e2498a810ee6124c421803b0c2218dc15b815f25be07c43a589111856246c3de8f050f262aa438f815714ae0efc78b868f013246cc50b4157806a00ec3088637056e057c96f81f10e962444615891b0f7a3c143c98aa912262dbc5dd963b0e96246c3de8611230624446158feb12262dbc5dd891d0f762aa45fd871f056e0efc78b8105020e00948d98a1a804b00d41cd8fc9004a055c55b48438076184431b82b702be4b7c0f8874b122230ac48d87bd1e0a1e4c48e87bb12322b9484b8a57077e198c3d9c69307fa33723c9d3bd129628b451485770af604140838f0f0cd60c1496c477382be4b7c31b803b092607c415b8611148e292c34eca83144e263c4e18953077e0c0c3a98911155230ac78b834f046a04140838f0f1f8e15dc38485292521124e0af866d09261e749ea918c8927124c0af803b149e18dc52d851f25be28c433686110d3a219444487731416525422287928ee74b7c518871f07fa1dca3c9c66d23a21b9c8dc8a408ee70efc7e4955f143d1a766158aa914b615dc1df844521363cfa249c74f0d3a057c31b871f25be0ff43b98a290c6e2444554891918fe19b41df8f17044a3cfc3588445237228e43738493232a191a3b9c15f122230ac336871f0c22425c2228e448e4f27f491091868d3b00ec0af87270d3a1d2a393c66d0d721b748e88a008d3b057c336871f091a057c1fe871f25be2444554803b144e18dc336863b077e)) (q (ReplayFast.packedGroup 6 0x24644888b6f1c422aa46158a1d05b6434c84382fb1412590c1a6846784563fba173cfb701120b9c1fc433794e60cdc18c811707c2046416c8a9f00760ef4526874b123a1eec4898b6f06ce258c4e98a5914121ea40448f86866f045c1f0811905b200ec0818a4d153e1d2c48e87bb12222aa44898b6f077a0ae42708a59143a1ea48fd82fb1d7246d215cc3e115ea003415c42d98206055c01d86e725a62f0c134846705aa1d046298c3c8233045c1f081030232097639081ff801a07fa08cca73092600ec0ab8119022e0f84081874b123231fc12e92d304d20b6419b807f0ce21abc1bfc4452c1d0976249803b07520c342d6810304ba1bc21b0c7450626177c03f43378026150c0b482430bd6446c35a42d98926055c13482d527ea01fc19b837f02d217fc10d92091302552208cc1190076040c0ab811707c22934969878b03b216b416c804f06c217723c5c1610c022b5c3c585e685b3124c1f092d300760b6416a93f512050b5633882d485b30f84969826902d20b6403f874105ab08f4aac4119807616b408b83e102061ae43788119061a0ea412ec2d5072a0974127833d130303141ab8fe727b10b56186816102d207649cd826f04e20cfc90793dc8233055c37886b9007616b408b83e1077a040c52689810e821d142a0854316b604644c4823d0d6e111427e82d502c23a4c1c581d9040e09bc09e8afb14b6287c83189f4930300ec0818157022e1ae452682d9120717942f69463086228fa16cc3e102d20e2416c88298bbe4e8c03f45df807647bca9d898085b30f8457a82b98022240a08bc2d90572150c2a0874502ae1e5408185df02ce37248238bbf072e0e4417981f703fa0e641d6936f1052045ca8e8a9f8da61b3c50548298d721b9ca8e42d982ae1e5439082b90a8211cc2a187450e821c1401d810303fe059c6e48bbf072e07f435986b914e629340cd874b1232388463f8f45105217d416c4829947e127e86c8829237243042258a588573127c0ab87950e42126c382803b0206177c0b3918b0bca17ac5df8885223617b43a384030572314c94f42b98d72518c52c8a4d14e6147c011874b1a9e244c48c891116de388461590d921a6287456280d505722b6a2efc72103fd127e0ab87950e421c140ab849b020600ec0ff81670bca2efc2f682d985b2124e36786d114810b66a3180230336293419c874b093e244455482d9039219440e391bf01ee0ede6688a1c867310c452042d98e96244c48c891b123a2dbc63f87bd0f763d1432f90f50a223fbc51c9087142507fe0088a9e8207055c01d8103014649f4249803b0206028c39181571abe29d2081c10302ae4c9c17086e08207040c0ff8a5b16aa1c7c73382d905a6055c2ef8a31077e14ec01d8a4f01022ca45bd83391916163c27a84c1076e16844fa8f552026327c50f433996f6055c0ff810314b6177c5188303077e2d545948a81015e14ec01d844517c6164407b833909ea0edc258803f1922282c02489f503ae33b2648ca6d2c4208bc4268ae518392f8e5bd85df02ae07fc0818a5b14620efc5aa8b29015e1c7c73382d905a60b742d089f50dfe13046348a0b289658825bdc1ff02ae040c52d85df16aa2ca401d871f1cce38e40408085208211d42da8b4f021a5542594c71f1652399a5aac1ff14e5265600a96368d3b11148dc45df83fe2652249c66d27a907fe0ab869d0e3e1b842498157010a177c34e871f16aa2a040ff8e67077a0b741698e390c6e2dec5f186610e8650642608157015e1d2c4888aa9170e1d2c48e87bb12222aa448c8ae512262fec5b7957f1921327e8a7957d2b222af2648c53b060653d478b834f01ee1edc5a78591088a11d43498c690b421c24ab3836513c627ec4bc80fb2afa031496b85ed0aa52e1e29d8303069e03dc5a7859108ea31a42d08a0717da27c25bdc71f16f5124e0ab80850bbe1a7438f8b55150207fc73382dd05a638e43c6853b007628b424986631232246c5728bf316f62e1c5f18743283213d426083b719222d3c2c780f70172500408685e50b6a3d5479b8769157a086c1a14c91945a14ec057844508ea1a5c11789fd18d2164425880f7021a00fc7dd89e698d3168424b828304fe0d8c10d8abd2af918de29d803b015e292c51383030e9a2aac489891114022fdc554834f01ee2d3c2c884750b42124424b828304fe0d8c104821b157a375a0ffc1570bbe1a74081803b16aa02bc5408a471452295c3a58919077e0c0c4888aa9069a18dc5558a0318fe198c8f982d32832314c51c8511237210c42448aed0d2200fc10481fe98a70edc27a863d24da129a5f1c71f27aa1e525c3c081238a01f25bdc081010a522231bc081010a18dc23d4b5582ae1a7438f927d165319b489f4af1a372284a429ca272372289234ec5df15e2055c34e80af0a760204042803b149a28bc5358303150e0efc5558911123a282455487bb069a0d3c11280f7169e164431b888508ea168424b89f30fae404c1ff8a1d05ca09fc10b885300f918de00a86368d3b2bc429d85df010202140ab803b24fa1c8c16e869d23822d3c22284690d9e2bee3a5961112312bc60818a588bbf177c3a7891915ca2bc41ef8e670e0a02140ab92df0a76126c27b808111ba2a043498445169e163c95a81130dd604c40998d7518762822578c10325be29622efc15709ee) (ReplayFast.packedGroup 6 0x1c5c370409983fa090a00cc157022e067c00c80718e3a598a012ca1520fe27aa00cc02502ae045c0cf8103265a00ec367874b123238844888aa9096e295c33180af15ca31fc489885514520c0c0cd8a471326271c4ab83bf197e3e24112856308f6177c51c809918a6285c00c874100e241ba00cd4450e8a150c00c82170baa081c2f38287028a34941b845df8d9e46e4218844d0d224b5ca4b8e4c8ac715041e984c9157a17aca6093ea896f28a4181936d0e2e19b471c8cbf044a1adc35884730dce191c1fec98d288901c6b1c8abc804b045c0ab83fd0e2e2a0401d819f0ac60b6405787050b6e1d2c4898b6f1776177c181851f122230ac16d891d0f762aa45fd83bf197e55fc3d48989004a01c411884b711e100965528024896f2eec7d184b68bbf147c3a5891118560b6c554891915ca246c48989bb145a097482a8b6313022a6c1838df08ac700ec3a5891915ca1c5c38289531386263c5138a4b1efa1a4c22b863a87fb067c08b8157122a38e41fe856308f616dc01d819f022e055c540810307c645cc90f874b12262dbc3468bbb123a1eec4888c2b1552246463f8bb505b202bc55884b3033638e41de87a92afe177c78b89890c791a363a0936324e603142f68d208c7b040c1f1819b16de2eec5fd88f103be08c4aaa80248bbf2a04516825d21ee47dc5128c530c7a27f401f95788ac7045c1fe8157122a040c0cf83e322e62ac42608e39077a19b43a789111552158c3588225231e3c5c2ef45638e9e24743dd891118562aa448c8e210cda1ae42b18303197e089435b8445212e210c74f8eb907fe194439b45638e9e2444554866d0336158c79f8225231e177e508914f288a372c3b845638a3e1d3c4898b6f0d7224743dd957f122230ac19b87a91776246463f8bb5088a11cc84b857d23721b9c30d80ff13fa47dc86b884287fb055c08b89150206067c1f19173156212cc0cd8e39077a00ec4a989c3131e289c1818563015e11ec5258a830ea6244c4888aa9197e0d3cb0b8237046a04141fe8f0f0c3615cc31d8ae90d1a177c4054ab1a7a2372c2f5456387c606dc90f866d0076289c181874f12222aa4b188cbf044a1adc3588473092a1264373813b2c5a158c1978ac7131b372caaf49898e962444615825d12262dbc5dd8aa91236260478b863b046e1a4456090968d4348843504981877e0f1c54b8def112e2ac2478cb6f1776273c51683bf16de1ea428f88f10cca10bc69b880b2a0a11448fb48f186060b9a2efcc53085a28da2eeccff1e6d067e08b810302ae00ec2ee812916921c742638b0327ea4fdc2f5844102c205a403388f1120d04a63c59039033e0f842ef812891e319cc9c245dd8bba045c0ab88f112071c7437048f191e20f842ee8103205123c62ee8157264d177608b810302ae1e2c2ee932d07c223c23c5c71d0f1523c602e8795265a067c2efc1671cfe177c03d86f51851177e5b9938c8bbb045c478871d0e0a177c0ab81030bba2a043a58913123224445728c2b12060f844c48c069207055c08185dd0f2226044c4819f02ce39fc03d85431205262682a8b6f1776147c0068011001e097416d889f0cc62d8c0048a9a9303301c0cf81671cfe4c2c03d8903aae6560caed48f182ae04a408b85df02061774540874b12262dbc48e87bb12220b643ca88f112061e2e2638b0327ea1e2a481c3bd177630ac28f836702062bd400680110cc6097416d889f101e1ea417d91f701120fe2478c1290bba301c2638b0326161e2eab982970dfd177e08181570076177c38e947f1f02067c0b38e7f29c201ec56b95831cb22dca2efc157020600ec09487951f02131ca2b45dda6da1c5c33683e1256d0b9e3e58adb0f4e0b9c08291148b5b19c44bc4117822e29d22c5d19b24c10fa615582a2822f29cc08b803b149a2964535874f122230ac1f4825d88ae09721f4c03b149a1d3c4888aa912322b9453586c30b6e162c1f48237078e36d21f4c51f122230ac16d891b1226274c4cf8a971bde225c1f4458b8076293428f874f122230ac16d891314d61b0c4e9899f12c6055c382870b152e1f9c2d68795077a162c348868d0afa0d2443c43e98a3e29ac4e9899f12c623741f488788b5b1d3c4898b6f0a3e51822c5c75312262dbc48e87bb0f52147c4888aa9069a0d4c18380ff01ae4d646a7449f87ea197a233c7710732263219bc0350062162c4c942e78fa61e7c0828c74822f045c539425d8c36425a08bc03b022e055ca50810304ba29340ff819b133e274c52c8a2f077e0c0c367874f12262464488891d16de388463f8aa918561eec1a68b190f520894173849f147e0cdc02486e706ae4c8a19bc99f12c62824233964285cf0c0c1df851f1d722e2c478425d8076055ca50810304ba2874517839b0d9e5474373924d0e9e244c5fd891d0f76244455482b9145e2c648c295ad1e2e012410482e51c690b6601a80311a9a264a12ec1ff0336097415cc3bf145d09765268493143a1d3c48c8c7f1e8a24743dd891316de55fc52c8a2f2c0a28fcad6844b05d623c208cc51103ae27a208bc11707c2040c12e8337022e0f8408c82d90076040c5268a9f0b5a29cc18c83bd06ce1d2c4898919123a2dbc71087bb21b20ae42708963133e296450487a905cd16b65398337022e0f8408c82d900760ef45268a590a3e2a7c3a58c7b1226))) (q (q (ReplayFast.packedGroup 6 0x1acc1128a59192e32fc424884d109e212c5b78bb510e621a45dd8d3701820cdc3d48adb085e10c43cf8ac5142502be0ab80190f2e1e4401d80a31abe1c5c607844302061dac945936a80bb00ec00c80a302ae357c38b8797181e040c0ff400b80760064221844502ae1e5c3c880a31abe1c5c58281650d461d740de81350a3a303c2a084731ff6002c2488a2f1eba27cc6e18a588017291c5138df9001658c200cc05d003229e2038cb3f209d00660948157026201c4098812900ba00640818157207228c401d8a4f015e2d3c956810f038213244fa8e670c7633a450f40af94620efc2228303033e29b481c803b149e14ec5408663015e1c1434988ed166646e452085d708c227d431d93c0815f28c4181819f150211146488a0b14da198c01d83bf015e40e40cd8a4f13ae259c29d8e670f1a07049398e390b2217b455e85ff0ed211d42d08ff1092e27d448382492646075c634836305ca0abc18883ff068621a40628abb1096359c2a98f170d1a1a4a0cfd039146200ec527853b26da1c5c33683bd038238e45a7844508d21bf4a228a41050e287c8dc839b06ed04a602e810302ae04a40988903169104c602e8a72825301740818157025229ca08bc167110901760ab8019022e04c408b948700ba29d2098d2af278e399a096ca3d1faa281a02ec1170032055c081812d176201743c59172825b045c00c81570106040c09692af2c3904b60cf81170106006429d8157025a582c01d85b503f504b608b8019025a1684b17412d82ae00640cf8a810a761d2c48c891118fe2aa409883bd062e2d3c2c780f7026604b46688a1d07520c3419f431780760dfa098c1170032055c0cf8a810e96246457286eb11ba14ec0818e670e0a14145358695169e163c6ba8225026204cc9918a08833f00640ab811708e22d3c07b9121077a020c08194a1033e044c64492a70e9e2b5c4888abd0bfe2aa4aa483b6833f14ec238858f169e020c08685a106c220a208bc11702ae040c00c853b03e2067c99381c1169e11143a7891915ca0c5c3828a8120990c5e0cf81570dc1045e08b815706e2067e0ab80190a76040c0f88117033e0c5c71c83fd03822d3c23a85d7088a2a043a7891d0f761054382863b0ac5105600c81570a76040c0f883170382045c0cf8e3907fa2d3c23a85d70e9e24645728a8124e62af422285ed077a066c2b887750b6e3fc412485dd288a198420a84230d26191a20ac01902ae14ec08181f1062e070408b819f1c720ff45a784750bae1d3c48d87bd24e617b40cd8bf30fba2af47f88249082a06f42db87750ae20ef422285dd288a4d8c0628d4f12222aa431b86470cc224645728a810d2e56a4346c70925ad191e48e87bb12222aa40ab8103003214ec0f88317022e067c71c83fd03822d3c23a85d724e617fc1de80af13e22e1c0eb82e507fd18de39e89bb145a1c2496b834c8bbb1d3c48d8bf30fba24743dd87bd12322b9454093bf0ac61c2438595a90cc655d43d888c90c661954399858a882b00640ab853b020607c418b81c1022e067c71c83fd169e11d42eb803b0e9e246c5f987dd123a1eec4888aa912322b945408445077a066c4e1898f144e292c20a863706063ae438482e51e190c5e1fe811702ae2a0401d80190a76399c081819f03e20c5c9568b95099203dc087863b0e9a4934488891b15522fcc2ee463d877e009218bc3fd022e055c54080191cce1c14081819f0a7607c4222831708c2175c31d874d123a1eec2b1463b8a76511477186f3167623f22ebc10f232d158e2118b5709370efc9df442396ae28b218bc3fd022e2a043a5803b0032399c38281571502111448c8ae5082a24445548c7f0206067c057853b03e2410480c8bcb08ea3b3c2da8015002e2af412493eb1bce334c1548317084646e4913442386ae09f220acc1f14950ff60ab81030032045c0cf853b03e200ec9b687170cda50ac1de8e39038206dc9398b4f0b222af43b488df088a11a46f3944511fa16d405a874f297e246448e824b18fe1eec1fe88530e9e24743dd891317f6246463f885524d62bc21feca272a8e28dc50a8cc9092648442434117803214ec0ab810303e2045c0b2c53b038206f409a8b4e822f040c00c8e6702ae1ca408b853b03e20ff48e08885169e05140b286a9268e10543a7891310aa28bca698a1c882b0c3c6f343fd8206006473381570e52045c29d81f108de19bc5ca80f70e9e24446f38aa905f233fc51741f1801a175a0cfc53b2ae60a5c1d58e471566067c73988fc822f006429d810302ae00ec24d819f022e175c0b38423002e22120cfc3e115ea004447e411782ae040c00c8e670e52045c0b3853b0bd6446c5ca810f01ee00ec5df874f12362fcca104117a21a2c145a740198076045c0cf801903e23b4408b819f02ae00ec00c81f10e2e1e34081879d0cda4db481c81bd1c720ef438b8a310076293c55884b307fa287c181866d14b6147c1cd89c50ac63a9c1cd8bfb06420c8c33689d71346259c49b8a0b096e083c20a85ed15b6539c3cf9107047a2a344054563860621244338cbf1f92089450586b1163a1ada25bcb6f17f64e542a84019807600640cf84b70ac5177e385959c8ac729745378a511466147c3a78913122224745b78aa918561eec5dd833704ba0b6c18183bf197e55fc3d487a0896f006408b815706e3) (ReplayFast.packedGroup 6 0x437a56ed13b01ee1e5c29980130126044405d800d226a1d1c4d086771e2a1c14558884b12562be2558d24d25852a9607b87970b3614cc30881c3254e044c3248569010a1da41f58af7249a268463095d3125526865118a3522724bfc5f288fc9207166c4d0891491a7277437486e5154a4d243cb859b0a66240c6e791e9169626c407480df01ee019c21b8ef91562234c53b4ab18f4a3e0a469cadd21ba212c46949038f2e166c29989030b26163c07b810d021e18445588a7721be24ac4258add9c622872558cab1000e3e12558c0611e0e192427f8fc515b9240e032879702361ae42cd8533088a2f2c8758903162e03145588afb15e629da57dd37128b6108477c4af391ba4374636892b1ace408a147c313051d2ac603290eb23d2166c5e584450f2e1ae4299857115622b7486e8af3002e11d42818b0901ee237457c892b1096359c34983cb19a2286a57cc77906e32a8c1b84af39b263be2578c4210e8d2b7629994df26e23be2558d24d1356277c5388a23146a44e4331839b0646210441d8bfb15ca2aa440788670d264bfc0548eb50e123d2a552c6e513ba1d5c37486b90f2e166c2998aa523d224547c285ed1b9e1da4a49874315ba2c242c986111dd211145e586fb11ba29dc86e8ab095bb2a948f48dcf0dca166c374891513ba1d5c3b494930e86086c299804d2a8a4e047c286b90f2e328c04081c304924c1413d84452ba223742f68a7721ba2ac41b88aa31256359c3498ac18c2e2982558cc61125624bc6b387bd0d265622552c6e50dd226864d089b0951b35cc5124a83a15217ec83849b18b3614cc4d849dd8b3614cc9a28fc30ec24e643728359122a26844d8d109161126862cd85331312263604181c318724c124c4d2a7022615a400a89818c0610f248ac5330ad64d340588015161253a42c94907a39e2ce46e980b1022242a43248f110a0e099498e49038b5214e4a6a48a988fa055c76b885114a6223455d89df135625bc288848911522c3c39c947b214e1552454c211041e20fc55d89df135625bc53e959b0bda3f743b887c1073235ec02144919ace316c425849084c72224615896084b310d43a3931514460be451a842908fa151c2d282630d721ba43718a0f14e208441178663207e22a412c8d9511c6011442488450f82341419083250fce02741cf80d884c7169421a8747262a288c17c8a350eba1d8c89c839b11fa21a4433883f10aa0c8449b83230412283c06295570ad20ff46e7876906e60a1c15a8263165a574453b48fd873641fc305955713f123c618a8db691bf11242268a9884b30bec46c88e3155220b44228d0504b2047c19248c98be22772442ca670bde294224cc499009d214e9278ceb2bfd210e372875e905345740758769229e10e42b7481baade1332405ca5320221552325c7430e8a109a322c6450016192a3c5c7a10f16154a3d0c5210a3e29523c5c5ef14cd1dce18089b08de70824b3786610d0d1b863cc875c81db03b41ad85a9259a050a354c22f15f11a8e52f8f1915951a362908a688c8f29142888a530ee217b40ab8ed70c8e283c2c389f903ae3f445c6865e8c8f17b412583590c7615642a880c50a420d14534821b157918ee4538b6f18fe233424492110cbd161e52981570b0e18ec5344587809e283c5298ed702ae2914288835b015a3b4428c86470b0e17b428a843f2989161e46888a714a615642a8865f018a40440e485868c8f3b443368e2118fe3f548dc8705088a557c37e86fb0d6e372ca9784c9288a278231dca0f1dae291429085ef0a22154470a8fa1114e2dbc53d8a5f1c4231fc4668fd523723f446b98705088a27e430885a3155e163c3778741266a1bf40fe86b68c6f08444728f411289187e086931f268e1ada30dc6011b8a028a300c60106b20d742ee460186b20d745348a530b9f14842e745dd844623ca2e7ca2305f627e452989ab12de075c2f79147288222ac5b78619108a1eec4668d310ac743d4b3244918d8a173a220ca35144615c41cd83bf07f9108e4fc81d713be26ac4b78441084628d468088b11ca2212c30d861f10d243d41fd8a9703021dca220d13908470ea46288222882b08e440d882119b601cc294861b08a215da1fecaf313f2212c43488a4876f080c61f437f801628aa1bbc7850f0e071a01cc58f0b2618fc32080bb0072443438f89a086e317ec30b8a2a833f002c0cf4361834242120cfc63508d251920abd4a914a5040e2fd939e80bb2b741a0403b90f231ac1a640198e461e32005c01902ae00ec051805d0e2e1e34336936d0016110c0819173243e067c29d85e50b220d843aa86b0833f00ec00c84430206055c051805d26da1c5c00583e31c7219b40cf86e30d620d8418b95ec86c3110467086fc833f00ec00c81570146017438b844326da38e43368103033e11cc79f86af23c20c5e0fe86fc836f20fc6d0419f8076110ca5080a282cb1b94691413194660efc9e44129a87253da057c41d08e5017653a800b8076006405181570f2e357c3c8871700ba059402e800b0076006405181570f2e303c05787450a82150c03d8b010ed617b42ff8131283a145c95c812882632af41d79198825300ec00c80a302ae357c38b87970f22017405785430a8201ec0058b01149a110c517804f03be1d040db81c1077a49343b5860101e659041af813b0eb6)) (q (ReplayFast.packedGroup 6 0x18446c791a503ae196446b87bb25f610041de951f07322efc801876e9b6f00340078011007a44342ca8ef90a7619226dac5ef1b69015e02b873922a536d63098d549ac714846b190949b57166c2998ef89b27212c43483fe987f189c3838e24978f333c87a8fee96771b8c6c046e1a06643d4288865d1ea6197a077c0ef091e028c111947723e203bc24780a313ee29445b98a7d141a1e648028a43156233a2247c885167503be5b980ef187e1a24506857113ee29f41e589a712d61e6497d8fc3200a21a435c8a4324f214443108b5a81df03bc1ac93b481df03bc53786e50dc103be07781fb8f323692077c663144229f44fb8b7303ae14cc0778bc7044a08d424781fb14e9123e17d8a7d0796276c4d3896b14ce425480b8879160e3f341d087ca83f714cc3d2868914420bec1e58d9303f60e6430792cb07f621a441f884b0646334406280f70ad64dfc2c989b1054e123c03382b104fd364e1f386391d9907ee2998d9303f61e94814829d1c8e4d347388113136107ee281846503f52f1e53e8bc7109a2b9460c4d938b1e164c31c8635191244346519078987f29f41e5942916e629bc2cd853314ea364c18687a51dbe30fc48480e51b2f15ac26e8b4a9b272834360822f21323aac308884d260a2b94add4c3f8b3614cc90287a5187e2422077ca2105f603ba6c2c70524ed2dce5b98a5c90b7041457486990d2e1c2c42d44fb9ad213ec2574d83956242d45334d4da3920c0c5194d3d99fe1e5c521458d8b1a070cad84d19976e56c40e1859299df151c677894f137e262c5098a4519fe168c3ae86e513fe20d451282231476148430b8d0985da08441e58c6105f635bc4959307044e20fc40883a1064a199479e4cff948a284c2a389e92ac6088c51d85210bde185c8b04cefa85628fa676c1650bde14846c78cef086233b42a889f916de185c7e74cefa00a17bc6c789e9148a185c6a88617131626fc2f78521119e23344658abb16ba15442a9842f034f069c3bc4ced8bde148436884310a2215444538b6f18fe23347e88903141d33ae2cd835b01da03ac7eb4ce98a221b4c8298fd1112622343dd88f925f61ddc7ea4ce18f2e299a1ecc3c517ae0f641eb8ab699a74a743594ccb89ba0d0ca1c85650c1132fe52f8cb993f2394451a4cab918615a264fca6914be3c64a0189609923066433984dd083236ac0334c8b9396002c4ef4c7b9f3e24ba131c2631dd51a4617686c50a2201040eb865f119e2344613888d1c423564243869112c931d639c8dfe98d713743064c3f861a004c0728539187e15ac2b48ebd09ba31a6030860c98a719b470c4c3fa70e366a61ec39d156930a653e8be58c2e299a5f1d2810df526d64da88ae96e72dcc4fb4bb18ce2462c4bb807f25a52b863a085410a862b8411e8c6696e729f49d58b72971b28a45c5c61d16e52e1e6328d6b1a012dee400812496e70f2c3be892b1096316c5ab4b5b8082075c3fd884b111a049490d84871fa2419407c84051e992d5e74b8cc0959b42542908acc96ab232c5a7cb5d21292d262858d82967727dc53e8a671653075c58ec617162b376484a4acd959a24aa582c5ef1aa92bee30e8c15165e425a57cd01100161e82546c395071e06f490047a1951a1e845234af7879644e2579cf17286e0d4a56ec555156310c45214a8d8f42397a4eecd5113d927667f18f1693132764093425985f60962483ca7d2bbe1de21ddd13507760e42469d20508724d6a088cc6107964fe2077ca7d13ee2884519825f2101024e2cd853313ba1e5c469876325ea2dac0888907012617b430185fb0ed226243a1866f0ce248942b5940129162c2423886110c923afc92680ef04be318449787bd151a35cc58a49898b3614cc3a38989176e19240e1859308de10f42b580b5269926262cd8533260a2c2423780bb087a4d32481c6171ae5097e4328b5d10d2212c6308fb9258503be52289f9144628d40eb851128763322049c8d325ea27743cb859b0ec60444483804d16d614cc8f48b4b21962a0c12f88f1082e11c421e806300ca03bc04980b50c920204179827f0d561d1a47ed24d1add23c629985930b1e070c4c4425f84be23c421e92251d9523c6031806501de004c1104677931a4a9a1b8ccc917ca4bfa088c59b11a62dac97a89dd0f2e14cc08891e90ad63e149a686031b9e03148358013002a02c405a948b16121d1c22292810c2219dc7e2924d156227e45118a3503ae09661cd8ff51991044646992f50b362dac48189dd0f2e10d421c811116462c2422284650c220dc432483e7037e09643da8ab114ed09664818b2308ca1e5c584844506e219240df83e7087210d412c87b59caa23c41c84259961218444818b23088a2ac49268b09037e14cc5118a35227209641cd88fd26c61ed443443718c22240c21c87970b3614cc8548a830c7203148358f2906e249345588a23146a44e41cd8ff511f92ac6630892b1262359c3dd8aa51fc6365c24d4aa5921e28b21b8d46d1caa55dc83c83ea8223166c4698b6b25ea044485485fb211a070c953411191a64bd42cd8b6b1206277455281110c0a2d2c04991810c0a1dc2088c90308722a9498292812276322421a879700ce0dc404981110176003456e876920f20f921b8cc8901ee240c3cb859b0a663be407785690ed24dc414789a121ba2ac4425892b06e2) (q (ReplayFast.packedGroup 6 0x40a40ec87710022003c006855b05f603cc81c831918ae1d2c48e87bb122230ac554891317f6063401b89e107324b2c849832307f20fec190827f018a0bac107815f114a46920afc1c90022003c00682fb01e6057c485818d0496227c01b8863005a443409b813b0dd616748c78cd106c21a2499681050829156e0799039001e00340088c570e9624743dd815f12161dfc01b910d2096156c1cc866b234a0d5c07585d9027119ae0c688a48ab71dc40ecc0f32072003c00680111a964cec62b874b122230ac0af890b0efe002c4e68dcf03b2412c10d83af012e0d0c8d285610aba379477c932c83b3003c008800d02be242c6e780f32072315c3a5891d0f76244c42a8bfb031a07642ad926b1175156e6a5933b0022003c006800b02be242c30184cb0c0a05b46e78fc503fd07666a5933b0022003c00682fb01e640e40af890b0c0a07646e78c570e9624743dd891317f6063401b910d07321da41d58323114a03148d2813b07c61674322879082bf352c99d800b139a17bc008800d001e156c45d83031a964cec00589cd01e640e40af8521031a227c431802d0e9e244c4888b6f10ee21e455485510b8e102c78b81ed1eb5156e079903902be352c99d800b139a14841258011001e0034431802d06ce156c17d8307060a353c3a7891312362dbc43b8bf30aa2171c2e18177080e10c47b487ab0f3e201c3f587bf02a6035c02381cb034a04922adc0f32072352c99d800b139a07c63a789130a42467a0d1c37d0dfd057e0078011001a352c99d800b139a14840799039031a227c4318d4f0e9e244c4888b6f155215440d188bb247e0c0c78b81ad013a21e40af840b180e185454d41a381e640e43a7891d0f76244455489131a964cec00589cd0a42353c0c6836703e20fec1fc817b0346352c99d800b139a14845b7855110ee0044007800d113e218c016855b15b61f2c40187d323be3a7c2038f688ab7352c99d800b0c2a27320f8c3671a964cec00589cd0a4203cc81c818d0022003c0068d4f03021d3c4898b6f0aa22444554889f10c600b40448adb05f6463c7f6887903da102c3cf418da052156c99680f32072003c008800d007a44343a7891b0f7a063448588c317422c8c0f891a51c96564a0c6c0f32072352c99d951f077a002c0c6874f123a1eec48d87bd12262fec008800f001a0bec4e68863005a34c42f7866b07e20fbc5e3865e8cd7352c99d800b139a148407990392a3e0ef40c6874f12262dbc2f785530022003c00682fb113e00b425b455b877a352c99d800b0022003c00689090ab6547c0c6d04b001a2efc0b6818d1859156e1e383c91a964cec2ad8d4b26760044007800d05f603cc81c800b139a149c44f8863005a1d3c489891110f22aa461586690cd6189454b8cdb020a53fa6a5c3cb001e00440068ec101e62d1c81c4c9b8a3255c2643c5ef0a422dda62bc0f30d9e40e245cc22f0ef635b4495873b245921be49d86271f2503ce45c80f30ab7057c60340f390de564c0078011001a00f401b855b01e635a22adc55b01e722e400589cd001e0044006886f2b26169448585ef0b564694079932d157f184c45fc5271aa9156e008800f001a21bcac986630dd240ec35c86891172002c079864512121e5c6af8c9b0f221ca41de88bf0ed632642ad92db1b9e1db47e28c5907320bb41fc88bb2096219c17e8fbe917f00f401b92e5157e12a245cc86f2b26003c00680112676321c603870701e64cec006800f002221bcac98c87180e4cb430e803d006e315c3bc86b9125635a462d85ab117222fa643c6e31c45315e079932d2676187443795930d121de449588b91ace315a45cc0f3265a003c008800d007a00dc28f8527121622e42d28d6928a640a263ac5350bf62a9c9874c5781e64cb482a861d001e0034008889f10c61de41b7892b18b615ec3318ae90d2922fe69491a490df03cc996886f180e1b1445f933b0c3a1c1c6bf8c7518ad22fe007800d002221bc603851101e64cb400589cd0c26258462d88cf0caa17b4672890890df003c006801108fa03cc43788bf189e5662437c15f267603cc996861d10dd057e008815e91ab278479f81fe90df003c008800d1d821de43688e2681e7003c0068011007a27846d5890b01e6167c2d19593234a14446e18da50d7221bc37288d5207610c46a58fd103fe1d144448f3f03e22d74643933a90df03cc6d286b9001e0034008859f2b2614446d5890b0146273429085ef10de10c431d85509b4b03cc2d191a50b3e564c0078011001a36ac4858da5180e028c4e685ef1b961a4481d4dcb801e00440068dc3006e54b26e1c0f3001e0034008859f2b2614442d191a51b56242c3ad875903ae3694051886f139a22fc2f78d230cbe412c6dbc8cf1576451a6d2c00d001e3842437c0f30b4646942cf9593001e00440068dab1216301c051922b0d2106464558845030f2f3c6bd40f381e636dc0c3876081e736dc07981878f2e40a2079c00f0022003401e910d0b2a3be429d89cd1b56242c2f786110a3a03cc6d28359234a458482540f3801e0044006803d221a165477c853b139a36ac48585ef0c221d1401b903b05da24246e1904b06be03cc09d81c910de061a079c0f3032e4d020c3c1c903b2061c66483ff0322452445d4dc3801e003400882ed007a44342ca8ef90a7627346d5890b0bde) (ReplayFast.packedGroup 6 0x28d26d7c29f2b6d19a63348fb09b574c8c0408c3a9b4b118c253c435094d16362c9858d0b1d366e0068243291d36365db95b09aff185c5224d4b8d5e098435b4d4389261d2a689c5430a8201ea2dac5970b2211a42da48eb838a23aa485c66d001a4a1c8ba407f8e860c3c188949e80fb149c485407b80f601fc03e800c999715bc2b685330b65056e0ad85e8994b061486d4c5d8c4e299a62bc9fb045e35e261bca2d1a0227c2610c6d313c5301e3698a0497831b4c5064bbf8c7e1904234832b00192cbea42938b0bd12c161818a2895e31c143598ad7844a35b24f0c705194927060fa824292a31f14597893a9217189c62e87c492134b44ade4905841e000c625832103023d2245fcdcf185900b6320863f005920d601880331a091dfe37288348edf20c466d8151058515762938d4288bf1b7c5da8c7f1ab23b0c24242a5935e26cc4eb8765137d0a4e3988400816f10ac05b4251a78e1e3c2838790816f02dc29b85390efe1dc4070cdcf0aba4be205bc2510d1202dc4ba806501ca457428b82930efe0384a49804b15e23902070c689016e03944ba80650a2e0a4c3bf8af101c10a4e8ae801724f6086423d804b067a12a425785650eae1dba128c689016e25d4072808504a21dfc93d821905ea378c15a4251a2ba10d422f8f850ace3c642f68dcf01c2524c0258e410a163b7c95d8a770fae302a070c43500aa12b43ab876c816f4574058833f068642a42b4856b00aa373c302843518b208643ab877f2282020c0b794fc81630ea41868b930f2e0a4c009801501c21a2445f80b10a720394484833f1d7a01543ab875900ca15ac4e0843d02c64bc48a040b1917e0ef45c980e10d121c44149879704a20c341d4890b27ba02dc05890790e8e0a941f580831d7e4da444fc5910b3e4062389c43113d10a9634487131209038644f830d052614fc3a3871100262e4c3cb82510752242448580c527ba03844a882a50cda30b44f88a71149629842f681d70a42185c99f495180ca1824616490b8e220a4c009830d07523af403280610c1255f2484c8bf052614fc3888b930f2e0c341d48d9b0b36024c1f3807507d60e5404280b9246d227e388829317261e5c128889f14ae22fc1de8905133219b452c490594be295478c8a470bde277446acbc11195227e5c987970e223c641498251061a0ea445f83bd113e29a44fc852711aa2c1452948d58a72039419f87590ad217b46aa4711852600540098b930f2e088c3888ad7246255946d78f28917f0a4c009830d07522efc0598a851d79227e78c809b06ce22fc3d0889f13de274452448bf802a004c186853901ca366c19f8ebd0eb2019415595490ad22a340b185ed07d6021426586ff117727cc45f8a62913f1f144958929125e316c43b87bd0aee15ec6fc8863a30617bc69988950b8e170c2728153081a201c5958d3508b50a4e1498c2c8e27108478c87a10e26294c5348b0513f11c4e3898a491bf21c1c437471393a227bc90e86631ec21c1c1a4886e884327c45388a5713a2292a151c9f11a3e28f2149cb930f2e094418683a90e224b741518dcf0c0a4e04301829705560a4c025833d0686332c3bf87590aba218c3a380831d7e108428b930509523c6413b42a3825207dc15582a301e23af2388c5fb04450a8e03081971d7909461d4876d061a0ea41ad833f01ba0cf48ed844301ce0fbc0fb877f0556019c3cb87110e263c644318081054612fc33986fb0e0a36344958abb061a0ea41ad833f01ce476c22180dd07de0cf40fb82ab0f2e30b42f687130f423c64062825090c70c340b6907907d62f4a3bfc07f00fa01ec0794713861a0d6c19f80dd01ce476c22185a30e2601fc03d86492a791c4e186853d0e8e371c339810f02da0a92388c797061a0ea41ad833d23b6110c19f80e701ba0fbc388871300e90fbe18683a907dd1c4e93d8905266a3b6c53b47118f2e0d6c1d491db088629a45298a5f0e220c341d4835b067e03748ed8443067a30b403a92dc8e23555c522866b8a223e82128c2510ab729246908a5484a324bc3de892910ee24ac55d830d07520d6c19f80e7018a0cf42e38145072a01d4155877100ce137426d86550ab616ac128455b8aa6551a128c04904a113be2f68c2c87df4bcc73741ff8b3611a43718dd303b33c446b4415f8bde00f66b9803797ba2fc2008cc67083e1aca007ca25147239444f4400d9a964cec007800d002200f401688d5180d00b6079903902be40ec365803726761d4c4888aa916ba2464572891316de003c008800d007a227c431802d221a08bc1e5921b06a6469c39d873d060e31840ec877b0d2e18442ba81ad0e264cb454b859519b6112420295930b32344c48541d9986e1c442778698831b1cf439c86cb1aea1ddc5554037a21a002c4e680f32072057c81d86cb0022003c0068751122600dc293932d0a42242c01e8b230d1214744a88611174246948299592806f40a45fd80f32072057c81d86cb006e412c17d875104220c8448c8911176a2aa4117918f07de095a01bcbf702be40ec07990391a1a2444554803701e640e40af903b001a004400794f511760ea4186824f185a4b9c06285ed1a9e242a01bc011001e00340af903b01e640e468689191c42002c3658689007a00dc1048075043a40fc032842909961bb428b81ff09561bfc610959282bf))))) (q (q (q (ReplayFast.packedGroup 6 0x299c7cd8ad484d3110c2f68607016200b43cb82691432288c30b85639b0e35cc5099557200d11fe2248c8e84d311fc13484430c0e00b43cb80b10bda1c842e785630fea355c4f747f5888617b430380b1005a09a423f87210f2e173c2b18ac30a4232ec4bd893f0ae2318417d8111125624a46b7881110ee07b42e185c70826069405287f50211173e2e78a688ac7184430b89ef01a6158c5308b49197614745508da91a792d260eb88ab16de200446681271bd6197c01f8b491475158e069861703ae265c4e5895b0c46188438383cb05f63fdc1d08c0b0aa622ac5b787bb119a158a605d2d71ad91c8623f82690886181c01687970bda092c1ae840f0b4642746e286b90e4233bc30b895b1396265c51d8a610e0e1444218866318e218ec4288c0a99df29a464cca4502ae32165f885110c751c862218721148a22a46ee47218d721c844ad89cb132e28ec53087070a2210c43318b7910a22aec605cd672b362c3c0f08c188e4315c43908c6095ab00f451e47218a4224a443b85c3125e1ef44958d671ae6262c4a78a3d0cc6243c893881109d6103418095e288ff09a42218607005a1e5c2f6898f1386254c5248a530c2e11fc1ae840f0b46427451b95471b8a1ae452586630e0e2e946058779039e07544968e21218111fe2218a490c0e00b43cb8a530bda2d544f581d70c2e254c4e1898f1de6143c1e59095022224c407d87bb114a2b541ff42698886181c0168797016217b478c87a10e4251046428269148e35544f542699e3237fc134836722be24ac494892f1576316c43b87bd177651ec69b85772206170c850847f1ee9321650a89e513a2285a390c4430f42181c01687971e3202c42f687211432285c5119095125624bc62d87bd0af635cc32c80f722e2284a431ca5510c6458c51c489b872a0e3c0de83ea912b1c1c81047218886181c01687971e3217b43908a4914a6425449787bd1ae6555c51b47c989ae4a02271d10309c6170a390c4430bda00b430387970f423c64390895b1396295453491af079622545b78d3718ca24ac497884b18b61ef42bb90a11ae6195427296070f92116a44ac9290ef91c8622185ed005a181c3cb87a102363c6439088af119a24a4431857b0cb203dc0e48e89212a4122431d09514bd1c8617d84430c0e00b43cb87a11e3217b443b872112ae264c52f811110f2440c2e18d6f014a0694084841303da1fd2390c367088617b401686070f2e1e8478c8720903b277c4d58b6f0aa60bec25b472196de51ec5628d37177621dc17d88792206170c20584e3119e212c8fd88351c21138e44a865502a6138c44d4269a2c227b20c8c92b2129061e91a9094824333fc090815f143104862188121007a27ba090c0d303ae32142ac402d805a04842218607016217b413481870eca46443d081911436284c5658a1683231d948c8835d05f606444df898b129e28f451d8a39235e1d7c35c881d109223348fd87211a6520765b78c991a411c8647385df1fdd06462188bf926e5061e01681210886181c05885ed0e4256e440e81871432057c50941878322148451d8deb119e20fc0c34191832232ea40ec9ef007a27a2390c269005a04842218607016217b43d0872110c627944f6893f135e25ec40e4c99979e12da4bec849115e25f49c448639aaa458450b4721943627c46a08a5684d300b409084430c0e02c42f686890dca210c3ae835d19de16bc4318e1504d21e3c3c892f70e4219140df8c991c2f0c4c2a293a29933181c6e48ec70cde118c3a28f5f2bb109a61f083df001a4d2c607850309f209a41328c9909553856372871711b6195c336918d038a2f0a708c87710f2440c2058153100e449c3d3486388861e841b394411bfe31844958929125e316c43b87bd2206277480f88630aed33be221860710860d740168121016217b4adc8dd91bd20f2c3be892f0f7a35cc6774dff943245844f74de994d21484a204dd998222bfc6ebc3e107be003257fcc111bad00b609084430bda292457f802d0dca210c3ae835d0b5e510c4658b5d212a294c608947f1baf1e4497b8dc78c820032016c44302422bfc2f68a4b149a00b4661ca371492291c3d08d3515c632d2016c44302422bfc52485ed2886232c5ae909514a64474a3f87910f1e1c7c0164aff8bda1d94adc89eb148e1e846aa4ad5874247da090c4430c22048452486170c26294c523879128fe447452641218c22110c30380b10bda330c3c6879105c20ef41f0800d15fe1384390871d1b8e1e84798812115aa375c4f7861313d9375e3d087650aa210c451d861314712b5645088a711562c4c5548c2b15aa31fc42289f306ba1d943af86b9066e568453582fb19a2308c2ef8d31236d048608d80d3197622844558b6f03ae2aa440087bb119a048441a87dd1bad371e30895b92322371c28e873d0a42165c51d89ef01ee37ac8f2834e9b8f371c4558b6f10021eec4668dcb13e645440eb87dd0062375e0d688a50cbe43d49254dcb93ca37ac5094dc7943a32ec4f94cc38886181c0588f19198629a4511919113f2451c4558845030e27e2661c4430c0e02c42f686171e322864311862105f60f2cadc8a3b132e272c4ad85111b8e0d744f781d71fee37a41d08cc311ad371e51d87610b4627bc21895aa81c7038c03d476f8ede2a5a483c90714dd370e5388a0f29ea) (ReplayFast.packedGroup 6 0x14f44a4874108ea09bc3c887950f2e0bcc2ca8113191258f473f82f7acaa27da179c797009a1d643aa82f70e5239e46d5930d03fa0a14179870100ca132a17bc7970e3e29d2137c9490e8a1d042c08641001a0bdc3c7875d0ec23c0c137835e85ef14cc29d86110a3a1e5c44289f71442458452842e385c6081c15782f6918f1c7438f800c8b13376457f9121118e14fc29e87410b1219043c2941a9bb325243a08dd90f0e3c4478ac23d02913c466ec85330f2e39e26ecd42b1bb214ec2998ed914e93c2617d8c869de73bcc52647b58f6a294a67fccff146d39c629e8017002a167c230858f0b26070c7384f0793e229845258ed5147a3bc42f78bdd97ba37aa77cd5b90f2e02b2779c9f314c6451c50e4ef193e229847c88a1a9dd71e5c6ec4ee9a1da28d2772c311268e334a46dc66d231a236c0e28dcd0c8938ee2278e3b19693b6e416873e992b031464a4ed98eda368c7114d3d877e26823e3c04108622dfc5f98b330aaa40bc3e393368323064469e4ed78c2e292276aca610a42292a769ca3b0a4228da767ca050a422802766c9eb0a4227ba478c58f0b2623c40e192a70ad53b2e52f852714d13b0e4ff8a03196a281a760c4311ac717bc6b14ebd9476281450c89ef1e762922755ca190a422852749ce9314393a9e30b8f589d274934517839b1d2620ec5ae8e5e8f8b28643e28a168187030c03d4e97a0e6462a749ca1d13e632bc5264e898f1e07143c64e67946a0bf4511468d8d1a294a72fd09514c5396e1ac833e840308042d7462794ae189c530458d8b3e1b8c2348aa10a0e16321f7c59f200a1b8c23487990f0a1d8c2ca931b021e0d7a0c4c30d0752093c1ca80b303120fba389c71313d50f0e1e083c32651334e66986ae9cb30f1484a8f8d21a1312e0eb8c4a99df0c3c6774e4b8016572247dcd3511f637fa723c59f08d22f6402581d898f731ec6304e45942e3cc430e800b144538e607f886e9c6b561c4a440e781ce41120ecc1d91ad2163c2ca8083258138c643a85c69c4f1b7c64f4e25959e2812711c76b1f2a1db270dc30f062201ea0c8c84b032138561de8bec9c2316ec6f54dff8dbe3f526f4c7970f221e3cb1e8ddd8a0e191269ed249234d00b6016876a9a2f35846f24cef861a0c4494a841900f532965298a27078a46244f592fb14020d647329630993f3f546d88aa2991f1b9497a4c4ba2d237aa18ac31500f50ff62b883fc9877140c0e1800c9817005c3388c668ee71d3c4898bfb16de034c3678773172e345c39e8ca48ee7034c62586850ee60ca40c2917e977b198c33382389693167c4a4859095870c341ca49a1860644f478b489f8e821bf4280870087d70c3444f83eb0cda1d1c29989491b5e0a7c9ee8ac3067d227e1868085053a41e41c782e11912227c1a1833f25d61e943a389a1043a19cc2cd80651e2a110c26549a1810a0c343d287470b260874339907b00ca132c78a489f861a41e414e838f19120f7c05993dd0a66166c76f8b090f4a548a1f5c30d07d60cf419f8075071e0e540de89a100190fae1868ac300ea0a7c1a189490e8e19cc03d940101660e441f5800d038a227c47543eb81060fac31f911d0eb21642561c38f072a226c0de8c89001a18fc38e911d0eb216442ca874109fa1c0a4d0c0b303124f740b6859b0c6a4aa24a6ce1b18c1252629f853d00f523ce07481990ad1214e17686d304ad20762f78a690a8e288c2f685870a761b941ac8b6b015a2914026851124ba1fd42f2941327ba11142379347262a383c1a08661041229142a381571dae252424047f58c6a18e42c28c3b129a0032351c0ad0b5d191e511854709f6161e57c8a5f01621a8a27dca230a8e161c52280ad0dc646242cf8469009604bc27d86ae8b0f288c2a3847d0c8e2abc372858714ed191e288847d1446151c02689f91bd6233c4288abb111a055c76b8da91fa2154453b854d141e195c32382090dca0d6496346a3997e108c78c42a7815a291453882a714a6028c35187b58bde29a2153ca5f015a2914538844f0d8a14441ae89df135625bc2d487630cc60a9c7c287b51e32327c28e81cf03aa38fc3858709156d0a9e538844f085212044448c2b054e256453447b594be3e142b38a691e3217b42eecbbd12c102b637485dd14a616943b180ad1446177452985a50126297c1ae89f901fe26843fa8f85215210e421a80c520d6214c1de87b48feb075c52f80ff05f626ac4b78a691e32149c6f28d55116e316c2f88e53119e44548fd95128bbb151c3008547015a1774051822312ba23ca2eec5471cca2be40568f190bb902b605690e314a502b61ac8e6514be151c28f87f51e3202b44ae84228feb0d647328a5f0a3e151c0588a350fea028c53485ef197e151c1ac8e6514e2297c28f86e9009216ac1818663281a1f5421491368bbb151c2ee80a314d2399452f8a230bde2b0c17d81db01ee15ec45788b718b6394c467834f0cb20fc440e41db8b56012437493c31d1200540ed808308f635a2561ca690bde151c6f445dd8a8e25743fa94410bde177453447f592ba39940588cbe8e43198c21780231ace148460c8707121e2044aba877903d624a443b91030b8602ac79c460783d61aec33185f322fe1a1c0f582fb2661173e55d8ad08ac7110c2b18617143202c453345638eea110c2b180b106b21e6473288431486)) (q (ReplayFast.packedGroup 6 0xebc05f821b06b24ebc1a28311264902fe05c833b014603c400585ed017e01fc18c8a4d0482191a0a3c74302870c3c77240bf867602fc005807f03e903c603f80b90bda0cec07881430016294c4fc80ad148a288c0ab95b48287002c19d8223145e01fc19d83c5025327cc5269013143903c6005833b04464fea03fc14301722af419d80a3033e0ebc03f87432ce2313a03fc0b9157a067c1d7833b0146050c09489a901e2002c3a38e0f00fe54ec0a385a3268e163c2e8864a828f0cec00580f10446051a094c7450a82150c094821900f5067e078833b0146002c11193fb191e051e53b8a4d14b2147c0cf414380160cec1118e80817302e4078833b014612e46478c97009e002c1118af70b4614ec53b8a2f1412293451f8c83193e10c480b93fb0e1a1c3c5fb8b6f10aa0d6cae5814710f2155433080c51bce45e40a14147945e258c4e9899f0e72148c2928687041a1dc43d38399028e3c2a25cc33b1322002c19d8223017203c453b819f933e274c4b18a2f149a28fc7d2947d14b21874218892b1eb231ec55d8c5b0bea155481a905c81e30cec051800b04464624aab93fa817f0cec05186e30a762a84097819e8173002c19d8223014602fc25c80b9015a0d64732947d12621eec495884b01e1137e51384cd93ce274451440f18482329205cc33b014602fc25c91f106b21b9405c800b044603c400a807f0a86383c02685af0fea17942cb80b3088a1aac72d828307320b9457b8a4d099a21a41fc44cd911a581225cc0f1017e150c707800b0676028c0fa86e3025e29341208a5f07fb2be421141f594ee28fc0fa8a4c87cb184482941f593e628240a4c43119d102e619d80f10016150c11180f7017217943088a2f1baa29da05fc0f10a8607d42f485e3017e02e43a386610c220cec051800b04462bdc0a4863507ca2ae43718b3b08d204bc58d859f04ca35a21f2cee914a5052657b924d02922f6c630892b1262316c40887bb27c6147c31e41f580160cec11180f10a8600547c18d1d099a13fc27e85e50172165c692833b0146002c1118af717b64fec1fe86e50d6a089430e88fc82932be465f40f18676028c62781f50016088c07881490ee2062c2f385e90a7615045b3807b2a4a3c549fd414980160cec11180f10146313c0fa93fb0676028c372800b044632cc6f3874707ca43c416a823d0e560522078d5cb03ea0cec051800b044632cc078807b0a824f12078c33b01e207d419d80a3002e002c1118cb327464be403384b91bb61b8c26f84bd8a323bd40418d2c89730cec051800b044632cc3388de715ee29342c384b901062edc69644b9a8ca111457d8a5887cb002c0408b671a59090652c89d113e507d619d80a30016088c3b881f50e22018c25e8da301e201ec03f824105c70d64545424180160cec05181f50e2212e425e807b0ce21dc41118da300fe379c9d185e10bb6018c1cc83e51d1a00346e8824110360b8a0fac00b0676028c11186e527f61dac3ab833b01461b9437187710732002cabe83b1097a12e4078807b00fe16b41a08de703ea11cc35b881b8e0a161c63689310f7629fa388c7112a622ec440d497788de26b2388c5010e5634740408977250d0cee2fd877117023e142d485a50bf614d438891d9290a47a4005833b2aca55f419984bd00f64e8c53b8a6b147e4b8c52c433b8bf614d4a42906b175e368c72e960c85670654159833b07652e062fd8711274242a45a5800b0b5229dc5178a59170e27ca388c7110a6a002c50e8a771a2e16a485480c51b56024c504821107960bec5c090169b571c442fd8d170b5242a406f800b14ee29646d58a6b25c637d451f4dab8bf614d468b85a90ace4de40b390a901be002c9dc8c4f00f6505c20b8b671b1a54948f04d17801629dc3888d170fae166c2d28a591f4a18749db4d178bf614d4af04c0f86ba210a58cca5913e6345c58c40198f22303c00c83e1001933fe6ef865c97ab1e5c5ea4cbb8f2e2b36974876a91cb0e6449041918a6614ec4a487450a3a1e5c56688e514a6292450a8a4b05f60642472c53b0f2e147429988e4959b1e6465d88e5142a280417d821105da0f2c983928d149a0e6414f8a8d20ad239665d88e50bda17bc4a2ca19140a0f2c17d821105da349498348e5992e25144728a19159a284a4a2c9ff1d822812472c8e51316253c4df8a3b1afe3422472c21105da16041d08431128a358c472801f019a265c4e5905c9977325c51187b5141e294c522896f1356277c0ab863696ab0a7c44f48b98d1227ec5118ff3079622e2394c22513b11b861de87908b071e5ca15458185f60f2c983453f90ee38a2090c9491602160c6e24113822614cc29d853f143228540908a228a7f044c299853b0a3a33fc29f858113d6551c5248ed703ae16265aa865c8b030484218895b132e272c4f781d701a615544558b6f0f762334370453f94a629a44fc87b51b6e37aa090c5ef0c2e0482137ca5314d23c244fc41138a66162429d851d1292044c2c0826f15ea447446e85330a7614744a481130b0209bc57a911d143a0bec40788a11de509be299853b04de14742c08ed884df14cc29d851d04de14fa2c0c7970a7e1e5c137ca21157622144fb8cbb14a1044e299853b022618fc3c893210f2e09bc29fc885119e0bce4fb8deb148509be55d8ef282271624299853b0a7e) (q (ReplayFast.packedGroup 6 0x8b442f845f0b4a1d8408d835f260628ca116ca35145a1c1c519822d1456117c5168d530562024c25ecb8d13cd08b651a8617145a1c1c3bc892b18b6212c519845f097a279c116809316ae28a22a5c6170bde148435d889512562aec390855088bf028c515845f146a152c51389e70bde2ca22a5c45f097b28d451682b32799117e519845f01460dfa22fca27014628ac516852108be17bc35d8797129626ec4c38e95261227f44f381d705da12f455d8c270aa6154406880c9085e31548c3822922fd12f643488cf07fe57ac32c445f814628ac5128a330f2e117c7ae89e7144e12b6218852117ba154222fca25014628ac5138a2d08fe117c514447f8bde594222fca27144a10c415986ef155e3bbc50843b38b521d8a159c2b114560d7451982b30f2e555c8c885db144a28a43358a26856728b451a82b1145642544958d670e0e2a9460c8445044a0acc2078093144a173c51342b386ba28b426180490b561ba42569141010a4c8a158c35d0016028c22e85a9276a0a162d485fd06ba31442fd8f852152546c15983b3000e0ac414280492195117654480a287db1cec347835086ff1e5c76c4327841e345c89342bf86fe28d2109c4f3057e1f4a0f2ca2b14660fb40f28a310bda252c4dd85f51fba2b6c3e0832683cb0fb45088a250da2252c4dd898703ca084c39e8fd30a962b6c0c28aea842728943688431292e084a1f6c5ed145628bc51985470a2a10fc19843279422289451786d10862252c4c3877107320fb434387390e76441c06690e1064d0fb61cc8a110a8e028c3368a250a22002c51a86d10862252c4dd898724420844372865715c21d1c17c8cd715ee1bf47fb870500862dd46384213944a26ec4a585111456002c51a8ab50f822b6c2f68a2f14661b442188547130e07943a58fd3123224445cb8c7f16ba30ac1098489161e145421f8331142208441f64331aafa531403184c10979084e331866515b6220488391b910320274685845c83cb28943688667161e08344fe820f1422151c2188a33182e246457281e103ca117c51a8c19145a0cc41098db688bf002c8e98a2a8427151c5128c1712222d7448c8ae5145e1b444a589bb130e084c39c85210a4a36ac5878a2b145a002c51a8aa516be1c1c60c877b03c20b1c23f4213944a279c60b891d0f762444554891915ca246c3a48a2f0da210c418c894b1376261c6379497172e17b46a18b0f2afa02243e7881708be28b43e3821303c2079455c8351023a0a4a22fc065063219b422f821303be252494a8747097e386a22fc24b00821bc422f4d4393ce28943688431172e0324a4b8d429b6f279c3688547277a2e5c06494970632092c4a589bb1a862c3ca4c81e51529350e4a589bb130e4172198ca27144a36b44898bf7145e1b6c2188a330cda252c4dd8987066228a49de9247292e2e5c2f680c51a86082410b8b5315b61bccabe9107097e026a198c66d144e289421883311b5719b4513851d0a421d1c5158e1b099211bc28a953b0c950cc66378b970bda03146a1821712921d1c19887709a870d5c04a8345061e386c8a783af097e4a52696c59f17b2012c371846903b108b638389fd0da60bb44a589870ef224ac496892f1262359c71087bd0f7608b439b88c92baa4bea014c6230052196268ec6232479345e39c873d1fb5340e4108238999b1cc46664ce985da33366678f0c997f070c9994cb38f2e1e3a652c0e50e8d327e3318e3a931326242a94c978d7a3932641c03120b92b26aba8ac88c8f007c323485b820e216a01cc00b0071126e24d8a2c989f2eec7a74baf97de2eba448c5711121223e30e888e982f1d246a14ab98cc6305a29ec53d15712cbe3a28b2e8c37002c30d4a838a6a2a0a570c53b15c1265629e8994979b058c6e44bc39292522a5d8cd13282d17f629a85fc903714e440d42e3861e0b8a484c5351211177e35d85de8bab1c5c68145398baa344a0b8c00b1ed5039629b817080f7039403d415d82ba01ea0b1c16300f5037e06f807a81bb037403d416982d201ea05ac0b500f502ee05d807a82e314e403d40b3816601ea04dc09b00f5005600a817082db00540b64115802a0452009c01302d92ebe50389f1179a28f25c3ca7d2bbe2bc43bd42cfabbe1c1416747e38bde1f8a314c62928b12e06533861314b9241e614890696cf0f1c6f74a7f93d229fc6b94b3b940a4c045304afb9de2292a578c3cb14f92ae6789858e955b075c4fb40bd817a0452448d4cd0af632d44484aa1999a28924ccc9991dbe01ea545ca2d14c2281c4f882ed1cb129fe30b89ee935b29f45198a5d247627da4c8d52f234525563cc8ffa91fb474447e431586260c5247ec00d0e322f0a469c88108b517f607485fd0ad1206e29b86031b9e4dc414a889f099506d60278ceb03691fd6a2d92d08e570bec33186c11f7d1c46040889a8d570c34469915a8c8f171c2e18177080e2ab231ecd6b18ed178617d8211101e3fa22edc5a90ec117463cb875c8b5b1b8c80580bf021b043498f458d989e1a7c086859287df1b8c8028c0d0f2e0fba2c3c6e308d22bc46064543838a345225cc0a301e202e47688657001909060498240867703ac8bb431183aa1972120c7991f85088e1e58a2283eb16a40cfc35d1b8903c629d85a3021e255205fc58d181902e653a807f867602e455e807f01e2) (ReplayFast.packedGroup 6 0x288c5b4c7971441015e4fd835f143627945098057142e166c5b44b478eea088c5a34d2593ca1dd411189fb25fa1dea45cca1b13f61dd436388b8996f1a7c65b4d0ba54e4aac21e856a996f11bc1584c559c6a3862618c7410b19305e5788cd0975b25a46cd4b8d832a0e4a45cc8b91435128e38584a296f329bc506866328d52dd6170945496bf149c9114b578a4e3942596c72f1c092ca64f780d314912c9e6d89020963708249734b11920244ec2eb800c95970d5c19d44a788c2129a552c74b089e24644888ae5185658246f649bd89ba48924b6c69705921a4a480c63f1b8d23fe2938a9491b311c4593463996221ad231ac6390c6a003240bc6131d511e2e06989888e4f1c6c2c9410d8e36164c2c7810f021a363238dc74115222522350cb6f0f15137e4428aca891b185c3dc445f88be06ec009445fa9c606ec0b642bf937a1962159c7090e5e32dc85c422d85f60f720f2c681234105fe222895881e30794513817f045a1a244a589bb130e03c437286e313fa289421882ed05661ce439d85511142229c4558b6f15762aa471087bb119a37fc6678d7309e63ae415f8714856708b407886e3144a14440f28a27056628d40058a2b1f4228a426f8a32856708b407886e3144a1b944fe894b1376261c22f82b3057f0f2c43488f91bfe1c3c67442b3845a03c437286e3145e07945138a2508621ae40bf885115761a1c69b8551244236ac51440f1946603c44f3817f057e0acc07881e5045a12342cf900508d21e5c0ec8a3500aa012c1328b2d0cda02e4749448d81e208b4159848d09bf1e5ca158a2e891b279c0bf8a251bd6235c3dd88cf157607945138af725f627f41ac8ffd14210ace07889e703ca05fc11687630ebe1e5c51a8af703ae137c2cf8a25009a37ac46788cb11ae212c5ae87bb212a4bec1ff8a2f145627f4172866d1bce46a414140f182fe08b40788a11155e30c48c48a29144a28cc3cb8a350c3a3622078c2b314660bec0f2822d0b46323c3ae8797146a2bdc078812f0b0d03c6519822d0b461d743cb8a35191e0c640f28a27144a4fec33684311ac628ac0788ed125261c6c24642b383ca289c0bf8a29056616ac51285111f4210c45158d3700162dbc3508a3485671c9c3b1835d0eba0c64159472783ca4ef45148a33144e08b44a589bb130e3fecaab879713fa28d430e8d088d43233473e41e594661a840f289e702fe024c15fc2bf14511a860f2804b0d410ace5129289145205fc1168a330f2e28d4288861d29ca195433688cf11a2309c71087272ada089438290e70d6d0796519822d056618bc0fa89fd0f2e28d457b82ed102e0792159ca33045a0acc51a8797145e2256a1588da8567289415981e5879608b40fa89fd05da0794508924d129626ec4c392210b020e646288a2b212a185c4988d6f0f7608ac674485f979e16020f2c22d03ca1ffe0fa87c7a31206d20f2c1e506b20154350c9e703ae27f40bf822d05da0afc51481ff144a4a240208deb119e235c3fd8c270f7604943ff8d58857f2e2c55f82be83cb279c0bf822d12da28940f287611086166c4fe8a2910be1a820f2c22d13ce1f1c4fe91f10b3628a40f2817f10bf002c55f8a2a8f8f279c42f822d12da2894350ca350dbe144411686891296261c57b8b8b25f60acc5ad88688b9f3b8c03d44bd8b5249120bfc6a1146a05fc2e741e5946a08b437281f5048212f20bfc1e5144e17b411685f102fe06140c18a33145614d403f866d0e8e145417c8e1b15ee28447fa83fa8d4317b46728a328c5f169479245cf8eea0794513822d0b9e2894371862f13ce1a843e389fc8d43279c116824b009607fc5c6462f845a0794513877503ea46244fe8a11249a2bdc176862f0d42205e287870d17ae24b471086d30e6d1a8611681e5144e07d44fe82ed129626ec4c386a107fe193c55a8a97045635ba350c86910ca212c5ae91a7212a08ac69d462f845a333c434884b234e4b0c8fd822501ee2c6c51445cf83ca289c28882b30c5e173c266894b1376261c26145cf845a079451386a103ea27f417688d70f76173a350c62f03ca289c1598775045a279c35086e50f8f09045c646a18a22252c4dd898713fa0c7c46b84cd09850c7e02082ed03ae200441687bb024e35f466c831f011118be0f28a27056614444a589bb130e23fc48087bd0f7613348fb85cf8eea17b457b83f907321dc451942b388fa1c3415992892ada23d438686211759117e386862108fa1b44a16956c856718842888775045a1b940fa824113ce28a40eb862f1b6507962f6894b1376261c2a385ef0bea28cc515800b146a0acc512851103ca23644708bf710a21ef447b86d108be28a426684c320661c340eb956d0972279a266c62321a9130e36890c10e1e2ada22fc6d10a2218743178b790cba1c3c0e78ab6856708b40058a3505664624aab8a11244227f41768d250b010ace0058a35045a01fc33684cd017f1b8c29d80be8563386c3a3426395c62582116c22d10be098c22f82b1012628ca158c45f045a098c9a28a25056628b40058a2b145250dc293844f0afa22cc57284c30e0a1e343c78251038a1912131c9fd045a002c515845f145a0ac451286ef10be1d747e185a91452098c4f342b1945a27f4360845f0b4a0ac44f385cf18c6284491086a1146620943b68bfb25dd173e42f822c8563)))) (q (q (ReplayFast.packedGroup 6 0x2dbc7108c7f119a3f548dc8d73088a1844159858f14e2147431b84fa8247048c50789f914a6291402089df12de26ac36f851102ae414c7e88893111a200441687bb11f240bcaa78d5925f63f5416391bc824714cc2cd8123185e4c142c981c3254e365a617c123141e324c4fc8a45008230bc8f4860314f930be2228a4513f210a426e84851696224c0628801185d048e44481230bda43a48f448898a66166c98285930386342a091ca0f192627e4299859b148a01042228511090e22244498c7f162620044688cf708de10f42b580c5024603dc9588590976f1cac4734b2781be15a24dec1bd002518e637e87010a02132a281cb270e6d0b761c78a8d11360b7435844f787323eaa169c0850102191427b41298e0a0b4c09486390a0629d44de8d5f0ba232cc3cb85a5038a19140428bb725aa19c4121802d04a126d64da909699e3357c2a18cb28a071c1416981290c7226f42818a7481b703fc3e58adb0fd21f4c89781cb060e036c622450380161d246af85d119661e5c30883bd038a19140428503176e094435a86610ce202c41128243181e16bc678873d069a213c3de8cf91a87149c68aca391a3e27b267cc8471a3e27ba678c5af14b233e46788d43108d33e64f282fb227a463a678cdc71a86284a608c0410dbe075c2888bf316661ef40938fd11bd6031467c4b3594be3b2c78c8cfe9633140c6af49d380f60cfa238c6af08e216443ca81c11a2926f63488a768c7318e453a48bb8a66166c5a589bd0ad518e6094869105a61c1453b85858ba21e5c6af8cb31d1230442c286388b1b2cd46ac41298d220b4c3828d8d14ea1e5c659875f077a29ac4e988bb1f863494078858d06b204a245dca5913a61a446c6800b14c61c1453a8d5f0c220b4c3cb875d1632169452685ef11752c663488d8d13a61f5c0058a630a4e27cc3828a751abe18447d28cfe93a729ac3488d8d05a629d43cb875d0016168c2d485ab1b5628fa470d08321291a7e337867100f51a4653a82d300fe1a4434f89f30eea397c1e5893117161eec52c92fb0482282234fc07f21ba1a44386870f03ea1a7c504469180fe298c386870f149a1a4452c85ef0c2e14844e9899f1cbe0f2c49589291ac6254462d88772142041c79185c28d23293403f8a6321ba23842f786170e0a1a4472f9163147d238603f8a63149a1f5c30b85ef19e10b4e169870d0e1e43743728a0914ea01fc34fc9d312c6267c72f83cb12621eec674448b8d3e51a2169c48b14d629dc3828a750f2e3a246af82d30c8a122c65983bd00fe4f1c0588a1d14c60bec58c88e1159e282437493991b65238653a870514ee32cc3cb8e891abe0b4c32283bd13a6258c4cf870b09c2212c4348ccc8b1b163447042d3891629dc53a87050f2e349407882d3232216366c78a1d0736542a169c48b14ee29d438287971a4a03c416986e90b192386504944713e516363b683992a150b4e53a870514ee32cc6af890105a60b743cb8d250916184435c804d0dde024c6e4835904f608245268a3f11ba2c3ca2888e0891729d43828a771abe358424586e50dc618443cb8d8f04ed122e53a870514ee32cc6af8d610f2e349431f86e51d1249343b58dc90a66166c301876106be1634245856b018a287453a80f10e0a32cc1de839b1fea2ee26e4c79700fe3b626b0c6e31ac228fa6e3d4251bc9358653b870514ea1e5c7448d5f0c8a358405882509ac329d403f8d6114c536de2d4818f01be04ea6b0ca7514ee1c1465987971d12357c372864514b2149c28183bd1412287410882fb1ac2508c1128db5869a21345da88529ac329d43828a771abe18443cb958f119e3e2a569ca1913ca37946b08ad29b6729d403f8a3f14d636ae5268a631b4f11fc52c4d9b84220bb419dc39b260d03b61ad85a901da0cea6c6d2bb14e1354e6f58a449a77028c66cc79902c9315e3368de71c36050c264846f000e192a56ccad920f217942f484ff00192b660b38ad8966f1b0c59b4bed8e8a159a5a3cda708851a463718c0d0e8216b218fc6131ece1a6a02bc057143e2da418f8a231fe62d1a18fc691143227ec02b8a1f16d2286c365804b13ca2fb466c8a150ea2244448d891d155230ac3de94f51bca285c18f85990dda07642228c569a4b1e343c783df120133663828a1f13f617bc6ad86111c2a1e525f6c22f163d2da65b48057143e27945f68a1701fe27ec34d8873123634325f6cb690b6e015c50f89e513f626dc4a382ed0dba2fb43a983bf123624743de87bb19b20c7c04481810be223243088dd3142a3aac6a7431f93ca26dc4a38a131b9617c418f4b6994321a4602b8a1f13f6002c1118bed13c9015e1af89fb00ae34ec50b8b69144634943828691143228743368de702ea03c4ac6831496b7110c078469186be015c4fd8d3b142e2da45118d2513ca1c343488a130d12251c4c186df212a14445ad892a96d327943488a130082002c50c81d70dbe2da42cd8a150bde372c46788d70ff6309c3dd81251ab20d2c97d4b6996d21d8269dc9e50d22284c69d800b1432149c3098d4383ae144467f4d3b93ca2e2c51146918dc61d8c3af859f142e2e2c69d405780ae028c50c8a1513f6286c4f28d43142617bc3484d4394360d7c4fd8d53142e167c6a14d5380ae028c7558a19142a36d44f2405793f6286c1af80570b4a350e3b095071a77) (ReplayFast.packedGroup 6 0x31d478c42e9889e03fc5548c2b1a0a3354889959f05d2584a5add4e30b2d2a664d189671531283e30e89c68e53002c4cb440988124002359c5c31c02425a351c74b12262dbc5628c6f28f645fa25cc00b141e12e400580b70146186c2218a350bda2bdc4fc8a53016e43b480981650f3213ec35144b9801602dc05186e50c36110c51a80b90cda294c2f684b90b56297c0ab8a451a6e22844538aa918fe46e422287290d652d1e21a92450ad52b6676f807a941f17ec53e490992d200323f1cd1317623ca42f4431b8636395a3b7c50f0c2a19521cfc39f05851b7621c903c880f101c25a4137a0de19142f1410394fa040c3cd81372606294a09bc6dd146a0c0c09b41f18c321f8a09bca7b026e29a42f781f0855b199c184880e826f392c081c6dd146a1e6c51193df1cce24245298a770eda368c507810314f61d3c488891312361ef45fd8cc707360c8c5a3820f0d9e24743dd8eb512322b9442a89df12de26ac53481370c223c6430a8dd314e2198c33487e10edd04de53486cf018a277c4b789ab21622b6452f85990ad215ac2f68c911b9e196460082ad039227e430595e7026d2b66615852715b12d1e61589df12de26ac28e88c3214642c456cd03520ba203a507c6dd146a29ec511879b1cce2424529874f12262fec663820f07360c8c48d87bd122230ac4ef896f1356291450788c3214641f481a925e941f29143cd86dd144629ec733890914a628d43a7891317f629dc3b68da307360c8c062891b0f7a25c4609856d23b217b46a98d8b13f2167478c49718ad215ac648843c921328d41cd8a7b0e9e244c5fd8323019a28d453d874f12262fec78e8cc713be25bc4d5820f1aca3d74437cb6f2b351b763cd94e1159a1a345298f5d14f61b3c3a5891316de154c36e886f0142467a36ecacd14a6035436e486fa9c22b345e7868d14a6353c367874d1226277c4b789ab0dba2dbc25b873d05fe45fc2a846dd9726288a20dc2110dba066620d87ca82b7344c0cc819502b61324061420b940a28641058a2a8d23037c2b5460b802e19d431c45439a2605a42f491e315b1108e3328f5a84df1e64137859f1b1e03ba137c0b704de1b8ca8b426f88463c6444280b714a229746308b8b125624bc4fb8abb18b61ef42d5826e88471e6405b80a30dc64624163900508461c14348866d02460c5c3584423816e0ff64fb8af114ba1dec07f892b10de212c5338d0116b509be69b84290caa597484b41239a261d1a05bc12307fa16941378a710cc6283c36080b7144629dc176842311de150c0788d75175a1c143a08eff01c9150e05b81748847283c05b8a2304de29c4108882d045e214a1feca0f016e288c1378a5301461a3453886630d8208446b882fb045e3f6c411825711ce1cc46ba42dd862a1d1a137c1230dc602dc53b866d04de1d1c0ba80f10f4a0c542318cd284df09bc0728745024629dc33680b714fa1b8c0ba80f1053e0b7472a94ad17461bf421c820709ea1ab495c426f94ee19b405b8a23141e048c371821107fa11a42cf8c0d017e1acc669871904de08947d78853021e20942ca8bfb0a8606fc49b8e7f01e10ff652980b71446283c10889df12de26ac52f93df088629a478c87b5235e0ff455d8c27158a34dc429822722fd0ff68d782fb141e0bb4108896f135621a44678ccf0cb234cc28783fd07e2162c1158db487fb277c4b789ab0c160f1c55b433b88c60c5205bc123016e0cec8c48d2c867702dc53b812323120cc452f86e3058e19b43a3851d084629f2163cdfb1c3502de50789df12de26ac53886c10cc602dc1868dc315ee08bc426884b15ca21a434b8d7509e2177c67440b794e2198c0918a0f045e02dc19d89f9058e370c57b944a8677167c1ad8d8f06764ed441480b10d1a242205bca0f14e208bc3318123016e0cec76583fd0162242669e80f087fb0d6c2d593b486770d6c051890901d630948ad40b78662028c53e81230b4a29c405880b707325452198ca5f1e323b2c65c82c7816229f20dbc0a30f69048e53e82c7144606dc4fc8a450246297c50780b114ee414c78c83fd148a283c8298611214617ec2f190cb06610b1e0db8123063225c45228a0f036e27e41088d7d20a620ac8518c10836f0b1c0da8a23141e16a40918a4514be1b7c17681b714e208bc5d686630a3a428c71d41b794ee0b1c0da8a23141e16a40918a5f148a19b41088a7d02ea03c419d8a69168e202c18a874701ca0a7c37e86df0e0a2a347ea8399036e23e25a3c5ed1b9e361447d480b8a6e15a42b380e91c650cee33685a90bf614d46288b471f0a54ac20c8314858f294c091811b148a297c50789df12de144453e81571f4229a422180f115ee4f7c18c82c70bda17d419d8b6f10161f2c3f480d7013a48fc426884b1c4221a466e8dfe8677291450789df12de26ac4248867111623dc4ec91b91bfe08ac2258ccc858f34dc45088a716de2aa463f88cd247e46e42ba8d728247013c09182c714a633ac51185330b46291450786df05da0cec5388bad845e084439590148677283c1768a7719d6288c17d8211175a03c457b833a975b19b429985a328d21e9423793051742070c5d64637825626c2163ca7d0a8e29dc16386370f690b1e53b854702ae0b1c2a8868d0c6f110c0518c5727bd0b1e0918a450a8e055c50786df0b46277c4b789ab114e)) (q (ReplayFast.packedGroup 6 0x16740e98596903b18044e347b58f6a1c143e4c6cf151e2d4486c47b580b226cc3c589cf0dce01b4035806900a21ac433691b48f171b0c04780910f162a1c1de83cb1232246c4ef8e210f7a1cdc38287950c223c123c5c74d17be55fa3a8c15d00cd1a363098f048c372c2c72a4601a0b613ee309861d191513c6045809108621b5454e8750884f2ff409243f7812e085c072421f8ce6386202cc3f713ae01a4035806d00a2016475186cb0e9624645da806900d601b402880591d460fdc4eb86cb043d074e07b81d287ef01a4035806d00a2016475186c7084e270c05189cb0bde56a41fb88ce89731e5c4ef4483811602344e185210bde1e2a213c9db0906277c213870519660ef43cb808f159a4c0c3b689bb136e0e6417e964c884f01a4035806d00a201642138ea2890701a4035806d00a201647518707084f1b1c86c88f91ace35da1fbcc2700d201ac036805100b23a8c10fc08f011655e20fcc1f9043d0cce71e83fe866310d42b342a78e9617bc2908cb080b30164036806b00a201a48da425b8f76030202cc05913b503061e5957e80b3096c4eb86d3011e023406080b1137601641ff89d5078a0e641988c8a80b30a9c336808f011621a44358c271c420162198c0b11376023404887710eda17b43cb80ad0c2e0f1432d90bd2afd030615386d30cda092c4db80c1104a2ed46138bfb10d623e449b89d521b226ec1cc870524ee1dc435786fb157a1f2212dc6d3054e19b4047808b151e24647108bb500b3436402c825a854f0cc44eb86e3137e1ae4125808f011a0a9c4db80c1104a20ac5da8c2717f62ccc3de886b11f2441421889c313b624dc4dd833315990a9e19889d70dc626fc35c808f01160a9c112825b10562ed46138b330f7a21ac47c91050862270c4ed808f011a4c0c199c79707fe4364782877701590a9e19889d70dc626fc35c866d01160244153882b184e2ccc47c8487088a1adc38290d8854f0cc44eb86e30d72023c045825b20120ccc1fb8209054e0d0a1fbc6e30d721d1470d848318fe23444ed876d0f2e1d5478280ad083e283a199c6b90dc626fc336808b01220e641fb8745061a386c19989bb0972441424384290862111449389c30d6e109c2b6856b0dee1d549818b0c89730e6444987bb21490fde35c86e30412023c045808d054e0d041ad8757135e12e444988010f7604941a583f6897326fc882843113864c0c4ed42a7937e19b415384838d0a4412153c0c501160234445889316de200409389af01d6270c21882a68663343448c8bb50e921ae4125808f0116030412d9009044a0824198875112222d7455486f109720d0c1cc8482897319b41868e1b1376118c79f8f5113bd120e5478bdf13a9110621a856a883f19b422043318d72402412580c10662107c70d444188de1adc2c78cbf0b25107e06286b9011602343a8891312362dbc5f98127135e03ac4e186850ab215542f685210a2a272a198c0c50d724024045824b018219b404687511226246c5b78bf3024e26bc07589c30d0a0a9e6dd8554845312ec37f41618e8e252420f8eb108e5055e5338eaf14b902de8678229183a13c422c40ad816e0a9c0ab816103ea1b948f8875d13f209043cc81d7015a29142888b351f0a432c5414161866229c40ab8a77054e02dc12586630d7629f40568a45088212e429a8f852196178c2f4951b1dce05845818e3302d1110652f844f0a2226ac4ef8a691d963c6427d89611c7e073c0eb88b30e161c24828433182ae02dc0498a7c82af0a9c05b824b14a6186c53487b502ae29c435d8a7d015a32620dbc63b17e1055e05b815706ba0a9c6e2415793f202dc19886e5036e055a198c2a7016e18043b1415782ae02dc3748a451152233c6a9415794a60a9c05b8a2323e22f6405181570d1a1ed42a88b6f119a354a174c35d01d6456c9068a890ad623cc63542a7854e16a44fc81d70b4a29142cd851105d21d6459a8ce314f90ba617480b714ee195c15385a5148a14442d489f90662288c0eb86e5009a151c646859b10864c8c3cc822501fe2cd46828441109e2a9c98887bd18650cc605b82e90dca0a9c2d285a9009a166c1ac925d14ee039432b866d0e8e0cc470d84b912150ba615385a909060ba45114483854e16a44fc81d714e216945228547191a166c24184fb94d23c644b08ae31891120e1538a7d14ee4c0c3aa8a710b4a291436285a9009a151c64685351dc629c40588663097228d405b835913f20b444588d010412031442491d717ee39b2153c0b7054e02b453e42a7854e2ec44678abb090616bc53e8a53016e055c27d87b5103a028a27dca5309f61544051868c89070a9c5d888cf1576288c52985a3181a1ed40ab9372854f2eb42d18c1310d2233c53e8a5f0632291452980b7049625bc4d589df054e29dc37285110cda34cc534844315c228d4733874707363f8c0ab954318ce33241128eb507f227144ec884d242247dc63f8482982722a45224bad948a2eb445488ce9763288c5228bb10b46297c6068a690f6a34d2606c0b70972028c3728a7715c219b48e887471c36242e264906f12152ec65118a4514a602dc4fc8bb1014634ec40e8d5297631ed46f54bad93f2294c06981d704b228d422187b51aa50ba653889f912de277c2a3859b0b4a323452282e9119621940eb8cc914fa28d453b8c490c22) (q (ReplayFast.packedGroup 6 0x265c29080bf134600bc01a898b086215444538c7f0daa1212126c00b0bde265a0afc98f0ae202fc4d18b43066d02fe1268c2b017e057c4c9424d8fee09344c580bf1326017c4cd80330062096c4bd918913060bec1a8884f10e6057e01880350afe1a6c30e815e84b700bc0188fba849b096c4d580bf1326187405f899308fa00c401a824d0afd096e23e80bf132600c401a800b132e149c3098579049b22cc63f86d11e89057e39489aa817f017c4cd8033005e00d405f9005131609344bf86d902be263c218858d0909057e0af897b049a25fc02f899b017e40144c586d9006600bc2998d59182220aa126c15f12f6017c4cd80bf006600bc01881650dca260c7e182d9131d057e02f899b017e40144c58033005e00c42d18d8f13060bec126815f12fd0936372967282bf1b641089252817f017c4cd8033005e00c44d3815f132e01fc3368de7017e0be44c586d1049a323c4bf8d5917ea0d42126c9a700be266c0af899700fe19b405f898b0da200bc018897b03ae3d145bd889282bf269c3cb89ab00be266c018861702be262c12d8d2d0499096e0af898b134e1e5c4d5861700be266c01891890499057e4d387971356017c4cd8033005e1b440af897b191e25fc84a8ba71ab1057e4d387971356185c829815f12fe024c4c7424d8222260a02fc24d04b6017c4c9825d0d7e1b044c595b912fd0b6617d91e684bb198c16c825d2ae90b66aba88ed1666017c4c9824d04b600bc01a898305b256e41ac898b175240ac4c742d9aaea23bc4bf882d006600bc6ac4263805e00c40eb842684b7098c4d186c304c6268c01980310e9a24644888ae504b5098e019826313560b64a268c1885b3260c13189ab00661c1c60c89a715ca02c44968aa3130d0a9637e829f0771098e3cb89a684bb23bc729883484b72aa4962957480bf1aec02f89970a4e00cc01880350cc6455a126c9a3006600d46bc405f801626ac02f800b1356187401880350afd074e182953e836f17bc523415987c20e3c14b839102b2019c73981630ce6100c09381451d7e4db4005819b0df61db43828797036e1dc42f68dcf09b613743a38a810a3a25243a589131222246c43b8c2b0f7a074c5308a571a6a1dbc309895908b61714790888283a72a04739874712921d2c48988770a3a0e440a281d31492310452341d3950239cc3a389490e962444615891316de14741c78297072205142a88553018a074c127833f049a16c41b2826d08621c4c51d8de51471093606293f10439074e3a5891316de1544011891b0f7a24446158aa912322b9443b805105b209340e98a17158a0bec73d876f15361e8c1a6424d80a2286452a8e7b158a0bec12e87a716ce37c20e9c613220506de1f08391071e049c73981630ce61bec75f876d0f2e1c1414b814526da002c0cd8a650ee229b433984030bda373c52787471292296c54080510c2614844b389a30cc638fc22b81b70bbe2d8c54b8ae9112e15ec25a88af10ee17120dbc0510c26148447388ed10ee1ef42e291831f4612d2093c29f052e058c0ac84bf00cd030662e8a5c811f227425a406d811e1b9438b835d0cae19b4358823d00da07d4046895d001619b438b86af088a221452e8b8114a22ac44da408f8dca19b438b808d0cae1ac411e806d044a1abc222800b011e29745338b810a4e205c55f8e511442221407880e51c31024630883bd26d9023e37287170cda27dc046c6af163233c2045ca6713ee2afc52e406d8cda1c5c357858512ee2524480932f26da11c456f83e70b46511417b406b92024d7a034c41d0ba90076028801d2cb10166028801d005e2ada028c9db011603044eb80591366023402889cb00fe17ec03489af08ba31442d482851caa42a4405926701bd01a609389c700a22e2c6454051811a049c4e3806900d601b4028808b1d4603044eb80591366023c4ef8797268a26fc131868c811f01a4035806d00a2022c75186bb024e271c034806b00da01440458ea3011e024461f408d9386049c4e3808d0182275c04580a3139617bc55f408d8182275c04580a31396270c09389c700d201ac03680511d46016404685ef08fe2c7425c82a4824f022c06089d700b226cc093835906ba26dc4d789db0126028c24189ca824f03044eb80591366049c04989da824f022c06089d71386028c4e581b7024e26fa0dbc0c113ae016473289b2824f10c4034806b00da01440458ea30d7e016404885ef036d022e4ed81d300b226cc06089d7011e023412681271386022c4db80b113760f1412d89c71cca26fc21886d1220a45bc1ff425b811a024427d8ec91829022e093808b1385049e0e9877500b226cc06089d70dca07d412089af1716271a045c24d03a60234048808b138e13ec32e825b11ad022e02c89b30182275c045808d1cca323c4df89af08621b4406991050ffa049a126c1d300b226cc06089d7011e022c046835906ba26dc4d783cb05f60ffc43487fb109633044e38093049a270a0e9c059136603044eb86e5011a02444ef8c8b13b61e5c6078d23135e26dc2418fc3138e13ec2938cfe81831b3c3a6891d0f761f24382878b139e074c06089de83a7074c02c89b3047e023c046883d03a61e549a7881c80231d0400841d38c02416c308874f123231fc48d8bf3138e1ed44df808b011a024436a84f1090e270c2228e0b1186) (ReplayFast.packedGroup 6 0x3c6233bc67713612a9e6308fb91edd26364c689b0953b1374875888895372d2c8f480c52af626c22f5c5eb09692a661e280ac952f1c143838cb3015920a687185a5261200c44144a83a2ce1922538cde90f2e26148858e8894a716642c74a458c7e164251ac0eb1b9e1da44ed40e181c20392511c63f2275283e29990aa93bf019463449db86ae4d824ebc07b0ad1162e049835f17550ad63b882b51b9d01de042874700ee5562281d4ed15e624fc4f789e3044a08ac17686b10e0a162c28149d58b3a01aa241c483142d2616322800d286a1e4209fc0eb06ae169c02495bd259e04fa3fac66f1bed1f8e3a283f68da7266c34646358da626122fcc6d113d117ae44b868c884b1b7c51c41fb847a302a0e2cc2b12b107060e18ca28373073c42741678b4e15ba0adc1d723f21d4a09aca191cde28aa08bc535001602040b38117002e1fd40ad830d1d8e07140e08ca72a7204d42fd85f92a921584075859516e5056e08b853502b617eca27906e82b71fd408b801702ce020429a800b02b618d421281c50372070c76382f90bd607ec3f1856683f72dcc0fd84350aca04ec09e835d009d17ae3fa81670102002c0ad86350b522dca212c08102ce1fd40ad86350016045c00b80830a6a17ac4518425194a0be40fdc0ad275628845b98af10efa16a4495856b107e031419281fb28bd18d629a8635026a4c120adc7f502ce020429a815b0c6a04d40058b9501ee29e43a789111552305c51047f5822e14d426486730fea41ba0adc00b275629cc5788bc514f904ce099812b0ad5045e0b3815b194e17ec18a9539226a002c4ea8117038214d43d280c30ac2037c2c88441020527560b3815b194e17eca9c800b062a44d408b81c10a6a1e94061856101be03ba0adc117062a14d40e281c3188e056c83741178a6a0c540418117038a059c1cb8de31799056e0b38391226a130473f815b00cd273e68981690bd1272e19b880e938f296c9d28613001629924e1c5cd0b9220742f88578937f579c2c849bb83aa073c74284f2936f39ec3e68c1e936758242be4627897e1bea0edc0ad1e323184495884b18b61e8455d88630af603dc408892f0f7a076ca4185770c4e17bc69a876f142624ac55d8c4e8c4f298465a8a3a83b702b40ed88b90cc6189a431cf19015a295452b8a47142e451c2f783cb19a24ddc4f6886301ee280c0edc35d03b526be61b8a56935737ac4f6447188e228e24d3c3a12ab5268e50b85271431261e3318a4a81f3092c5f780f891d32c4c5548df281f31c1c07c489b8d8213ca448c987161d181e3038c188c4f1e844af86271496263c503468b8d1649bc34346999e4e226a1edc92b0e7623a20e9ca5714c238e44f840f9845e1de4495884b18b6359c34a8e7b0d321ce439d889112ae28e44f68d6d23ba0fb41ed80f911bd00be01781d280a3014454c46a3805e0144351486f80a200bc437441b80a2106a0ccc0510331108e017805108450ace028802f05650afe0178051057d036e028802f01b5128e01780510945130e01780510985084e028802f0425267e028802f19d1191e01780510c8d266e0288c3c878700bc1e14607805e01443034773805e01443b9490580a224124bec05112f9237e017805111bd069e0178051034d1c56028802f0e29265e0178bc687b3014401783d890b70144017885a932700bc028917e882b00bc0288414931f01440178d0889230144248498b80a200bc64b427380a209ca4c3c051266111e6028847885cf00bc02882e6896f014401784b68b1700bc2c54983805e341a4bfc051276525ee0178051218125be0178f62924f014464148fd80a22b22454c051005e31c244ec02f1a21224e0289606911700bc0289026909f00bc02891f690870144ab043d180a200bc1e8483d805e01447ad4835805e441a415c051005e4512044c051011120760178fcc8ffb00bc0288d648fa700bc6e047cf80a200bc89747cd80a23c3a3e5c02f20491f260178fd28f6b01447ee47b1805e3bb23d7c02f00a22ada3d6c02f1fdd1eae01780511e951e9e01787ac800b00bc00247a3805e1eaa3cfc02f19b51e2e01780511f4d1ca601787a68d8300bc3cf468d805e014454b4639805e01446f7460180a200bc3e945c5805e01443d845b1805e01443e64073805e0144039458d80a21eba2c2c0510f9d014e02880528af301443e544fb80a22ad2279c05115b513c60288f0089730144574448580a22a6a220c44114b9120e5c589e488e32e2c4f4445f9ace3812220cb8b13ed109e5d184d70c150ee6536866314da28c4b298a0a866f0c0c51842678ebe1d842cf86ee84c3386c35b897700ee099c130834485b32d745548c611b85098e373866d11f90976031863884b7386c19e424d88be164a05fc0dd2bce04f202fc051005e21541818aa318c20f547b791b107ba13cc7a58073014a20dc1448378806b08ac11b8a0680670dcc1bc8179208500c670d87450b4e03ac220402f806200d40174031817e268c5c8805f133600cc018835105f22b1c4cf4035817e268c461851d1686434a017c035005e26ac019803112222aa466f4035817e40da017c98f017e268c01a897f049a002c4cb8521006600bc68686d712262c840afcb6f19f900d602f899b02be264c01a80bf13460434131897a821b1b9c23485a1021900d64c7824d0016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec14a860a83771d042b441b38e0a307a073c04906ae039c5654141836606ec0a0428185020abc141420ba33613ca07eca6301fa2814176814914ce1e5c1059303159a1db450c80f1073242fa105c14914ce1e5c3b6839901fa2814176814914ce1e5c7118b0b0baa29841058a190162248c078420b8292299c3cb8e231616175453086630732082c07e8a0504220bb417d86a9260e0ef454b42558cea0a92105c0fd180d07e6ac38ca48293299c07e80ad140a0f6c1e58a630cda0bb40a48a4904aa373c17892fb07f227bc1cc87c7041649dc14b8969151a0bd40fc82b485e30f2c434886510962d74632877b14aa1c14553927701e1095607e80ad07b60f2c531866d0292292412a886910ca212c5ae8c650efa295430890a323d22d2c5539305082e44c4078425581fa281417687d8829302b407e8a0512b6299c0a485ed0bea095405880f112720bb413283d510ca2d747248bd70f5d099675b8f8d199d09562f680fd128905260568a670a8e03f412a80b101e2099428e87a102922adc2d19189155e28ec65b85110b1e184463d426594c602b45338255016203c41ea830301fa2adc3368265147646242c389ef14aa3c6472842658862154445088a716ba2aa463f869d1ea109560568a6701fa301c502895b1432082c17d83cb07b6298c336826505e2263c12a8f190f4a161c0c842f181fa281450c821105f6151c28e87a11a2e161c80b85a31d79099650c8a67015a03f4502821105da217a12ac0fd140a2864056820b07b6298c336821105f6256c4c78b770c223c644f789490b4638b416e414993de03f450283c525f621945ae8149147634b45cf40fd866602b407e8a3b2aae27bc12a86e505e229244e88a550b3e399423487270e3607642c781c304ca1924283931c8667299c07e8a3b2aae27bc12a86e505e20f6452440fd94ce03f42f683330f2e19da199c2550dca193497a89ef03ae02b41788a4901fa17d44ad83cb108e1884311884f0666130a423c0ad07960954372864d25ea27bc0eb82f11492144432e8a63119e232c336888d16ba46e474587808c9b02b41788a490a2203f42fa82550dca256c52a87a11e32298c33683cb0892232c47a84cd21f2130a224cb5d18561e04745909684ab2b6c5308a6705e229242248a3b2aae27bc12a83d98eea1e5c77c8d2314aa2f5450c4255815a0bc45248a3b2aae27bc07e824b12b6095450c83591cca0f6212ac7070bea1aec445892b115213cc287864d0efa09541e786008893299c1788a4901fa17d456d8a610d76198c2f6824b12b614444238797015a4b8c3838a5525ea13cc4f7877111520e64428883f111a359c58791b918320784224889095b7299c53086bb0cc60bc452480fd0bda092c4ad86e9147610c428885f5108e1e5c056870709e61dc445485790732214441f888d1ace1f0c58791b9091230640f084490086224644891110d81211e5338f5d01f90bc617889ef108e4e624d8d1e9169626c49ba8a9327212a6e3e1863885e303f42f682f10cef1dac5334491a3d219dc5a542f195d229545c58ce1015903f607e8a4916424e644f79345147612443728a6115b637ac0eb88cf0ff62a6c52a92e305e202b254dc6e527324d142cd8915153a2a6a178cdeb11ae1eec4678d671c0a1c145338cb30eda0ef4178449181fa2924590934514764e644f78adb1432256c7e18a55171637ac05688cf109612449278a61077a46345314b2181fa2924423ca6701261e5c52a80ad171627bc1ae81f5108e4b8c53048478e9228ec4238e62963313ec2514b0d8a66166c8f4899d0c192b6e07e8a4915b62ba60498a6695b72b6c07e8a4921c628ec2888a670f2e02b478c8c7a95b703f4524930314cd03f653380fd13de092caab8a3b08622b6c3cb80ad15d2298464793731e322fe2574c5110da210c44ad96510e0e29542d1863b11521544446851d23723e6c2228e6a95b703f44f795571476303c8c88a612ca2295207ecadb1432299c05880f106b2256c07e81651b8a1e5c05683d11476167c1eccb8b14a90f460eb84310a2237ac60288cb01a22d741ec40fd95b6286453380b101e20d6453083d114aa399451d80fd015a1c1c6048dea81fb2b6c50c835907a229547328a3b01fa1844533824b1abe1c14288843114c21aec331895b03ae37ac60288cf01a221446b38e7b11210f4607e8a6114ce2b6c50c85712ca23c6451d87971d2903f65308adb1432299c07e892b07a22954b288a3b1d2a1e5c63080ac87a3298407e88cf15b628641ac8e65213d03f653386bb0cc62b6c50c80b101e20d644ad88511576223407e8a551cca28ec5878da92372082406280d1089a0d1427d839907a2312a07ecd6718b62aec35d866312b6147c69b8d211fd62cc421780c901a203f447e4ae38bbe1f3256dc0d315b628ec5ee8da895b7299c56d88a111562dbc5548801108a1eec4668ae314aa034c622924f07e235ea571c95b1df234740eb83cb21ea197c4d387ac95b7299c23e824b12b632f452a8ef91116075c1e58869119e24ac32f8e430ef521c64388db107ad0f6e5308707140a1b1c1e5822f16760f6c3bd4ac9a5f61b1c4748864956f0c0c1ea8b3a956b500c65a464596aa25221d8c64b0629021604280810c890b360cb83b1067d07be0f581ef059926ce39e8b13185626ca2f3c6110bce) (ReplayFast.packedGroup 6 0x2e0452e808b0a4e37942f88cff116e1ccc3dd8996807f002c738853314462b7c18a87a5001a0f7c14e803f23fd034e06d805d0ec6033c4fb8a6f0d7629d4020800b01fa283402580d306be08bc0ec821f088a0fac60e8399195a23ba067c0db14de1aec02e80cf0081007606d8a6f0d760174020801d13ee033e2d595570ec60d6c1d3403f871e02cc0ae860f0c1a2d2a00ec12f023629d455680db008229bc35d84f700ba36041ac8a21008e14cc125800b01fa25ac01f8445209a23b44778bf30f7a1eec87a8cc9146600743d286110c2a18645a4868d01ee033c27d401d801603f44b588c90cba1eb407d801c807f167c08d8e0b16460764320890101ee3224651803f23fe049407887f7155248fa097c0db14de1aec331800b01fa2e0452e8de501fe22cc45b8c5b15ca20044678d751192007608d804108fa2ab400e8124817f167c2d28a5d110a02fa06dc04101b60174aab8a750cda1c5c35880e98dfa026616b809881b70174020800b01fa27dc55680db1c8e2e0452e80e90a4e438c2d28a0d00960b1c0988de519fe22dc28588010f7612c462292fb1f5610e406283bd0732317c1da40e98082017406d8e470016221404540db81b62ab44fb805d008228840748101008e04bc1f7410188d24c149a881ff0f0a0cac02540e993ee297453a866d0e2e288402e800b01fa1ac43578225088a205a06dc041001618bc802888514ba036c05f89f681b73fec02040bf80162afc07e405d94ea01043748a0d0dc629bc117800b01fa25ac02e8b8114ba149c05f89f7155a022c6f280ff19fe17bc2f888b3116e143c57288011ca6177c68280da817f002c07e805d14ba149c5c080e900821ba450682ed0dc629bc11786630d7225ac1d3821f061a02fc384870b0bb21a5c22a825510d221946138c5b10a6247c104820d0f7e1f041a0879f0c0203140808307029a1f4212ac0410dc629bc35c86e9141a002c02e8b8114ba03f429383a7017e1c2c3848255043e0c3408d80e905da08bc23e8ccf0c02561c3df8979008a03140758d5914a21a8441245d991da23bc439882d0f76247c6678a9a817f0bb43318d7511da23bc6b38873105a1eec47c891f2536333c05f4255801603f402e8a5d0a4e2e0402086e9141a0bb43718a6f0cc61ae4382871f0e3a35d400688ed11de359c0cd8873105a1eec47c891f253602fe39b87bf078e143c300405d81d201043748a0d05da1b8c53786630d72002c07e859f04aa0e9c10f830d0d5602fc4428a510e0a14846ba86a911ce1a141048b6f00b9087e11780f12a06353205fcadf061a1764ac38949043e02fa1d3ca0d05da29bc117866312d62884a2f82fb0d52214c384882510462ed49d68bfb16262aa44358da1064a1a5c6828ccf0742101404e88fc84ab01042cf80e90dd2283417686e314de08bc33186b9001603f44fb8aad09ee1c141d382551442517c17d9187190e209452885330e550e9e0788d4d077e364a12ac3eb061a2b7c1cc83a708020954434894912f2359c9538b7d0d2d13de4fb8a0d05da29bc3318d7516f21aa44778a3328be1eec27b83ea81d301043748a0d05da1b8c537822f0d721d5c074863b261227dc556869d0e0a1c7c56489010dc11a763c78d25077a364c6a6463b941a0bb453786631442517ca1886a90e0a3492074c0410dd228343718a6f045e198c00580fd14ba149c069835b1442517c17d8edb10a5034e52e8527170225ac4fb835f155a022c6f2831919fe17bc2f888b3116e143c57288011ca6177c06d40418082290c0748511001603f455680d314ba149c31d40d3801603a406980410d120bce299859b001629d4179871d0e3e0034480898d260a47a448a8bcb2032277c7718e1925290bce53a800b13621a74299859b0dbd034e4428a5101a60bca36fc4dd09ae24542b586fb1dc619cc03d469da4262c3231dcb81156a2972020ca75008217b4537869d01d2002c336806d0e2e49e49ba91e9170101065378a7501d227dc521804111a20bca020c06d141a01043688511176a31fc24384451e7e08946ac40e9801625ac0748a6f0dbe2214528863b1b06211e5b788cd056518ee0748a6f1486002c36f8a51110a144452186c51b062ac44538e211bfe18ea36fca7501d21b7c3ecc7d9117619cc33a80de8fb31f649ba898d118d1f660058b0d23d2135c37d89c90e3a2404006810f16111b7e52180e914de1b14288800b01fa2e0452e95270a4e2ad44b081d5039e22cc5728a6f12d62c6482640e98d3a16a453a866d0e2e4dd42ea86fd0dbe47a407446df8e2e19b400584d70c1a2f8c4ce86b703fa0392074c66d0ace15bc072853701d207f414a80670d6e12ec239469d8d3a28340368a748d3b290c528800b110a144412586df01a619543088d831562229c7108c7f1bfe120453a8705088a19b479f936d062e4d52069c8cf1576360a023c24b08fa002c07e888514a214848b080d3228e185430c89891156011c3dd87bf21ea180233bc3c70c0119364d58a3888d7033406a889a885b0f5452b43db87aa280a1ecc7a71a050f5630e8613015a002c07e43338a3a2a1c4888c2b0cc624645728b3112262fdc6118c7f089e37b41998481085a216a199ca8712322b9459642f58e0e2b02178c46b1cc10abe3019224854b1814348828f8c06373c2fd8e5524320a3a141c6031b9e)) (q (ReplayFast.packedGroup 6 0x47ec3e6409f877e027a0d4c80309e5027e1cd84df123a1eec1fd82fd12262fec191817b198e21541b98d3f03c6027c0ce415587360bf44348867107e215419183731a7e0b140d4809f02ee055226fc0fd1e8d12c62aa949701ad12b618995c2894b03942b385690872038c033448f81ca275a224c5fb08920c542a1447f81d23cfa1b5d2fb06d63eaa210cb2f084111262fd85148843132433683d323ae373420b899100190ff630d86fa87df0d5c7628e8f0b4203dc34d8a5a87d708dc1e3834c874f24743dd891115520f241b083fa83431cc425183f9034210020c6c91116ba0f2c5eb8c6112322b943658e37074e2aac0c686390e760c1c3f996090aea04221d3c6cb045e57c43a64355abce165a196c2fb12262fec191891d0f7624445548cd1114a15e404e908a86570f2c17bcb452396318216bc0fb0f9d0b1e3298401030a265a0ccc11b001629844af8a4b058e17bc2168a6f15aa1e5c23e8765140e18d498482ed14360664467876f057e1db401a83c711c90b1e5258a6f0f2e046c6c791910b46281c31a85d10dde11f40cc886905da29bc3cb800b14d61db471183991b460fe469286e104df1c7c480419994360bec503821112be309c41f8d31033100a648d87bd12222d740144259814627ac76b832c815f55bc0574247813a0d3a122c245048e0b7cac342558046007c2ab421f89662e8a106c65513ba142c695909683ff1c5c72741a78db22dc20cfc09f02ee054a0aac155100a1a320c3c617030e27920abd2ab262d05261df85ef1bd6312c465839916ba425421580ac818f151c1df800703ae17bc80980c7006e052451e81650f2e02b46bf8b148293253c0eb83bf0bde14843318f791a7a219c466823707f607c43b786d2801f02c42f785b70b5e003c8f883590ec21e5c05684211e323e6c238400f81e20efc2f7800f13da28e45018deb026342f497d400f81e20efc18185ef0a420f542528abf001e35cc23f88fb119e27c438285d2823f3b5c2c440c793ca284c50a80378bde12b200ec367249a00745098a151d5600da00ec367249a0104818801c808327a44f58ecd006f17bc5ce401d87360d9c926801d006e28dc1df85f1189500de1b3924d003a28dc1df81d7114a198c12c837110d2219c063811f01f622346b38669254623f200ec521195e44a441d4007806e001c528801d14fa01040a68a6f0146241c5f281310d760524442892b141a09bca2f88510e4240fa0a6c799200904c601b80410b3e2f6451082fb003a001c5288a6f0146241c331814912561484408412f8cc62e6a020c0070082110c051801d287a00dc9d58955135903064578c5b16de24ac69b8553085e069a020c01d14fa0304020801d25c103be0b183908083007453e892b125a316c710815700821c3427280ef141a2f0457e40ef806e001c00e8a7d2aae0ff206dc705183604a2020c00714a200740a4943d14fa03040208047925221dc4958abb0be6154c0bb85c68083297400e814914fa24ac62d893b12621eec0608007287a25ac2798af1020a041c41a884f1eb2253404483f8806f001c5288ab11486007453e804101b6283402385a314ba50f401b8443026203c201bc01d000e290c01b8148808f290c0038a5101b628344fb8f3b144201042d7804703fe028a023c007008d036e003801d01b6123c00380db01de00742218cd905ed03be06d80070146011a06dc0411486001c528801d0b4629749d580db14de028c26f40db808200742d193ab000e50f452e8a51148629f44b586e50a2229d47d0866d14ce110c078947301b63d642248105119620d483e84f2808303bc0978041033e2832020c01d14fa001c5288ab1148625ac36c804105f608440a6820d0886052457882ed131e04942c0862d0c560e843d74037806e2942106c04101e2084452186d9003a29f40038a5115620e6c89688691fb10536108800714a21ce4290868714ce238c2218845126e03c2020c24b025e001c510804114ce0534a1e81ff98ae29d20a6c007088603c400e824b14fa29445588a4314ea315c52e8131a1f2297436c8a7d0a224eac63b8871125624bc4468c5b0f7a122416d907d00b1010600e8007148629442db8037910a00dc020412f825e001c52880ef1562092c5b693ac825f001c528801d014605242908a6f0cc629f44b58b87125624a44288abb1ace204400486071b050496387822b1ad9034e41a84f2800f034c2cd800701df007407740db8dca007453e80f128e631dc4a8888f1256299c222884b01720d54336921481a7001c00e8b72819f18f47b740bf88661a1a045c5a51cc501763318bb71ae9001e003801d0f324e62003c007003a5462003c01d14fa28343e38a2128be001c3a0874501ca29d417694090b020a7c1cc8698800f1f1c51082fb141a0174a2f801d14fa16a44b58af114ea0bb4a04866d0b020b741d08007104a219c4948853044a08ac20f8a5d2356267a003c6b9003a29f44b58bfb10ee36541928739018a15a42b585ed15261a94279841f000e20d40a480c1013e171a02ec5a90eba00743cc4047803a123a020c885185235ca01fc4cb0dfd0076020800b019e27dc05f80cf13ee036c537801d0e121c1453a805d0082002c07e896b155a034c5b58a21008e0bec045803f01e2332443488671096215433488431a99022e55689f712d6) (ReplayFast.packedGroup 6 0x149406b858d0fd502a607593f080d3027c0348a66813f07f4072406981fa2994534805314321b3c04f86610cc62984531874718a61d3470d8a2b12220efc5548f17044a01a479f409f81fa2994534805314322a3c48d8bf3013e0be41818a2b01520ef41a3815b150a22fa0adc0c501d624d44f740a994320ea407e8a65151e24743dd891915ca256c0f18c2d14c629846e781590bbe0a5c80d8189139a086c270899f1409027e07e8a6514d2014c50c8a8f12222aa4367895b14c6056c04f8a2b061a078c6168a611b9e0a5c75d8189077a086c712409f951e244c43c891d0f76246c3de8911155221545fb83bf1a8e48fc054809f0d0e10240d683fb07fe0e6439a8eb2835b07544dd84f306f207a4360409f951e2444554923f015203dc6a383bf123a1eec48d87bd122621542a3820903c2079420186c1035a13cc04f81d521e9079670d807b06863ffc06141ad800a14c204fc0a90a52260c08385730f3e13cc346850f0621014e07e8a6512b6299c02982fb0d9e06b45248a6914c2027c5158a630616078e531866d0e2e2b1c93b86fd070225d20d6c74f12262fec6988327035a1f2427941ad864e2fec43c86a30cca07942358b9683431dc475082971b9d014e5348053147603f4532809f1456256c543891d0f7606840d683bd07be0f844d383f907f6273417581cf09c21eba0d6c1a101fa29945438a6314ce078c17d80fd14ca027c5158a671caa0eac4898bfb14c6256c19081ad14920c2c6e786dc835b244c5fd89111a6213cc331820f0359078e07e8a65150e1b0c04f8a2b0ee2078c75082971b9e292417d809f1456084475041e381fa299404f8a2b0eda24446158aa912322b944898bfb12b61c143c2871d118e119c0ac874505f22bac19083eb04e629540f1852b013a2a541f6857c84e7175c2308a531651068607e8a65150e246c3de89111552246471086c314c6299c04f8a2b12b60e641d081a10ee217b41398705118e066c0ac82f907d61eb424f873684e70e6407e8a65013e28ac3b885ed150e244c5b78ea1052e373c524831b042303f4532809f14560a7454389111552256c3ca861112020fac1398a5483430e841cc80fd14ca2a1c48e87bb12361ef44888aa914ce027c51583bd05f633441f58cfb034106b63e4880e83430f7c1f089cd09c2256c27d868d035a073c66787350cb5014e07e8a6512b61d3c48c891b1c421ef402983990a22068432f83f5056625920d0ccfb14cd014e02980fd14ca1d3c48e87bb12361ef448c8ae50d92256c4d381d508020af42888c490526197c0d7818315d61cec17f83010b01014e07e8a6512b6084407e8a6512b614443a7891d0f76246c3de891915ca388402984fb118206842fb898b216e362a24ac10d1475119e739831507220e3c0b1829d1399084621886630d7a36b42888aed12262464108820f18fe21bc24487730f6a4d72199c6330b622312187c9952bcd0c2e0ad80e4853719d433986f909fe13f45ad8ac2852b19cc37d428f824e1bea103d0a30f7107f60ad8a6283171814147415b81fa29940c5815b0e9d062e33a801705ba1294515415b923a1eec303815b03fa062c50c41fd94ce206c07e8a651186056c1de81fd14c20a6c33183331476081c23389ee840f1d1407e8a650b4e0fdc0758a050ade3e1c214839916362d4a0c5c09f14560a7c44f8af482b7299c0c5829521463c641038a6901fa29940fe8a610d7a19d407e8a6507960a0c38086fd0ee2140467a83990ace16740ad89ee852b0a5407e8a6503fa2a1c5304295840e062c534867512222d744d286fc840f062c0fe8a6101fa299435e8287053e28ac14a8dcf14d21dc41cc83c501fa29943a6891310aa3caa0c5c1fd14c219d407e8a650bb2286418789b914aa2a1c4888aa90c7628ac0c581f729ea340424a418b8bb2286431d8a2b03fa298433a830f137229540c580fd14ca2a1c4888c2b12322b9418786630d7a19d44ad8ee30f2a147438288c716622a5482a8b6303360c2c11284f10a2a081a31dc29f1cdd17660fe8a610cc603f453286bd0cea077c4ad809f150e28ac48c8911123a0c4cac38e7315ca1eec4dc8705118e0e6460f8a5503361d1c3f087cd0a3a0c04407429b83fa298407e86bd14c9062e14d8e731cfe06fc0c5801285370a6c0fe8a2b0c5a1e142ec8a668c5b141ca588648894b3b8c25245d9a606129214dc6751dfa19d437e8203053626e4321429bab0e28ac33a80170dfa080c14d81fd14c207dc308890114aa1bec26584d714ce1d1c3b8851d0732368c7288f7f092b27bc04b8a0483fb181c1db85330c5a175430387170cea005c27e92810dfa11cc67a84d703fa1ac42ec84950add18b630387170cea186e18b8f3e876f1c5c1db8ac68c0f29a453380fd0c0e28ac532861b0e9e244407e8a650cea2d7463b88c3076e1d1a30dc0fd14ca278453446078f362b322ecc58914561c5c06280fd14ca027c1db8a1901d62b1c4f788b11185162638b95868b03237c34944a5813e286218ec31d172d0cc60728331094915fe0728331091d15d661590b3089e3f1c2bf870910b515569ee824e8a9b202c06f44bb85f646c2093c29d052e049c00684bb1d061d422a1c4650a11145610b8a04827f15442ac80c520b21532073c5a701ce04fa27bc1050f990b161e4868c83c7198c34a869303c2))) (q (q (ReplayFast.packedGroup 6 0x318445c892b125e0bec40887bd1a850e1601f829706550dee293914b0af50ca601f829706520cae6e78006865300fc1c2826d8ee2001a08bc29d052e045c98892d1001a13fc72e89cf071a3a9201fc0272b0e00fc0d187432a1e0c520d1cedf02d20e5a01fc0272b0e00fc0d1825d9dbe02cc1cb41a3834600fc013958701ca1d0c18683150e0610642b385a9248a41ac5c641a3807e009c11495871d421bf49028e550e8619cc05983ba807f068c01f822989ae1bfa01fc027034641b401f41a3ab0e03941368568807f1bf401380672b0e03943a18ebb0c1a0ca2013c02707120e2c0de8edf034603940b480b3194a0cac19482291976180c9d3803e8453009c1c581a301ca0e2476f80b3194a06f4195832902ba05a412e82290c190ca60dd826d8ada1694a02425d804e0e2c1c48edf034603940b480b3037a0cac37f84cb19ea135c2b641a9815a288452e82fb1ec1068e01383891dbe0e2c3d286750a6a09744de4027877a0ca419981a30f4a19d414f8daf0a6606a43058ba32b0e4f5444f806509aa134c3828af50c1e02b478c80270e5a1e0c495892d1096388413682f7044a1ab495c8079057b284c6ff89fa84db1e942998017160208f4372847329f60af42d2826c83530a7c21341a38652068c76f8673070e06a41f3832b0e0610742629305072a19220d4c1a31dbe0e1c1bd867306660ca400183bd06ce001c65d8f19015a4e9c3be8929126221dc3dd87710bda4f54380800d0966066c2e185c90a4e14bc4d18957134e06a40a9439587c20f7c07941a381ca0ccc1de831505ba068c37c83950786001c1cc80e505ba19b45668cbb1caa1da405684d506364f5c2b6892b018a3b8424143c3862a039416e81a30df20e540038acd1caa1da426a91e8874f32ec00341a3874e001c7e28dcf03461dc21d3c0e505ba19b419583e129610d1e2cd8d96866702c4003432b918e4802194c5350f4a1124003431b81ca16a4593430b940637fc51c42f7857a52b43b842bd8cea12b215dc4431c2d083610685ef13b90236336871701190a4e46788cb18b62d74757877904e7111406d4253948e06dc01e8a38841b17bc810892b125e2aec62d87bd1a6e10a4106424785fa053c40888588427073c1e783fa8423007c010832883fb159c25e856c83cb43d43d741e381e228c20f0c3bf1992419c69f418d815a29ea0c2c5cd0c9e172a0c1cdcf0661056e2a68caa826b19642798183024f0e8419140fd934e13ca02fc31109e5014e8c78029844a3cfa001c0530796014c0018a1909be24445ae8bd7123a1eec4d38eb71552256c25d87ae800703f45328b4100a62d741e580531d6e00a44f780030efa1dec0eb80fd14ca0c643a7891b123a1ef43dd83ff07f6084c42e83a3030a1ccc32f4029800628ac186831900a61dd407e8a6502360f2c53383a90052027c05492e700ea28146868135151a1c4448893a727062d745418eb718c2063478c8a610b3a524430f8590805303f4532800300a6256c524874f122224745ae8aa90f763adc632877b17ae00a402f8d4f0bea0224195405f80be1f9405b80d70302556a05bc0a1048d017e3f78601215a0b241a940298e7a14943d5400381fa2994029874f12222d746308aa3123a1eec05b8029078a256c00181d7218a0ffc1ce81268007014c07e8a650e9e24445ae83c5182a2a8c55480b70052244c5eb830300be000c3d540b781fa299402983c5178a03f453280b7073a0f144ad86230c9e1d3c488891d16ba1eec55183ff024f084c27940b7878a0bda034d5e71741014e53380fd14ca02dc4f7874f123a1eec48d87bd12222aa40eb8053143201a41868a2b077e351c91f8d0107f60ffc15d80fb02b6354432f84e7066501a607e8a65016e27bc3a7891d0f76075c0298a1900d20e641d483fb077e28aa034c0fd14ca1b3c03480fd14ca02dc4f7874f123a1eec48d87bd12262dbc0eb8053143229a44ad87710bda37ac600865f14c628ec308850b0e6a10041ff83c3077a28ac044813517a6056414e8e730302231c00681270a86156a0b8c7390d022e5a05bc0691492014c50c80fd14ca02dc36a86bd0dae1a0c33c8a3b14c228140868a5525b22e1418185ed110a30b451540b794d2014c50c80b701fa29940348a490e96244c42a81e10cc21ce439d8171233e298c2f68885185a1bf479a8a2a83c301a452480b701fa29943a5891b0f7a24743dd81e30f420794291851f0a4a1cf44888aa9023603f4532895b074e15e43f9872902120d4411a822703c229845028aed092907960ea85f504a5078e03480fd14ca29243a5891d0f76246c3de891316de02dc08d805312b621e4004830503c60f1c0c481d5230617d4a4b865f085e1e7c3e941e387f607540c4c57913261fa425840b794ce0e6467d80b682b7430c53340b780d203f4532874f00a6286453480b712361ef44898b6f073229241ce8181230628ac2a985590ab61844186851d08624a9451d85a10bae163c232800c816f01a452480fd14ca1d3c4888aa91226014c50c83990236256c0ad8431085e02242bc84f30fd22cac05b80d7013a48fa05bca3b149203f4532874f12322b944898b6f12b6154c690855b0a3a1f240ef81891c360374af393f12016281453091ed016d06262d0851d01fa29943a78911155211842c980f7247d056e5b785510ab2) (ReplayFast.packedGroup 6 0x44c0628117027604e43ad8a5902ba111466986b51d2e37720aec5ef086226d208bc5ef0c22148407b8c3b03864c6ca118117142e069c50141178af60dec45982fb1c420af2089c5210bde2fe42a940f5a2ca0d7c77b80f50ebe1d8437182008213027c00380ad004e02c422180030a420d9c3a485ef0c2e049c50e409f804e293203cc0990e0500fe9478108804f001c013844300f2027c0568117007e2524058811302c6057c3b8826918c224ac0c382dd02d225a40ae4169888602c442580ad06ce1d2445c800302d2049a0c3c84b0006198433688b905f620440b4c5210c623b520afc113004e01e404f80ad022e00fc4a480b107320eb40af816905ba19b40c8818718c106464a495e70321061e49488771256110c0018187028a440c12c8a148323168c207937c830f212c18a894901ea030c07b83cb0222158c8aa41699caa19cc25f8db90e8d057e1cc8113004e01e404f80ad022e02c40af41638226009c03c809f015a045c058876b0eda09a41cc815f98c2110c1b3874912621eec00183cb07f20bb44fd8ecf024d027e3cb8d25013e09bc3c841138e9218440af81130319057e01384430c2e000a0aec24308de107c3aa8cd2822f00fc03c89490ae202c40138443000617b43b8876b07321e5c05683cb022e1df43bd870505ea19b43a383810df9045e49887bb1256212c41f83cb0be217bc4a98a1522aa0bec5838323042603e627d87f1215901e605880270886000c08b80f90bda1dc43b583990f2e02b41e58c6112621eec03183f905da17bc50040638496000c0db87a1015a31844958c5b109615ec08281070e92209c49887bb107e17bc50a82fb1b42253403c806303ce006c20a40f9822e009c05880f904d21dac3cb80ad18c2110c3d0800306ce1d2449787bd024e061c6b99557142503e608b80b1004e110c07c815d0f2e03cc7ce85d482bb057408b802708861e8400183670e9202b4093c2fb18c204444a68d6f125624a441381ed107e21dc2e385c3014a06942098729100e067c093815282bb03e408b802708861e84058800306ce285450b8a1b16d227ec0ae8797015a088c3e2807d12a2358c494892f008e041420288770f7a138a0aec66d0162009c22180030eda3fec1fe8a130e0a23ea07cc117004e110c3d080b10e921a2407c8a15117206343cb876b0eda388c82f815d0e0a367c1be822882bb27ec36382ed2a221aa40af88e681f30bec03187970eda0e6407c4117804e110c3088f190227357c3cb809f0f2103e63d080f902262802031c689000602b40318669294d03e634487a1000618d433180f905f6044c50189c5201e12dc42488af07d647ec31287ae8227198c2f040f9804600845b240f39496295c50d81991a8227c205ed25708f5027e38e839480c73c643d080ad03b631844958abb0ff6212c62d8afb0fba218c8d3857b06de12e201fc02708860a7c00184270ed61e5c0568617004e110c001829f084e1dac3cb80ad174612cc3d2889f2b0e151428e867501624eec49488770b9a051473f93d526722dd4396803f0226167c5f4403f8b46323c2ca84690321009e013803f0e0a018c28e8535013e039473f8145000e32ec05690a30ef224a443b821f0b99018e01f80270f4a02f4079831505ba05740b486f5071e018c07c8603000d03e672a860c80c700fc3d280bd01e6058c46380ad00c60c6c07c80b1088103e63d280f3063602f405982dd03761694026806302d200fc0b188c71e3215b42148003015a009c18a86f5071e19b433087052596045c56687590eaa31b40e982d1125603e4b3b888d140638744ff4117815a0f2c0d440f3817a009c76f8673071a1c0420c80f320da41a2079c0bd1dbe0e343398701083212fc25987a5022e0c340a281fd0006018c01f87050bda183465d80ad1e32172443a8778817b009c01f83311dbe02f40c981a30ada001c0798acc834710dc1268066832b15a42b584370c19064e013803f066202f476f830d248a16a40c98006822f045c5594193959a202c079c7691cee373a05ec0bd032a065c13640bd804e00fc19880bd08321bdc836856c817b0e9c0318027007e0cc433981a30b5202f43d28701022e3b7c1c089c90c8609b42af81930762071c28280f283470184195856880c700fc01385330f4a068c031815d0661018e299859b133a018c33984350832105c44489c90b26163c2fe853d021e141c32441a38a661e9401f80270346019c1a3825d06520cc618a8d9105b90ca629987a50346019c1a3825d007e3b7c3398437097e0c341d882f113923fe4922846f001a043c584826f0c5909760598edf0ce612fc84841a38a661e942cd8027052e068c2b38b4b04ba09363a183150832516a0d1c0270a66166c07183ab052e01940d19135062a2acc30641a3804e14cc2cd80e307560a5c03287a50706068c30640e3852e0e3c1c98743062a516c559841d049900fe01f80e30702009c0d0800681c7009cac3803f052e039476f8ca506520e441c28387091e159c19892250c1e009cac38ca50cda0e1476f831b007e0a5c1c38331092211dc07285692802038c2b3922509b20ca437c8117053a32cc32181dd0a12071c0794387804e561c76f838506360ca41c8803f194a19b4aeb86f90cc2045c001829d0b3616940268007016232cc5669093121a02b42f3875904f6)) (q (ReplayFast.packedGroup 6 0x2b840918e1b18f617b4485408d8cda1b940fd81650f2e02b41ac801901e2184478d81231c3605741e98aa30bda1da44958851157604fa02ac00702ca1e5c05686e500221ffc87181fb00aa184478d80b90bf619b44cc83d31c3501566c38d148023001c2b88187026e00443d083d5003203c402a8e5113d501560c381930dc6064423e8571003203c400880030f420f543a485ef011a015424b875f01b61e5c05680c112761de4413810512523d6443b86b2811b004400186e30ae2061c09b801901e21e841ea8749032e06340468b5713e5065e2f786e307aa15c40608293041a09cc2bb41918ec617440c841938ae2061c09b801901e2004400183d50b5e47c493285ef0212233c46688d7157621dc3dd937322061c4c218836b13fd04de09b81872312004400183d50e92064c03b88cb16ba42540cb88950319064e09b9189030e0044001801901e207240cb8193112a2a620cbca4d0cd628fa0c9c13718c6303c0c3857123120d6c008800307aa1dac44a85ed015a31ec63089512a8e24ac07b8abb2b5e080209bc1870ae246241ad80110f42000c1ea801901e21e5c0568af718c23d6403e8951125624bc330844501ee212c3de807703923e6437287b280ef197432c85ef2a8d004600383d5001602b4630892f0f7a24ac62d8abb030e15c40c99189032201fcae280770a3a344c29c85410aee15ec21f844501ee2c0402780110eaa3dec0418519298900466898b0100fe14e43a2866d23121d8c0088ca10d5e270438c8c9b2a0101de03f866d2b8a4624a4887471c3613240cb80770cae242c2f68abd0ed2510cad789da80ef15c46698077088a04dc84b85ed2885065e03f84c90cda423a0c9c00b015a0f54630892f0f7a24ac62d884b157615c40c3800b015a0f5400c80f12c622eec28f8feb23063d640828926832302b41ea8571003203c43a4835906b62bdc6308303019e24ac49888271bf203fc0838abb1096316c3dd851f212e278c3d48f59243610441734187830e002c05685350ffe0f542b880b90cda1d1c6308e1b125e1ef40c885ed0bf635cc3cc862f08e10646264853520de10820c3c0030a4e00643ff83d50ae203c400393030f2e02b457b8c77125624a44968c5b10ee38846f29077127e061c23891f505b6130a0c3c003003203c463b892b18b6379449887bb1096061c33687ff0ae2438c3718c210a05061e3ff818701fe27ca0c3c0030d3622dc7298019247e03c20b4c113065e1a7c3a341638a66166c336841f0561057e049859b27690576336870501b602bc6de413b836a462441441398f2e049e00c8ed8823328f45038bef003203c43a483bf02320634377812710d221ac41f8e212a1204b455780070e0a27c41f28d5e824f0bb400c80f11f92434450d8aaf13e10466503801901e20efc17681191fb2434450d89f10dde2aba08cc01901e20c0c432825f16ba028c84a800281630064078830322fa3dbc7f294ae805b0464058802d14063ccc09393990f2e2972093c01901e20efc51c800b00060c0c4f681d7000e1e5c3b693030732285c62583fb03c221a42df88108163002c00c85330b3602c404981270922277c08981970aca183448a84d71dc6173c3399294824f024c3ec41198232296207ac59b17523f0c8c8835901ea2a7448a41198b3629d404986ef0ba103d62cd85330ad247a431b849080bb006402e402d84960064078802d01623dfc52e8399085502c62cd85330dde17445d587d902260d7caf985ce805b0064003802d00bb37a49e38a70805b092c3cb86ef1f85009e0fb83e880330064016802700ba110c08c8007016209a450e876b05f61e5c0ed80f4813f0fdc174405d804e29d40588a1d05f6046405c80030252027c00c88dd005a1d2435d8a590aba017451f818d0f2e4d1208cc0270252027c00c88dd005a18d453a807f0162000c52c8a1d0a4e046204fc019004e29aa02ec0b1004e2874013807f0006149c016801907964f5c495884b0eea3c643a482fb231e334411a882712fd00b60138129005a001c05880190c6a027c2cd853314d6282402e8a1c813f009c0168019024e293400380b106be099c3cb809e824f001c0138a4d005a006401380b10886000c29086350252237404f8199143a046617d8b9b1411027e22180030a42006401680b1004e237405688b90c2e2532016c02d010f024c003402d813e110c0018019004e237429080070162287417d85ef1dba20e44f98b7f0b46021c5f88a3e80330464199802706ce1d24003807f0ee21db450e80030bda1e5c05686170032296429381268033006400381190ee2180c302876d066600b4299859b277204e42b5813b0dc61d5c54e804f22ed04ee2cd85330ad6162c2d688bb087a105c6694139803214cc9dc859b02321dc4301802700fe0ccc2b2813b062a0a9409c858a827714cc337846f1df6382a09cc48b17850466013800700323954301876b0f2e02b4094807f000600b430b877912621eec1cc83cb07f20bb4504411785f625ba080c5ad0201044e2cd8533068e15ac21e84171111042632a81190cb100b6003801903ea024c01680f58f2e02b4013812900fe31b44958c5b000629646f289f2805b2b3400cc00702121e5c0168109013e001c3cb80190c223bac15d82d3004e04a405884430006090c3b683ad22ca03d47fd804f147e) (q (ReplayFast.packedGroup 6 0x184430a861925921e3469383bd16ea034408f886902c604bc4f141639592075c4a183fb21ea1b4a068c6110146000c29085ef140e257c21689f116924bec0ef88691576154c2a880d10192264a098c5ef003203c40b18a0713e20efc0988d5082c714842f7801901e20c0c08f88bd119e170c2e3876f029e198c406944915ca10bc2ef85ea823b00640788303000602b457b86170efa2a2c08f892a822714842f7801901e20c0c3cb80ad15ee185c7ac8b1d0efa24ac4978abb10961ef42a98b250aa227647b783610ede02dc08e840b090a27c2007c011000a02c4051801901e2000c18180410226001c0b1800e8083000c02089f082c7006407883bf0a4217bc18180c70232047c43488cf25f637ac4ff411f8cc62042089c0b1000a00440518007003203c4001874913d628dcaa383bf03ae047c0c681130f2e2f3c62541438c2e02b2089c5ed19ca221203bc0a30006006407880ad0226185c2f789eb078a075c46a80768227028c00180ad0c2e050a058c007000a044c8718163002200649818797015a2bdc05893d682c7001408985a502c6059670d8e6908c207045914163822616942998ee30afe438c76f85cf12f2001c00c80050226438c02585a500224c0c2fd87970eae000c05681d90c2e2a2c2228c611256359c4874113800a00440038163012614cc77186ef02262eacaf9807a82c7001c9818797000a058600c80ad00222bdc23893d7125624bc498884b0f7a1eec4d7870702c2117c68a4161803203c41ea86210c46255c06089ec82bb02b400c8af702b902c66b580b082bb33cc058413f866a2b62042c377118d001600c835b000a021407683b30b5203ac2ed87970276013c13882e3068a03949c78970827703ac2d4835b076603b400c80310942456c1a092bd0add02160028011010a555c984808f8f2e001a042c019000a002c00880070f2e363c3b587a10bda020c04283d514723ccc2188b052891021600280070f2e1dac2f6835b0ebe1ae46c7800b0f42004400c80f10006066412985dd129e198c0428e3f08ae11547bc830311ce0dec25c8ab8810b00143cb8d8f00321c1454b8d271d1202141f1408394963cbc661405583aa06e2002c01901e202b4008805508ba555c001861718c224ac4948d6710ee001c0908083155e1ae40928f590a5a14bc2908ed31daa254c38385df1cf62e943c58005011e270a092c9870bde198c56a412181d64e641718a3501ca54ca041c0030f4202b430b8c6104a624ac62d94830bde152c56a405580aa00443cc930880ab006457b801100aa03c4056835b02764f5c051892b125e000c3d08f191576212c3de8f5901063ccc2f78d7312a2348432c922701ee03140e485ab0279015600c80f1015a0d6c0088aaf1b1e168c3cc8af70dde04ec18180a30006185c630892910aa21dc04185ef0a42170c7ac84b30cc20a8437d87010a0e39a402a40839c0e292a02ac28700ea339c1b940118032001c00880550e0a04a4336813f0dca04841ad8d8f0f2e020c57b80ad0006185c630892910aa1bf400c80f106060a1c04c807506e64d0c1cc825a8243001c0088055027e1b940948121024a1e5c003801100aa04fc38281290cda3f2c09086e50106000c056861724ca17bc0a1cd87021104fe38281290cda3f2c06d89770d62386c18b81608247000c30b801901e21de449787bd024617bc6ab8a7e824314cc2cd8d2d2922044c478846f00f5020e62b807e80ab0044003801901e2020c02a8d8f2312323c3cb80ad154624ac494892f157621dc3de80bd18ae000c09185ef0241048e51b8e271401048630b852122063d6412a907702a2034a05ec07f149a28fc00185ef120501560418011000e1d24696805500fe000c09080bd0246063457f876d077a0e6409f8143147e01fc001801901e205244f9414393d6312c51b413f800604de2f78a4c824700446968775024502f603f80030f2e02f40564121800e015403f8003002234b4041801901e205943cb80ad1546185c49787bd00ee04240eb85ef13d501560088d2d009a0064336805506b21b94090806d0cae1d1c57b80ad26460be456b40558022001c6968083003203c462b8003024a1e5c056861724ca17bc02a41258022315c0018d2d285602b4091cced0c2e4992041c011000e024c2cd85330ffe34b404181630cda1d1c47886a70285020e00380830f2e02b400880930ffe34b403f8003017b185c13b408380221ffc696853302d22ea202acaa3125e1ef408440118e9201540c68011000e1e5c44a8a5880ab00640788011078a001c02a8a0305da255c5828265024a020c4f6835b23121ffc51c8425148e389c38281290e1a19b434684311ac6000c9c2914f017a21a44cf40bd8862214455d87b5027d020e00c80f1078a2c1409282ed04ca1dd497d8e5910d2219c4328003184e212c42a8b5d00fe27647b78aa317ae19b411287050d1a1ac440288310dc600cc51c90fb1af901560088007003203c44ab81650f2e02b402a918913da2c140468f1b0c42188c03f866d04c6020c06080ad003203c4434886510962d744ec8c6d1ea208943828463017903060eb90f50da64312046c1d718c224ac497893110961ef43dd91dd0cba43d4862850f0da501560088055148e001c0b28797015a1b9451c81fb0a22296421886d10cda195c04682530006) (ReplayFast.packedGroup 6 0x82419180c50eea0044007835d027a09f42d486e518f6028c031402d98ee24c43dd839b003624ac62d80cf020a041c1df809f0a3e00b2012c005001e285c00c80f1077e00449268749004a0634005800315a6555c50985111f4228540fa808314350096002800f142e39144a3801901e20efc008924d090631846b780cf2aae24ac494892f020a284c62d88550f7a14449718d732166197450d81f5142a17bc0d64011804a0042016c97f082900960168005001e0094003879711b62872012c01901e20e6c0128fb30082283203bc66708450106007802d0f2e236c5044025805a003c012886d0f7a001c3cb88db0c5e29643b583d50bda0e92016c02d000a00640788a1b077e281c5ff8fc8805b001c344801901e2002c0018005001e00942a3924d0f2e09443b689850732066c744917b0e0a0efc7bf8a0307b6250c29388ad0cc6047443c8d3d020a239c11a80350f9a380a012c0070022002c058401d8016000c0078005085a292c2f780f2801f0094344807f000a00b40038797001e099c377835f0b461742007c007005a01dc0028019249a03c400780250d12028c001807f00821d2400e80c70d8a28da03bc797232100b600c80f1001e009434480a3000601fc002924d015a01dc0ba861718c21c1c495892925ea21444258d6710aa19a435c81250d2a20443498ed31d5611346118842804b003c03f8005004a028c5258f07000617bc0cc814315a900960128011005a023ca15402d8016003c002801906fe29d2012c01901e20014926807f001e00b40568af7191e00940498947142627941e8808d0bea188431184c31c7a0302049c01901e20014926807f001e00b40568af7191e00943a4839b2062404c38985f91ac6000c05c8ed10cae00340cd8093125624a4498883f10aa0c9c3dd83231a6234fc1b980cd0339024e6b1801901e22a8c6308bd707ae055430080fc804b28544a98a37004a27ac1cd886d03ae02344708b070f7a40cc043c155154500b6003800b0162003e03f8571010e1a24016800f01261e6407a400f803203c4043807f0ae21a24016800e810f00140768a1b010e001403f8a13003203c429989fb000e02f47d98399022619b43a394df02021dc414180b48227001450e40bd803203c43a4886910d621944258e2116ba37fc55380bc81db01fc0028019249a03c41cd80ed010e04640898323018a0402089c01901e21d2441d8b5d15522a9c0c680070f2e50ac50441018a66166c03f8005003222ec1a3856b087a005caa18ca481db00647da80f0817b06342c1812880ff001400c924d01e201fc07680bd02020efc0898a1b1b36281a089c00501da02f4089807f02020064003811f179e45ea08fc0bd0b3e14cc03f800501da044c5d4835f162202040c782b702363f0c00c80f1077e151c0058003249a0e6c7bf89430cc6047407b8ba1088a126423090611b6e03140ef8323108220ec5728b3f101e380c1ba87090f150476331839b077e33441b8884903aa2fec43c86690a5e25ba089c08f00fd040629981010c5d02f603f800b017903b603f87751df2001a03fc005003203c40ba807f0dd2090203fc019000a03c40ba840f01da001400c80f1015a05d43748af70b3e49342c384690e36198433687270b1e405c43c80f70c22044c03f814c8227044475540ed8032001405680f115ee493405180030c2e318449887bb0936009438386630a42496205ec0070163001409c409facce291a041c0050a22285c722800b13462ad400381d70f2e4e644f2405d878a3e3a027c005003203c49cc81f512be10b452b8a3d0a22023c0568799078a318463d8285125a24bc0018e210f7a01f42f884cd0896130a01ec83d1385004600c80f1001f05d4002c00f002200f40028829027500160078011007a555c984800511ba006407880a30006013c29080070f2e3a9c056404f800a293201ec005002200f40518003026e013c002803d0022028c0018a7502520064078805d015a185c654892f0f7a02f202ec011007a028c001800f000a1e5c0cc8d8f1b4e020a027c005147d00f6007835b01da0ecc2d480eb1512013c13882e30242027c1a280e51c3623cc0ca400f8022003c058835900ba044c01e809305e500f605880050022003c01e861106b2017408980070f2e357c964876d2c7a0b8469c403d81620044007835900ba044c0028a750f2e3d74002800f01722934001803d147d044e0af807680bb003c0028011000e01740b040d18016000a058c007001e00140088bef016201742b88119005a00640788129077e034447488f51bfe28fa068c07f000600640788a0113c605244ff40b1803203c4181800500fe000c0078011025202b457b86171ada048c545815d05b208bc24888cb13c627fc2f68dea801f003c008800514d5003e00280b10006003c00381290a42004446e801901e20c0c408892b01a23a543cb8aa3015903460588003001e1484002801111ba006407883030e7e394c68740b1800a02e2007c005001e438c526400f800a282400c80f1077e00640788303000a0044567884d15ca237409486351ae90016008801901e2001405880a300060c0c00780d1149627ac1df898716be291c2cf8bd91402512cb0b40d1802202c40518003001e001400381131d2a028c00386350006044c290801901e20c0c08e82510262))))) (q (q (q (ReplayFast.packedGroup 6 0x24645728c7f1c42244c5108a1b0d7a417c4a380d110f219a429085270a5e285450b825304b611140d882611426288c2cc8e0b12021904137825f0e12143c58f9133291208944fd818329b60ef403f425f84be1162130c0af128e1e4c114425f9106221c3cf82330b8906c60688527142e28842908a15143a02bc547891b0f7a24740cd81cf0c32231c12c81b11426284412eca2302d2098212dc0d10a4e285c5108521142a14bc50e80af151e246c3de891915ca247450d86bd20be251c60f896d0e0a1c2412d8a13144605a412e825f0c3206c450882619bae39540d0425f943602bc35e8a8f12322b9460f8709183a251c242425d983e1c2412a425b84b209560e781d50f5d094e068905f015e2a3c48988790a4e285c2908a150a3a286c48d87bd12322b9435e894701ee094c2228255183909662888c490b72197a12ac34b00fd094e2cb8b23174218445098d1f13c901fe547891310f214bc290866912361ef44888aa917ee1af41a682350d8221ec03f868709e610cc0ea85f11c1901fe1a6823500fd09463648aa4849b25243228dd71ce509062938b368453144439b8059089a084c30c80550447197c10fc5f1109d0166288873705d644cc24392111892197c30c86150be20162109c51100aa1972108c74f015d018e39c8062835318740d4420d8a6623c2000c2ff0001080639d89b283fb148456e41658b320592012d587004907ee2db8608802b16dc00a40138b6e004a0b6c5b702d907de2db854483eb16dc26841ed8b6e133a0f3c5b7099505be2db816e800717a400141e18bc6000a0edc5e5000507662fd800283a717fc00141c7898e000a0e1c4c90005070626080028373344c00141b78a76000a0dac5350005005e337801708de334a031c73b00c506b635d872083531c1c44e41a78cc61a2a0d2c74304c100060008904834712dc891419d8d9a48ba01cc745007105960188164808f14840234107820e13da0ccc537168d065e00f846a832b039434841938046264a032c0652a91022e31f808a832319cc178418f8cde4d0a0c6c5331621062e2cc84a6830f1d0c67741758cda47420b4c603221d058e189818a82c3206c072415f8d9e02c20aec6cf015d053636780ce82932e240784143a49a078c0578c61073604446b78929126221543dd811906e6269c05281e90339001600283ee827b00144e3413b800a272a09cc005199504de002843a8263001419b412f800a16d2028c00500a104a600282ce824f001419c4125800a124a091c005264d04860028a9e823f0014aa6411d800a320208cc0052815044e00292e6820700149cf4101800a24ca07ec0051b3103e60028c9c81eb00141b240f3800a282a078c00512cd03be002879a81db001453940db800a0d8a067c00514f1031e002879c8183001452040bd800a16ca05cc00514b502c60028a4e815f001450f40ad800a27d2051c00514d9027e00286ea812f00143784093800a1bb2047c0051501023625a85ca811711942d0858e810f00141dc4083815e1aba03fc8790cd22b3c29786c1102501b648087891d39006600c911680c7199433382e680bb20bc36090fb1281013e56f9587053a00344a48901098a13f41aa4041862a03ba016c5df136d009614786fc803b00143ce918c80334d6c26e80a9012e4d2490292bc80230014081400f86064532005c6bf193d001e331882a800b1d24016818d003a001408d8041000d001600e8005001e00640788749005a06340058003004a0e6c1df801113da2f6c45281d710da07843de80070f2e4d1451c8e111a290076012801901e20e6c02e883f0422212c0028749005a06340058003077e49341ea924f0a4e3c5c031801d13e208d44bf401d80c6006407883bf00ba212c78b8749005a063400580030a4e00140078011249a0d7403688110d1e0074045804e80db0f547174063803203c41df805d10963c5c1128749005a063400580030a4e0f5462d8011000a49343728e2a80bb00640788749005a0634012801110d23324003879700ba01b460787d680bb1d24016818d00320094078839b0016000c002800f000e1e5c12889851d121c141df886920fe010429383f905d6215c69f81511d6a493402e893f0936198c35d887911ce26da02ec749005a063400c802501e2002c0018005001e001c3cb8251130a3a2438283bf10d241fc020852707aa0044926835d2aae4e643af801d024a1ae471f887906f6115c413897c8083003c4f68005001600443cb9399024d00b6012801901e20e6c1df8011001e0014926802d10ae21a4495837321024f5c60a8aa3050e27b43bf87050252036c1ae866d12ba02bc381402d804a0064078839b077e003c01680410c2e188402e89ed114a2c1c043405d801e004402080070eea3c6431186210c2e00b400c80f1077e212c0128005249a0e6c41f8323016e3dbc08d82850f5642b452385490fe234c4aa94041805a00940028019249a212c0788f6f073620fc1df8323042231844988b070f763ad44d380f8805b009400c80f1073620fc492820f077e212c002924d064602dc8d382110022092c00783d500ba31dc49489310f76269c020802d0a8e25bc29486651eed0106012801901e20efc1cd8c7712621eec1fc82e51992072441f8211124a212c8fd8005249a469c00d89a70f5a0f541128f6f01ee) (ReplayFast.packedGroup 6 0x453c1d781e302ce030411d856d030e074211dc7410fc603cc04b8f7f014608562ea871701050746068856d158e10a4051896117a2387a0d7c0ed260603bc06880ad035e17b46e781610ed22afc05c81d102ca26e410a8295043603d20e8c0d1015a2afc05c81d103c60efc0eb80c1009a37ac46b87bb25f60ffc07982e504360ad41488901042a386c11d936d122e11bc475423b813e575c13f42159dbe173c1a141d1861a056480d82971c32231c006829b0dfd06be076930301de034461681e3035e074429985991dc615fa0e8c0ad0172149c09e8e50835f03440f183bf026202b40eb80c10a221dc41cc83fb1896219c43688550f7a0a3a0d5ca232036375c48093512c51059e21c816683330ebc4ed418b8cc61c245a6412b835e06aa089c1d1109d043e05b80d88217186434640fd878e0b12049c91d0f76269c196406198562aa412d40138026288c0b485170b3214cc030809301fa062c08582bb021e1da4165410f807a0314047864114461664299829901da1d4c15e891313fa1cac516410b80f6453c4d4406182d21664095828d229e086c0b2818b08c2390413c833c802701840b48a230a2e16642998dd30b22004c09580e7255258f4135401381da166429985910b1e1184a008169002639a48a782190225004e2cc85330b22163c230940100c20314068803d22020af4087818d0026042c517412b80c214cc0cc828d0b224404a008049031a04ac10a823b05de09ea0ccc4610332012472042bd85fa0484b1a428d8f0a240429982ef177e0af414682ba859714cc0b482b7144603442b385690ee255f421a80c50732395401e81e705960b3c51782fd15d6023c0908dd326a21c8c5df42cf8a6605a415b85690ace10d40688a2303ce03b4165c53326e20ac4a008590857b14cc48087890f0a4e4c5df82bb816a346a15bc0671b9e1d9c2b442b18c8224045118599297609bca448182842308440f142a5886a1fd20fac4d703e90a8668c858e853b0a9c06742958e8619d433989d28387070c14a41c78cda1c640e342938cc61c1c7b241c7838e1bea0e0c1c103c1012e2cc90af26b611a46e9804b0952136c27c8516851f19742dd8374850b03bc13b427d81de1db213bc76b0eda074c72a42738a663eb2138c0ef159909b6077930284d30e643b880ce84cb25242c885d7061d094e39e86171c621de2013cac320f2009a097c547015a04bc07b9150842703c4346805109f6083c6f042118262496a0dfc1bf02dd000e0f094790005081679488a32a1a076a0e2cbc90363351405741a78b4e2f9a0aec67128d1053e1b983791336053c346414b90ee215483b814b09d1035e22a842f136901be6ce8d5880af1a6c4f6403d834e02bc068806f1426035c35c86e70e9a2444615803d142e25642228a1d0cda1c5c23f403d834e01bc50980d7015e1ae43a6891115521b9c01e846900ae1684618815d201616544a492511201057607b810f06a24c6c63e40d7943a069c0378a1301a219b438b936704221abc50b8911088a0712037ca1d015e11f40d380d10db61d4c489891b16de1ef403780c701ae1844722936d02ba2b4450a415d834e19b49ea87170a6626e40ae85ed13aa372a0aec6fd0ee24f5466b40d780de031c05786db0ea6246c3de81a70e2e19b4344894701a2362c62485ed0bde075c50a89e5014e285c50789b90b3a2fb437e8a930406037a053c6db0ea6246c3de8c49039e362c2f685110622034448e87bb122230ac48c8e210eea256422580a192f61c541658cdc80df22540d3403d807a1cf405781a70d12034410889131222246c5b78a1d18561ef4336871700de284c0538a15262617bc2a8842f0142035c9b384690dce11fa06bc5ef015e4c4c50b8e45040a0c7c8c1845b01ae1fb444340a7834e287438b866d05f21d1c0729587249901be0ae81a7015e08444898a1d0cda24743dd891b0f7a244461589191c422dbc01e82f9128e03445688511142a1d1c4dc88c301ca391434d81df042642cc13080a70d82082c1658736807b03440578a8f1226244461588770c2a01bc39e82f9034e251c50e866d0baa12cc2e185cd0be217bc05584f3142a200c3a3815311860c2401e845112b1069e057894701a2286c35e8a8f1226246443b8ae50362099450981a70e12185458f8c1f03d6094c2758453007a2842133c1cf0ca6194434685c3112e101a0d3c1a7036202bc547891d0f7624645728e21122621dc50d86bd20be251c068826703aa13ec2c28861039e075439e868d09461f8439b83a30ca619441b64267943a06c417c80af151e24743dd891316de28844a380d107fe10041de8369073228440448ebb0be206043b88e571b9e28520d3c1b1015e2a3c48c8ae512262fdc50d86bd128e0bac398873500aa2c7c60f82670c7220541838485080a069a133c0af151e246c3de80d10c321972132c0af151e24743dd891b0f7a246463f8e2114361af44a380d104521c14384870b04c2184430c87950c020ef4398820a84c314446248311039e1eba12dc61308f1017e38587090c021cbc02f40cb951e246c3de891915ca1af498985ef18de10bc0f8845904be220406584f284a7111450e80af151e246c3de8a211436034427084571bae285c1298a150bde1dba129c1690b323954705826f034106c650e80af151e246c3de89111552)) (q (ReplayFast.packedGroup 6 0x1d4c48e87bb07f60fe41d480551222246457283af039e015c7c382eb01a2445c3a9891118561a6c3098527123a1eec554891915ca244c5fb80eb055a017408e87e30f6e2a8478b81050aea105202ec4292196061c37985d5012a3b0a02bc0d10c26252c5128575014d015615c911714b2059c0928753123a1eec1fd89111856034434d81d5039e28bc068852702ce04943a9891118562aa43db830300c62a52018c50d0c2a1972014c3f907f6072c08940158026453c1d48399010609b4068801502d200c43a78911123624745548c2b17e61eec3ee83fb03ae073c0ea89ed00ae018c3678af30a4e0d2454a401580260ea41368083073200540148dfd024a1d4c48d8bf30fba24743dd87bd01a2075c20083c9077e28946f58c490c2a087a014c1250ea6246c5f987dd123a1eec4888aa912322b9463f83f907f63e1c17581d7039e075402a921113d2279c3d6818b090e3c5c4f884450051005e0f4805c802b09b40688013229e0ea41cc8083002e05a400a8031951e244461583bf00f5005600a874e802f0e6415c81250ea6005648e87bb0fae0fea001c1b5000615a2009c083002e004c00a80eb0b4e00c41a180a9041209b406887710bda373c30180e1043215ac5638429086a0204045818d03ce52ea040c12101a21d4c489891110ee2aa46158081295e1a6c07b80c3028a310a040c12100b619845a9404b8a2e13d438e86fe802b004c3b89303050618140ee86031b9e07642f680170106012c10d81370e860be470d8165080600541368115010a1bf437d828705560a44262841d068a003407a819b198a023c3a989131222246c42a8aa918562fcc3de89af0fba1dbc03d8d47077e48fc24280a506f101ee4f38de5145101d633180748097004c3b882830c06373c0ec801701060c64062856100f619cc13695dd0096016c0408165137102060478b410ea62aa448d8bf30fba26bc796807f8cc60c0c03ac3bf00fd016e1868159118e49da025c6730e2e118c6d286fd0d6e1b9c04c4013802e020c00980eb0b4e00c40738d5d04121dc4070805b0ad610a40908b528027004c02580d1002e020c04087711b9e180c13581371c3610d403a864b0fea111404781650ea62444615827e80eb01d406840818e8a058407240138096005c3b88dcf0c06038404080bd00264c0a05ec04b0ee2038430180c5002e020c040808f20190206068869f29221d1c03d830d054a01d60f684ff0a02598a025c0170106012c01880a91aba01d43b881d9010229dc5a28b9881030ef47378af68097005c02587711b9e038404085990ad610d470d813681031dc402581d90bda020c135874f15ee244448d8b5d0f7a2e6405e8abf13f1012e040877103b2159400b80830022012c04790dd1ce9012e2cc853308d2012c34f86e7054102f60e889dc8103020c3a7877112222d740ec81af002100d60e88654800706d400182050acd005e04187710bda07646e78603002e09b4092808101d6066411d80970ea6244448d8aa90f7a00d43a1830d042a05ba01ac0830ee209b409280171b9e180c040823b0ea6246c3de8911155203ac0cc80e103b217b4563816f0ee2373c0408d5d05560824070826d002e2b1c04181250c0608ec3a9891b0f7a244455489191c42244c43b80eb0332046c141860503b217b40ac8ebb20360194463800d077a05140b692770dfe138404d866109662d4c01180bd069a00d415f86130c321eac18540bd8e7a172a040c1090ee2020c13681250ea6246c5f987dd0f7a2444554891918fe2ed4710860503ba013400b8dcf05064c0c07081d90bda09ac09b874305f2386c00a80bd025a027c0998081049204fc45a80f5068a08241558baf0dfa1c141149226827f244455482a90dfa021407b834f1bfa09ec91f8a2482671d0c65188c729564c5a096ce1b0e861c5c23786fd0522069205ec0bd022a15ac0428a928213020c3b881250ea624645728e21009a005c141856100f619cc08489b9027e08341978445083a11bc37d809f0e0a0b44701812c802f1dc407086031b9e17b4041827901d6066404b813326b6167421e8417002e163c308849d02d504ce3b8825704f203ac6e78199012e180c28d812501c218140ec85ed01061d4c48989191222246c43b8e21155230ac3de81f502de52440998743051a334a099d49101d604cc8ad416fa95e34d491341338e8e48943378133018605140df816f037a1e543828c43061507d60328a8518b2375c1f087870f1205b40fa8509051b111413fc95914b109ee48d87bd1bd509e63b88083024a1d4c48d87bd0bda501a084c0830ee204943a9891b0f7a07642f681090c26193209bc343043204da135c6031b9e058c10d425781061dc412b81d884b712146bc4257824a00443a98b4f122104de09b834284370c341da8137843604da0e8c6130c2e297a0d7d15f14b1059e07581668017198c709844f00162ad42f88e3f0592073c38487ae82c30d0c19f821701e9020e076930301e203bc06881af01d607442f68dcf0c0605843b48a3501e6048417680830062169c6ae8ac70ad6082415580a3086a198c354822f0e0a1c2c38482570dfe2ed40f3886b09fe4c841de899e810703cc06880c1012e08ec05c8e1311f6028c382866d0106175211dd35b0b3a432c21e8417297614f20e8c0eb141e02e43b883990752) (q (ReplayFast.packedGroup 6 0x12c5f5891d0f76246c3de8911155224645728bfb007e15c401e80d100aa27a451e86630bbe029c042c6190c2a024a02ac1250e9a244c5fb8beb01a21d3448d87bd12322b9417d80550cc6062c2ef825504b22a5202ac74d123a1eec48d87bd054627c430c861503ae37ac87a85f11d4501462f881e4809700fc001804b158e1c5c18a8adf08de25dc0c78097047e240429e859d122d012e0098003007a049401f804b0b3a02143088a3f0e9a0bec48d87bd123231fc2888d8b189217b45078273018a10a480e95e8809728fc09281490e9a246c3de891115522464710916b0a22034430886190c2a012c3ca87050e6e1f5c111404b877a375c46c8cd0807f014409e8003017200fc009803d01a20254051808f01da0bec0258527115e15dc22a86251e3e239c424866301e211f42a3897d23f60fac0828107077a03f4016820f10fa1c142198be10341012e001803f00a202e404a80ed0146023c09e8013007a0bec33180d10a4e03c402589591c7e22dc62d870b0e12394c46791fb01521a342f884fa8097004c01e8acd0cc603c4068844508ae028405685a71f7e01546ca80f31b9e181430187690412012414b804b056a12bc25482750aca45da050c5271aaa34a407f85f1116e13cc72987ce812b02540764051807e000c009803d00a2028452c809514ae3ccc05e40a78152075c053865d183e1ccc16340bd92ae11f4068854701671b3c3a7891312361ef44888aa910ee0bec1f588790cd202a42f885bd0b7e15e44e1887f041e10cc5a940a98cb21dbc12a40a785f6075c464865d026a1eb427282d6812b025419d8ac680bf1d3c4888c2b123a1eec48d87bd00be04ac0e78c4c814b014c53540a18026000c01e874f1226034448d87bd0102149c89386cf122230ac34d87b715520bec54a866523f60b9a04ac7170cda3cfc66280e880a3004c01f8003007a034430886130c3218544ab847d01a2014452b8f3301271b3c3a7891915ca244c17d8669152a14bc12f825a80a32964563936d00a20c5203ec3a109e5014615284c51bad00fe0018013007a0344092803f01e2030405c813d00160144051400b8a4e14440054051827a034405c852701e20bec03e88cf11ae212c62d881122561eec8fd8f1f0aee42cc082844b0f621b0402880fd1d3e082a03ec2fb0d12034428880f10eea151c69a907d0cba17b40e781d701da2b1c18a84030126112c03e884d1096388443480a08127149c2888ead0faa22cc63f867d090101f617d80d10a4e11142258f3f044a463c68280fd07e204143d88bb3022d014e8fd810500be00b201fc013000604943a68913007e2fdc01e805317d601f2041c0d10482029a03ec74d12361ef44888aa912322b9403e8a3914ae312417d818b07d6095203ec0d10a4e0bec54a8663014e28f2029c003002604943a68913007e246c3de89191c4221dc5fd8367007a03442a3814900a601f451c8d151b161444624811b05f60f241e380010be20fc41f9826109e615e4575873709da200c40e819f0b9901f602981490d121d3448d87bd122230ac554891301a2149c095808100fa2b1c17c806310f102060ea85f118e5014e0a4874d122230ac554854700a628e46c590c30125014e34480d112b21114029807d8292029c51f403f8026000c092874d12361ef448c8c7f1c42244c48e8367007a034430986190c2a255c51c803f1e66295c11484a30e1620c431c828b05f619a443c852f103a121410787de807f03443098611024a00fc1de936d14b100fe3a689111552463c1128a5926da19b416e8f3f08da375a001c01104e2004c2a38003036a14cc851820701e202bc0f180b918c20f141cd82fd11c224ac4948f61107e21540a58665002b34fc0a88116800709c4009854700fa02042b8803f002a02042cc801300fa02bc13881e307360f140ec8569018a000c30881c48007076485784350b3215a4001816903b60514059872521fa1522040c01300fa02bc13881e307360f1417e80f1002a151c09e80b918c23e3c4958929015a20fc42a811901023d840a581510cca045a040c5a7002602bc0f1839b03b215a406281b080fb2d1484a8aef002a01f40ec85990ad209c400981db27ca175c835407d8e9e24445ae909500261d3c489827112222d7442a81d918c2184472294d703b60f14ad3405d83020c8200ac01100ba005429980b9002602bc06080e503be06d4078811f182a254403e81051262111c3dd8729134e15e202ec207002b0044138805d002a020c2a380130ae200fe30b81e3078a02bc1cd8c6101022384495892912620444425814b0f7602740878eb5007d020e2468015802601740ec80150c2209c49268af7010602bc0f1839b18c22c1c49580ad107e3a6450740858b1e1644237815d2bcd020e02e801303b22bbc00ac01503b607842ce906b219604e2040c1b1169e20ea03dc6730c4d017600881030bda076424680c1027a362202ac1a725d9005e86592250e0100560da90cd03c1004e0418013229e180c00a816704da049488b875312322b9448883a9002e01541df8a2880ab0efc02b40178106004c1cc83a9229e180c00a826d02ce049488b8753123a1eec4888aa9122621545fb80d107f20fec02a8957147228a458281d51e2e3a7c1ba837309e6054400b405580260e64041914f0c0600540b3826d024a) (ReplayFast.packedGroup 6 0x263c4a681050095004e500949b10a5003e336830d0752386462a8949053e2a32005c34d10f200ec5de824b012d000e00a80410146004c001803d0016078c1cd80d10a8e0efc04780ed001e02e429994df007e212443388e7247e229401c80f7015a2e842ce8a4508e900fe0f183bf0cc60e6c17e80f117f6215443c83210232083c01f400f8146078c17e804d077e198c1cd80f10a4e488c09d89a110f2003c1238865107608d44738107020a269c1918c1f01b21f9c25140418006002c00a801300822124433805301da199c33281e3007a0e6c02a868901e2537c7d9923f1a8e0f64082809b017214cc1db4055878243ba029c0150026000c01e800b03c60104433884907360bf406883bf1f6622941fc89a705d603b438b866d29be014c038883a80a702b4079868905fa151c1918321018a083c029810d00a9014e05c85271342043c11c881f0fd5010642a8013000600f400a800b03c60e6c17e83bf06e60a1c0ff80ec807f14b441e401b85fa207441e8833073e15e200bc2290e16010200ac00b0026493400d8003007a03442a3803f002e537c047874d12262464488891b123a2fdc5fd885515ca2aa43de87bb17d6005443c852f0a5a015c0688053145900563318665145a126c1df839b0236269c00a405387d600e40208a24807314cc06881690b32288c01c81e703060ac4a5d859124d2003201cca2301a205a40f385990a6619d43a3820300721c0c22281b2808314440c58050807f002c009924d0036000c01e80d10e9e052448989191222246c5fd885515ca1ef404780410736331c01f820f0a4e207452b8833009a0efc87f403f8e9e244c5fd814912222464572891b0f7a023c020839b06460344615803f10f224f4799404198562aa40688a29145a184c029869a8037005c009800b0006537c020851d158e0edc05d80b501a214b4293852f249a1a2401e85470d9e2a3c4898911123624745fd885515521ef43dd8b3d00362ce402a806900af0e6c6638aeb041e207436088330fca0b0c2e085bf1ab643ca00dcb3d14520e6c66389371a8e083c00d4041802e004c005800329be19b401e80410a6626e41db809b01762ce4092924d00ad01a6512803113cd015658b8981141d00c628881d721ea00c402a40578e9a244c5fd8b3d10f220d44898bfb167a01f48dd404b8cca0f62020c0170026002c00194df249a00f43a7891118560104336871701a203944618959088a186a020c3b7013600fe3a7891310f2199489386cf10aa052406887a7106e00fc1cd883d058500fe3a7891310f219940a491270f46202441a8bfb12361ef44888c2b15522464572887701a228a402b861312b202048fd847d026a38040a981848037006c1ec40178026002c001803d01a2151c3a7924d002e14b4297891317f62cf448e87bb145e0ae41cd89a7114a045a00bc74f12262fec59e891d0f76215443c8665145e0ae41cd89a7114a0052005c013000600f406880170e82147429980e5007e002c07880b9027a162404780a30cc60a7c0ef80411b7e38fa020c2fb009a115c083869b115e22dc62d8bfb1ca6233c3e782550269002e001801711861d3c4888c2b01a22564009801701ca00fc00187410a3a002c46185330e9e244c5fb804100d2023c5f5803d01a21d3c0ef891915ca24445548c2b0d36184c22291fb020a2b8c02594cc80d3058c12282f68097169c0b1804917461dc427a8e911ca9010614f8b8e807f03b400b80e50e82000c06888c30e9e24446158959088a00fc35c808f1522048201fc0170a66004c3a789111856230c00180d10a3a039434d87b712361ef4554891915ca002c01e803f0c26029201fc0d1007a1d3c4888c2b12b2111434d87b70c26246c3de8919176a11f401f811b0b4e010450480810835010602486e705aa35a201fcc2b2995002e00b80e50a661d0400180d1024a00fc02580f1017204f4060800b01461c5c02090e51605012e00b80e5007e000c092851d0e820344461874d122230ac4ac844500821d344888c2b01a21a6c3db89590c262aa40418a3d00be11e458f40419e7e1c5c11e80970d5d00fe0768003024a1d344888c2b002e230c06886130d361edc0418a3e802f000c01f8041000600fc04987a500d6005c2ce804b00d230e420b863f137d01a62ce80690b1e09bc549405184aa197c32e85f100a101362ef8ae707d5012e2ce8acd0f4a09cc0ca899d1b9e1da40c88dd701c5005e001803f012601ac04f80170f4a03040928013007a034402680ad01b6028c02588cf184e0254079822f05da3f8204ac2d12596088414082492bf20b7c0d0404b83ae14440788deb009600c42f684fb00aa09a407e823705d62482035cac70e2e0c5456f8977031e025c11f806b02ad024e00b80ec80d716740358723047e063c0ae946901be065415781ba80ab012c32e805189f6042a00bc003007e005c020c1690b32288c72a8dd700a22b3412e87a50f0a231c2c78461008101460b48e551446166406882b703da06ac18a843508c20ec2025c5f12339005e025803f0006034402a801700a228fa00bc59d0ae22b343d2815b1b9e18143018769052e038c00b8dd703220652028c1250e9a244c5fb8beb123a1eec48d87bd12322b9463f8e210a2229ac114818b0e16098412a861900a2197a02ac003024a004c3a6891317ee)))) (q (q (ReplayFast.packedGroup 6 0x34400180b10bde148409e8d5501e2009c00380f302420084051822f01ae00bc051822f0bde1484078804d0152233c55d8c270aa21a14429402f860e0c1436087bf00a6011403740218046001c079800f00560bb40688003016202e42f7813d0a4203c438b802103c604c41df85d310d222f4467802f199e310c69987ad02a213cc11588351a7900860078023004e03040688003016217bc29080b9027a355405683a9061a314c028815903ee093c023846301b9001e01180b9001e034400180b10bde148409e8d55015a03c401080a3005600b40f18131077e001a016c357001e034400183a9061a05643b893f1067a231c16681fb042e01ec06e4021804602e400780d1000602c42f78521027a35540568027018201241ab86e724ba00ac38b866d02ea3314231802100a24a5a015c02301d9009e011800f01a2000c058866b0171008e011800f004e000c016804b0e9e244c48d87bd001e03440f8852116de15443b7867d0a422dbc2a8842f0aa62c9443b8879060600ac4038899033e0232025c31901a2254c0af8a270e960efc18189131232244448d807510aa388463f8aa918561ef45258d470ede1c5c33682251e7e1ac42228959148e00e465b92eb146e0a1c02c8eb9029d00b6011800f004e034400185ef063203444a9815f144e1d2c1df830312262464488807510aa31fc5548c2b1496351c38b866d044a3cfc358844512b2291c01c8cb725d6551c51b851d050e12041568379081220f2011c02d001e009c068852109de38241d4830d02b2231c02a8d2500da012c9528795011e00341de874b18de244c48c89111236008c2178b6f15ca2aa43de855303e20c342708d2500da02dc02b8663090a1a5c1a9824d1805015e1868d2500da28f4232824d1c32022c14d89f10a12075c6974055805a003c01380d10a4213bc704830d07521d3c489891112362dbc61587bd0aa60314127833f00aa023c2908551085e2c946158e090cfa015c02d876f01960acc5ac405b9856256469980610e5e2c7a02bc5211c12295c3b7861312b2234c0294055801e0ea41868159118e03443368051147205fc08040518752003c186815901a2000c3368ac704c6016c0fb821c805b0ea40078027061a05643ba800309de014457c802c80a3000c007802702be1d2c48d87bd01a213bc3b7891d0f762464572895307520c340ac88c71a4a01b43ca83bd0096292c2ef80a90c32180427980510e6a466a025c3a9061a0934563402d82be1d2c48d87bd122230ac48c8ae512a60344523861305b6256434d9443088a04140238a4b00be00b2023c0d1158e0b4c1318f3f03ee090a013c00f01a21b3c3a58913007e148401385ef0a9d009e00780d10d9e1d2c4898b6f007e2c94290891b0f7a21dc51782a70bde0ea418680c518de1dbc127842f004e05142e584b5113200ac8cf403f8006293201ac30300aa3ecc1ba815107b100be0ea839d07f500ae39e802b005d008670d80dd0681005617d8f56801f008400780a3002a000c05880f1002200d402385ef0a421de4149892b1252094c0558abb1ace06b443b8c19121e155c2e181eb007e05dc2068972808f00d401080ef0022015c1428070806b00d400780210146005400180b1009603bc00886110c2e18843118057036e02bc02381e300d6395413e406b83a60702023c663078a2a8c17e839b125624a4408883f1ace2154291852518320dcc1608212806b008400780a30cc6023c00a8003016203c40778011017204f428f854b1c7e015c22a8457015e46bc0d4884b1125003e023806b12562aec010800f015e1a2400a8003016203c400880770bde14845689147006a0304056810d131e03ca03bc0470042003c0778277002201c60f183c50285011e01080110c2e011c03589310f7624a442a892b107e003c0578003016203bc13b89a703c60bf41cd8d3f03620c841b980cd2c4901ae0108015002201ac08f878080d70054008877b008f0084008861701de0f1413b81e2801f1a2400a8021000602c4078804b01de00443b580570bda148430b806b125221dc8818035001e078c03b8210806b02c42908617125221dc2e1910312562aec568892f0f7a316c49680f10172011c0f880351d5e19642a8876f203e213c70082671d3620441e681ee80d7008400880ef0096015c30b9021195202e400781e2802b008407780110e0a1c1c387806b00e201f4495892910ee047c55d801100960084051866d015e000c0588015010617bc2908ad10b86030425984690072331403c4083804203bc00882770285005642580b90a3e44ac00a407d802203bc010807118c20042038c0af0e1a185c3bb827703c60e6c0aa8bb880d7012c01080110e0e028c3368705000602c4077876b00ae17b4290861700e214fc4944021968a00440358c6c803f008c00f80212416251a038d09500ad01ae3a7891d0f760044077870f0e1a0f2c84a80570e620ffc12a80698292251a025c04b01d9014e8c184f280972d140298b830022206475b8e490d1a20c40778bfb10aa51c4517804b1732287402bc76d0ed6074c8a7405381de00440018b93149a28743a7891116ba244c4b186cf16de392475b8819064e1a343d787cb28f5012e17e839b21fe331a020c5210be650fa01fc62b09d6170a01dc0e9007311a474340158a3e03c408f8cd1231e) (ReplayFast.packedGroup 6 0x375c0a08e7e801f003c0064047805206d43a3400193320002022c047031100e6a488000806b039c000403381ba0002017c047011100b61a2800080530c34000401986ae0002005c0190001001e00580d1000e00ac0258689060600dc54789131222247442a8aa90f7600a400b852711fe0ab4332802d008a48fc01780348053012c005800d005250aa017c105073a034a005c03900361b6c00880070056012c3a68913122221545ae8aa907ae00bc1818c6115463e5c7b783dd17ae1c142d880730c72202441088370066002c2e0881d03d20de2019c303006607a41444039951e24445548b5d0022001c025800d15463e5c3828225007231dc00b404b808e012c0038021005601fc068404b804200440178b60808f0c64000403b805200ea000c001006100ee88e8d251bae09bc01d400380060a72022c0032a810076001801c8087000c094404180062bc201fc00303f900f60018ab08077000c091403780060532018c003019d00be0019472805b000c6a6402b800625aa014c003018d009e00189f68047000c5284021800629ba00dc0031485005e0018a5c802b000c5064007800628ca000c003002e29bc00b8027007a001c35e874d12262fdc5f5800101a217c435e874d1226246c3de891915ca21dc5fd866305f6177c01188790cd2083c297881d0f3e2264010801b15d605e40be8014803717c40bd8177002b196c84489c280031af43a6891317ee2fac48c8ae501a2151c00a86bd0e9a244c17e86690cc621e45fb891b0f7a2464572885517f615e427d801b10fe083c11980010d0e10cc0c58259039a1a3200ac66301a20bec2ef887905f6198c2bc8585103a20dc1078014804f000c00b94f880470bec02e8c34803f000c13183e10039005e3678a8f12262fdc5fd801f002600f40068003151e24446158913002e031ca1540178006175425980d114ba005c293867f1e85005e001887717ee1b3c52e85270c26256489385c30b9a17c480f84f3106a42ec3604013800629f4001896b151e244448e8b5d0f7620647248eb70c022bc410587310ef5003e0e38908801b000c53a40078006033c0018a51000e00f400180d10a42053400640078006001c4b5814d14fa1d34489891117f62d745548e4915e20bec1168bd71a621eba003c0031441001602786fc8007001c009800f01a2000c002803d014602c42f7852101e20bec0268017004623340f8876f0f5d008e058852105f6005c026866301e22dbc0d18ac50aa20e6c27981930ffa20bc00ac235051607ca009c00f000e000c002803d0162004c3fc8849115e233447b80d1016217bc29082fb002e005435c81250242008c07c810d0e3602b409786111aa1008e29085ef05f6005c0f880f1017204f46a48d330aee02b42858445009212ac21480632891005e06a83a12245005606880b10bde1dbc0f8801505f61a24078877501da1c5c013897b09e603043008039078e31e200ac0d1016217bc3b781f101e202e409e9097088a03b479f822509e619dc8c7401381a217bc2908b6f00822b44562855101821ff417d81930cce03b438b866d0dfa0a1c0f98225044e1ac437380f2801b1d3c4898b6f00822fdc0099127152a0c040c9831c800f00140078003004600f40688069000e0034047874f12361ef448c8ae518fe3884489898714960bec00b88790166149c04240078e9e24743dd891b0f7a244c43b8bfb17ee2444034803d01a21c5c33680070a42057c00a81d50be2269c0488658802b14b429785210e7a1ce400a876f155213cc36087cf0002083c07d8028802b14b429087390b7216fc2de89c30af20004107887f006202fa003c03d002a001a014c6fd0ede0a1c30082310fb5009e75c8714802b0054009c73b0e9e244c5fd91270cca065c192867b02e1001e034815f007a0bec344874f123a1eec4888aa9122621540688879224e19940098007144d004e068803d0e9e24445548c2b12361ef40138a470e2e24645da8adf0026551c01481d50be2197a009c2630072089400940298e9e24445548c2b12361ef44898bfb004e291c48e87bb123231fcaa38a3709e615e401888350f8600a404e8d052b0e08940c7809a80530bec80e8c3500861a042444027a3f602040314023801e034401f8005007a003617d874f1226148443c86670cca065c989400787360efc01a8d46800b003c0688003004602c42f780070ae2148407880270146198c047800d03c604c41df880d173a51244088879101e021c57280c1085e21a446788af1142177c0f8876f0aa6171434680c5005e221c4cd800508b2072491c8c1e801b009c007802b0046028c0688003016217bc003852101e20ea41868159118e349403692a50f2a00341de802901e600b40608037049a022a01bc0f3015a03d497d833f192a21a2016c6630bde2b44423819c8053003c015830d0752056400388c71a4a01b4952800d09c21e541de83670046034400180b10bde03c418c802d015a075c01b80c1132a119401d894905ba165c14d8c8928021424032850b0a26197c03388d702e61eec044802880770ea46d782170aa900be07880ad0192121469e40278046003c00180b1000e00ac38b866d004e00bc01d8096805f19b40a386b10e8e026497540278cda1c5c125911901a217bc0608127024a3212010c6150215001e01180b9001e)) (q (ReplayFast.packedGroup 3 0x3c00c874d12262dbc003800d004a001400480210cda012c00f87170baa008c00e803f0dfa4394062837d1a9600b2004c00f002e149c3a6891118562464572802b0cc6177c128880f00360c141838035004618a43e68200800b1d340078025000e003400486610cc6008438b80050ba90026006874d001e009400380290016008c290891310ee2dbc488802b023600244078305008a17cca4b8553007a191c2d08611009100964888b5d212a0042007c74d12222d7400380d1002201040068b610ef60084382866d0052003c0e19587004a498c0dc80330185012e014866d0e2e07e2024c01900920994ac3871d118e) (q (ReplayFast.packedGroup 2 0x40208017257e002a004c009151e2444615800d01a2001401380070076003a004c0090041003e6f28016801719b402340018cda14cc01c8000800b00dc002400980822d840084005800a00543a6891d0f762464572800d00120ef4020801d0042198c0218d7480130bb4015800706ce3e1c8cd802e800b) (ReplayFast.packedGroup 1 0xc401b800d000a009c00080230e96246c3de89111856004c06880070076000c2f7831f002d000600380090002012c0064001801a004400480070052))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460609 : (runProg 6 (evenMask 217) (s2460609,get4 s2460609 0) p2460609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h50 h54 h56 h58 h59 h61 h64 h91 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u56 (R u54 (R u50 Z2754 50) 54) 56)
  have u62 := (R u56 (R u54 (R u50 Z2764 50) 54) 56)
  have u38 := (R u56 (R u54 (R u50 Z2765 50) 54) 56)
  have u22 := (R u56 (R u54 (R u50 Z2766 50) 54) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460609 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z4037,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2365⟩,⟨⟨(R u71 Z311 71),Z3642,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1001,(R Z1820 u44 44),(R u50 Z2551 50)⟩,⟨⟨(R u27 Z486 27),Z3832,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1226 57),(R u71 Z2000 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3946,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,Z2197,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3505,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z896 u114 114),(R Z4061 u62 62),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1682 65),(R u48 Z2390 48)⟩,⟨⟨(R u1 Z376 1),Z3707,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1051 u69 69),Z1841,Z2624⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3868,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2070 57),Z2849⟩,⟨⟨(R u7 Z694 7),(R Z3970 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1493 32),Z2258,Z3318⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨Z937,Z4110,Z937,Z937⟩,(R Z1744 u114 114),Z2427⟩,⟨⟨(R u65 Z412 65),Z3749,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1122 7),Z1886,(R u50 Z2651 50)⟩,⟨⟨Z578,Z3904,Z578,Z578⟩,(R Z1319 u122 122),(R u121 Z2107 121),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z729 71),Z3992,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1536 32),Z2289,Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3603,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4134,Z981,Z981⟩,Z1774,Z2488⟩,⟨⟨Z453,Z3782,Z453,Z453⟩,(R u71 Z1156 71),Z1958,Z2667⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,(R (R Z1423 u91 91) u96 96),Z2156,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4014,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2320,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,(R Z4043 u53 53),Z845,Z845⟩,(R u1 Z1649 1),(R Z2377 u112 112)⟩,⟨⟨Z315,Z3652,Z315,Z315⟩,(R (R (R Z1027 u5 5) u22 22) u53 53),(R Z1825 u44 44),Z2594⟩,⟨⟨Z496,Z3839,Z496,Z496⟩,(R u57 Z1234 57),Z2005,(R u56 Z2812 56)⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2207,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3512,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z4080,Z902,Z902⟩,Z1693,Z2395⟩,⟨⟨(R u1 Z383 1),Z3713,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1086 70),Z1847,Z2632⟩,⟨⟨Z555,Z3882,Z555,Z555⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2078 57),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z701 7),(R Z3976 u62 62),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1514,Z2265,Z3322⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,⟨(R Z950 u91 91),Z4114,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1749,(R Z2432 u112 112)⟩,⟨⟨Z425,Z3757,Z425,Z425⟩,(R u7 Z1129 7),Z1895,Z2655⟩,⟨⟨Z586,Z3908,Z586,Z586⟩,(R u27 Z1336 27),Z2122,Z3052⟩,⟨⟨Z739,Z3996,Z739,Z739⟩,(R u32 (R u27 Z1540 27) 32),(R Z2300 u61 61),Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3616,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z4139,Z987,Z987⟩,Z1780,(R u57 Z2502 57)⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u56 Z1170 56),(R u7 Z1968 7),Z2693⟩,⟨⟨Z625,Z3934,Z625,Z625⟩,Z1429,(R Z2166 u122 122),Z3200⟩,⟨⟨(R u1 Z804 1),Z4020,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1584 u96 96),(R Z2327 u125 125),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3486,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z860 50),Z4049,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3658,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1034,Z1830,Z2613⟩,⟨⟨Z513,Z3858,Z513,Z513⟩,(R u121 Z1252 121),(R u56 (R u48 Z2028 48) 56),Z2823⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),(R Z2219 u123 123),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3519,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z909 27),Z4087,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u50 Z1707 50),Z2401⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),Z1851,(R Z2642 u123 123)⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,Z1300,Z2086,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨Z709,Z3980,Z709,Z709⟩,Z1526,(R Z2272 u112 112),Z3328⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3579,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z955,(R Z4121 u62 62),Z955,Z955⟩,Z1757,(R u48 Z2444 48)⟩,⟨⟨Z434,Z3761,Z434,Z434⟩,(R u71 Z1142 71),(R Z1903 u69 69),(R u56 (R u50 Z2659 50) 56)⟩,⟨⟨Z599,Z3916,Z599,Z599⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u32 Z751 32),Z4004,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u27 Z1545 27),Z2304,Z3380⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3620,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z4157,Z993,Z993⟩,Z1789,(R u121 Z2529 121)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R Z1210 u96 96),(R u7 Z1977 7),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨(R Z631 u69 69),Z3938,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1449,Z2170,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4026,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1590 32),(R u48 Z2333 48),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4054,Z876,Z876⟩,(R u65 Z1673 65),(R u48 Z2386 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1041,Z1835,(R Z2619 u59 59)⟩,⟨⟨(R Z526 u91 91),Z3862,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1269,(R (R Z2062 u112 112) u120 120),Z2844⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2251,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3540,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z4103,Z921,Z921⟩,Z1730,Z2421⟩,⟨⟨(R u65 Z405 65),Z3733,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),Z1880,Z2647⟩,⟨⟨Z574,Z3900,Z574,Z574⟩,Z1309,(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z721 71),Z3984,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1531 u96 96),Z2277,Z3337⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3594,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u28 28),(R Z4127 u53 53),(R Z975 u28 28),(R Z975 u28 28)⟩,Z1768,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z443,Z3775,Z443,Z443⟩,(R u71 Z1150 71),(R u70 Z1944 70),(R u50 Z2663 50)⟩,⟨⟨Z609,Z3920,Z609,Z609⟩,Z1416,(R (R Z2143 u44 44) u58 58),Z3097⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4010,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1550,Z2311,Z3386⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3629,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z997,(R Z4165 u62 62),Z997,Z997⟩,Z1797,(R u54 (R u50 Z2542 50) 54)⟩,⟨⟨(R u27 Z477 27),Z3828,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1216,(R u71 Z1993 71),Z2745⟩,⟨⟨(R u6 Z641 6),Z3942,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),(R Z2192 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4031,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2360,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z4038,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1640,Z2372⟩,⟨⟨(R u71 Z312 71),Z3644,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1002,(R Z1821 u44 44),(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3947,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,Z2198,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3508,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u114 114),Z4062,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1684 65),(R u48 Z2392 48)⟩,⟨⟨(R u1 Z377 1),Z3708,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1053 u69 69),Z1844,Z2626⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3875,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2072 57),Z2850⟩,⟨⟨(R u7 Z695 7),Z3973,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1506 u22 22) u62 62),Z2259,Z3319⟩⟩,⟨⟨⟨Z162,Z3569,Z162,Z162⟩,⟨(R Z945 u91 91),(R Z4111 u62 62),(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1745 u114 114),(R Z2429 u112 112)⟩,⟨⟨Z417,Z3752,Z417,Z417⟩,(R u7 Z1124 7),Z1889,(R u56 Z2652 56)⟩,⟨⟨Z579,Z3905,Z579,Z579⟩,(R Z1320 u122 122),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z730 71),Z3993,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1537 32),(R Z2297 u61 61),Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,(R Z4135 u53 53),Z982,Z982⟩,Z1775,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z454,Z3783,Z454,Z454⟩,Z1158,(R u7 Z1962 7),Z2681⟩,⟨⟨Z618,(R Z3929 u53 53),Z618,Z618⟩,(R (R Z1424 u91 91) u96 96),Z2158,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1581 u91 91) u96 96),(R Z2323 u125 125),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z4045,Z847,Z847⟩,(R u1 Z1650 1),(R Z2378 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3653,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1028 u5 5) u22 22) u53 53),Z1827,Z2604⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,(R u57 Z1235 57),Z2011,(R u56 Z2813 56)⟩,⟨⟨(R u70 Z667 70),Z3955,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2209,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3514,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),Z4081,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1695,Z2396⟩,⟨⟨(R u1 Z385 1),Z3715,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1089 70),Z1848,Z2636⟩,⟨⟨Z556,Z3883,Z556,Z556⟩,Z1296,(R u57 Z2080 57),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z703 7),Z3977,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,Z2269,Z3323⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,⟨Z951,Z4117,Z951,Z951⟩,Z1751,(R Z2433 u112 112)⟩,⟨⟨Z428,Z3758,Z428,Z428⟩,(R u7 Z1130 7),(R Z1900 u69 69),Z2656⟩,⟨⟨Z590,Z3911,Z590,Z590⟩,(R u27 Z1339 27),Z2124,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3997,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2301 u61 61),Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3617,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,(R Z4153 u53 53),Z990,Z990⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z463,Z3789,Z463,Z463⟩,(R u56 (R u32 Z1172 32) 56),(R u7 Z1971 7),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨(R Z627 u69 69),(R Z3935 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1431,(R Z2167 u122 122),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4021,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1585 u91 91) u96 96),(R Z2328 u125 125),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z866 u22 22),Z4051,(R Z866 u22 22),(R Z866 u22 22)⟩,(R u1 Z1659 1),(R u48 Z2383 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3660,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1035,Z1831,(R Z2615 u59 59)⟩,⟨⟨(R Z521 u91 91),Z3859,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1260 121),Z2038,Z2824⟩,⟨⟨(R u70 Z674 70),Z3959,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),(R Z2220 u123 123),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3521,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,(R Z4088 u62 62),Z911,Z911⟩,(R Z1715 u38 38),Z2408⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1852,(R Z2644 u123 123)⟩,⟨⟨Z563,Z3896,Z563,Z563⟩,Z1301,(R u121 Z2093 121),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z714 71),Z3981,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1528 u96 96),(R Z2274 u112 112),Z3331⟩⟩,⟨⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u22 22) u38 38),Z3589,(R (R (R u6 (R Z264 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z264 u5 5) 6) u22 22) u38 38)⟩,⟨Z958,Z4122,Z958,Z958⟩,Z1758,(R u48 Z2450 48)⟩,⟨⟨Z437,Z3762,Z437,Z437⟩,(R u71 Z1144 71),(R u70 Z1935 70),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨(R Z601 u5 5),Z3917,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),(R Z4005 u53 53),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u27 Z1546 27),Z2306,Z3382⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3623,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,(R Z4159 u53 53),Z994,Z994⟩,Z1794,(R u121 Z2531 121)⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,(R (R Z1213 u96 96) u120 120),(R u7 Z1978 7),Z2738⟩,⟨⟨Z633,Z3939,Z633,Z633⟩,(R Z1450 u61 61),Z2183,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z814,(R Z4027 u53 53),Z814,Z814⟩,(R u32 Z1595 32),Z2336,Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z882,Z4057,Z882,Z882⟩,(R u65 Z1676 65),(R u48 Z2387 48)⟩,⟨⟨Z368,Z3666,Z368,Z368⟩,Z1043,Z1837,(R Z2620 u59 59)⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,Z1275,(R (R Z2063 u112 112) u120 120),Z2845⟩,⟨⟨Z686,Z3967,Z686,Z686⟩,(R u32 Z1482 32),Z2252,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4104,Z925,Z925⟩,Z1741,Z2422⟩,⟨⟨(R u65 Z408 65),Z3735,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),Z1881,(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨Z575,Z3901,Z575,Z575⟩,Z1312,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z723 71),Z3987,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1533 u96 96),Z2280,Z3339⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3596,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u28 28),Z4129,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1769,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z446,Z3776,Z446,Z446⟩,(R u71 Z1152 71),(R u70 Z1946 70),(R u56 Z2664 56)⟩,⟨⟨Z610,Z3921,Z610,Z610⟩,Z1417,Z2148,Z3098⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4011 u62 62),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u27 Z1552 27),Z2313,Z3388⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4166,Z998,Z998⟩,Z1798,(R u50 Z2545 50)⟩,⟨⟨(R u27 Z480 27),Z3829,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1994 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3943,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1455,(R (R Z2193 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4032,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2361,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z4039,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨(R u71 Z313 71),Z3645,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1003,(R Z1823 u44 44),(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u27 Z490 27),Z3835,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),Z2806⟩,⟨⟨(R u6 Z653 6),Z3948,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,Z2201,Z3245⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3509,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4078,Z898,Z898⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1055 u69 69),Z1845,Z2627⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3880,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2074 57),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z697 7),Z3974,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2263,Z3320⟩⟩,⟨⟨⟨Z163,Z3570,Z163,Z163⟩,⟨(R Z948 u91 91),Z4112,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1746,(R Z2430 u112 112)⟩,⟨⟨Z421,Z3754,Z421,Z421⟩,(R u7 Z1126 7),Z1890,(R u56 Z2653 56)⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,(R Z1321 u122 122),Z2112,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z732 71),Z3994,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1538 32),Z2298,Z3355⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z4137,Z985,Z985⟩,Z1777,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z457,Z3784,Z457,Z457⟩,Z1163,(R u7 Z1965 7),Z2682⟩,⟨⟨Z619,(R Z3930 u53 53),Z619,Z619⟩,(R (R Z1426 u91 91) u96 96),Z2161,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z800 1),Z4016,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1582 u91 91) u96 96),(R Z2325 u125 125),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z849 50),(R Z4046 u62 62),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u1 Z1653 1),(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3654,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1031,Z1828,Z2607⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,(R u121 Z1249 121),(R u48 Z2016 48),(R u56 Z2814 56)⟩,⟨⟨(R u70 Z668 70),Z3956,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2214,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z905,Z4084,Z905,Z905⟩,(R u50 Z1696 50),Z2398⟩,⟨⟨(R u1 Z386 1),Z3716,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1091 70),Z1849,Z2639⟩,⟨⟨Z557,Z3884,Z557,Z557⟩,Z1297,(R u57 Z2081 57),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z704 7),Z3978,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,(R Z2270 u112 112),Z3325⟩⟩,⟨⟨⟨Z189,Z3577,Z189,Z189⟩,⟨Z952,(R Z4118 u53 53),Z952,Z952⟩,Z1752,(R u48 Z2437 48)⟩,⟨⟨Z431,Z3759,Z431,Z431⟩,Z1132,(R Z1901 u69 69),Z2657⟩,⟨⟨Z593,Z3912,Z593,Z593⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2126,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3998,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1543 32),(R Z2302 u61 61),Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3618,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z991,Z4155,Z991,Z991⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨Z466,Z3791,Z466,Z466⟩,(R u56 (R u32 Z1181 32) 56),(R u7 Z1974 7),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R Z628 u69 69),(R Z3936 u62 62),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,(R Z2168 u122 122),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4022,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1586 u91 91),Z2329,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z4052,Z872,Z872⟩,Z1661,(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1037,Z1833,(R Z2616 u59 59)⟩,⟨⟨(R Z524 u91 91),Z3860,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1261 121),(R Z2059 u112 112),(R Z2832 u53 53)⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),(R Z2221 u123 123),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z4089,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1721,Z2419⟩,⟨⟨(R u65 Z402 65),Z3722,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1105 u118 118),(R (R (R Z1875 u5 5) u38 38) u53 53),(R Z2645 u123 123)⟩,⟨⟨Z568,Z3897,Z568,Z568⟩,Z1303,(R u121 Z2096 121),(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u71 Z717 71),Z3982,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1529 u96 96),(R Z2275 u112 112),Z3333⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z4123,Z963,Z963⟩,Z1760,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z440,Z3763,Z440,Z440⟩,(R u71 Z1146 71),(R u70 Z1938 70),(R u50 Z2661 50)⟩,⟨⟨(R Z602 u5 5),Z3918,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2141 u44 44) u58 58),Z3095⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4006 u53 53),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u27 Z1547 27),Z2307,Z3384⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3625,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,(R (R Z4160 u53 53) u62 62),Z995,Z995⟩,Z1795,(R u121 Z2532 121)⟩,⟨⟨Z473,Z3826,Z473,Z473⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z1988 71),Z2739⟩,⟨⟨(R u6 Z635 6),Z3940,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2188,Z3211⟩,⟨⟨(R u65 Z821 65),Z4029,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),(R u48 Z2342 48),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3501,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u114 114),(R Z4058 u53 53),(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1679 65),(R u48 Z2388 48)⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1045,Z1839,Z2621⟩,⟨⟨Z528,Z3864,Z528,Z528⟩,Z1277,Z2064,Z2846⟩,⟨⟨(R u7 Z688 7),Z3968,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1484 32),Z2253,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z4107,Z928,Z928⟩,(R Z1742 u114 114),Z2424⟩,⟨⟨(R u65 Z409 65),Z3737,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1118 7),Z1883,(R u50 Z2649 50)⟩,⟨⟨Z576,Z3902,Z576,Z576⟩,(R Z1317 u122 122),(R u121 Z2104 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z726 71),Z3988,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2281,Z3341⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3598,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u28 28),(R Z4130 u62 62),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1772,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z450,Z3778,Z450,Z450⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R u56 Z2665 56)⟩,⟨⟨Z612,Z3922,Z612,Z612⟩,Z1421,Z2150,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4012 u62 62),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u27 Z1553 27),Z2315,Z3390⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,(R Z4167 u62 62),Z999,Z999⟩,Z1799,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3944,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R (R Z2194 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1611 32) u64 64),Z2362,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z4042,Z840,Z840⟩,(R u1 Z1647 1),(R Z2376 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3651,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1004,(R Z1824 u44 44),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u27 Z493 27),Z3837,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2004 71),(R u56 Z2811 56)⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2205,Z3246⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3510,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),Z4079,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1687,Z2394⟩,⟨⟨(R u1 Z382 1),Z3712,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1056 u69 69),Z1846,Z2630⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3881,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1294 u58 58),(R u57 Z2076 57),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z700 7),(R Z3975 u62 62),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,Z2264,Z3321⟩⟩,⟨⟨⟨Z164,Z3572,Z164,Z164⟩,⟨(R Z949 u91 91),Z4113,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1748,(R Z2431 u112 112)⟩,⟨⟨Z424,Z3756,Z424,Z424⟩,(R u7 Z1127 7),Z1892,(R u56 Z2654 56)⟩,⟨⟨Z583,Z3907,Z583,Z583⟩,(R u27 Z1334 27),Z2117,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z735,Z3995,Z735,Z735⟩,(R u32 (R u27 Z1539 27) 32),(R Z2299 u61 61),Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,(R Z4138 u62 62),Z986,Z986⟩,Z1778,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,(R u32 Z1168 32),(R u7 Z1967 7),Z2683⟩,⟨⟨Z622,Z3933,Z622,Z622⟩,Z1428,(R Z2164 u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z802 1),Z4018,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1583 u91 91) u96 96),(R Z2326 u125 125),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z854 50),Z4047,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1655 1),(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3656,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1032,Z1829,Z2610⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,(R u121 Z1251 121),(R u56 (R u48 Z2019 48) 56),(R u56 Z2815 56)⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),(R Z2217 u123 123),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z907 27),(R Z4085 u53 53),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u50 Z1701 50),Z2399⟩,⟨⟨Z391,Z3718,Z391,Z391⟩,(R u70 Z1095 70),Z1850,(R Z2641 u123 123)⟩,⟨⟨Z561,Z3885,Z561,Z561⟩,Z1298,(R u57 Z2083 57),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u7 Z706 7),Z3979,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,(R Z2271 u112 112),Z3327⟩⟩,⟨⟨⟨Z190,Z3578,Z190,Z190⟩,⟨Z954,Z4120,Z954,Z954⟩,Z1754,(R u48 Z2439 48)⟩,⟨⟨Z433,Z3760,Z433,Z433⟩,(R u71 Z1139 71),(R Z1902 u69 69),(R u56 (R u50 Z2658 50) 56)⟩,⟨⟨Z596,Z3915,Z596,Z596⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2135,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4003,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1544 32),Z2303,Z3378⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3619,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,(R Z4156 u62 62),Z992,Z992⟩,Z1786,(R u121 Z2528 121)⟩,⟨⟨Z468,Z3792,Z468,Z468⟩,Z1190,(R u7 Z1976 7),(R (R Z2696 u114 114) u120 120)⟩,⟨⟨(R Z630 u69 69),Z3937,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1440,(R Z2169 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z809 1),Z4023,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1589 32),(R u48 Z2330 48),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4053,Z873,Z873⟩,(R u65 Z1670 65),(R u48 Z2385 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1039,Z1834,(R Z2618 u59 59)⟩,⟨⟨(R Z525 u91 91),Z3861,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1263 u91 91),(R (R Z2061 u112 112) u120 120),Z2843⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),(R Z2222 u123 123),Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),Z4102,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1724,Z2420⟩,⟨⟨(R u65 Z403 65),Z3724,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1110,(R (R (R Z1876 u5 5) u38 38) u53 53),(R Z2646 u123 123)⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,Z1307,(R u121 Z2098 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3983,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1530 u96 96),Z2276,Z3335⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u28 28),Z4126,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1763,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z442,Z3764,Z442,Z442⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R u50 Z2662 50)⟩,⟨⟨(R Z604 u5 5),Z3919,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1415,(R Z2142 u58 58),Z3096⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4009,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1549,Z2309,Z3385⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3627,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,(R Z4161 u53 53),Z996,Z996⟩,Z1796,(R Z2537 u114 114)⟩,⟨⟨Z474,Z3827,Z474,Z474⟩,(R (R Z1215 u96 96) u120 120),(R u71 Z1991 71),Z2742⟩,⟨⟨(R u6 Z638 6),Z3941,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),(R (R Z2191 u44 44) u59 59),Z3231⟩,⟨⟨(R u65 Z824 65),(R Z4030 u62 62),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R Z1608 u28 28) 32),(R (R Z2354 u38 38) u62 62),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3503,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u114 114),Z4060,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1681 65),(R u48 Z2389 48)⟩,⟨⟨(R u1 Z373 1),Z3706,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1048,Z1840,Z2623⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,Z1286,(R u57 Z2067 57),Z2847⟩,⟨⟨(R u7 Z691 7),(R Z3969 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2257,Z3317⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z931,(R Z4108 u53 53),Z931,Z931⟩,(R Z1743 u114 114),Z2425⟩,⟨⟨(R u65 Z411 65),Z3739,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),Z1884,(R u50 Z2650 50)⟩,⟨⟨Z577,Z3903,Z577,Z577⟩,(R Z1318 u122 122),(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3991,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u27 Z1535 27) 32),Z2283,Z3351⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3602,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z4131,Z979,Z979⟩,Z1773,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z451,Z3780,Z451,Z451⟩,(R u71 Z1155 71),(R Z1952 u118 118),(R u56 Z2666 56)⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,(R (R Z1422 u91 91) u96 96),Z2154,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z792,Z4013,Z792,Z792⟩,Z1575,Z2317,Z3401⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1000,Z1800,(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u27 Z484 27),Z3831,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1225 57),(R u71 Z1999 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3945,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R (R Z2195 u44 44) u59 59),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4036,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2363,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460609 ok2460609)
