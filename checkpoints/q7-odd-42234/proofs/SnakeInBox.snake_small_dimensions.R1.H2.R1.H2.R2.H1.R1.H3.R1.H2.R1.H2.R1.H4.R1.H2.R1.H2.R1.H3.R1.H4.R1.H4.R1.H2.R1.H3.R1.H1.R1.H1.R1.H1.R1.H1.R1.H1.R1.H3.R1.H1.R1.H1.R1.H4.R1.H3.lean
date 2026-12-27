import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2469411 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 3154436131) (lf 141300197728433) (lf 136905372803241)) (node (node (lf 1695889) (lf 1187975) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 40136872591368) (lf 9298240007367613317292)) (node (node (lf 963857191810515078) (lf 92369177608216) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661720085) (lf 5839167571) (lf 9445818463007429755056)) (node (node (lf 14966595743) (lf 17047224446) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 122610245099727) (lf 3326211))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 13356277955) (lf 130307900137643)) (node (node (lf 1712273) (lf 14362402902) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 1679437) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 102265856147496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276247) (lf 1761367) (lf 16712016057)) (node (node (lf 725166411895472272) (lf 131955623329876) (lf 725166411895472272) (lf 725166411895472272)) (lf 139101174472891) (lf 6778806307) (lf 3326223))) (node (node (node (lf 1368199) (lf 11274616837) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 97926681115943859833552900) (lf 68726792478765)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 1695823) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 119311441764505) (lf 8523595838)) (node (node (lf 55528088969251) (lf 16644784248) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 130307766132933) (lf 3227941))) (node (node (node (lf 1417361) (lf 15301640197) (lf 1417361) (lf 1417361)) (lf 837765199746654370) (lf 56630687948871) (lf 139104127639781)) (node (node (lf 6641530511650192507012) (lf 1785873) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855234388183685070992) (lf 16040714443) (lf 62129789599792)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 16980336797) (lf 141304358904001)) (node (node (lf 125905692565667) (lf 138554169589866) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 56631426072614) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3342675) (lf 548899) (lf 548899)) (lf 88859811084653856798556166) (lf 9445602264933595545776) (lf 1117024664621465768)) (node (node (lf 1433759) (lf 11275395112) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 1486230763086635074) (lf 62129856929871)) (node (node (lf 31338296188951) (lf 10201137176) (lf 31338296188951) (lf 31338296188951)) (lf 270245118056103956) (lf 5839151123) (lf 6577340466)) (node (node (lf 12819095703) (lf 15301640264) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 140202699612319) (lf 3227913))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 252227970163589128) (lf 1613893) (lf 1071986469458493610)) (node (node (lf 5570207763) (lf 15301927012) (lf 5570207763) (lf 5570207763)) (lf 4058562945784431853606) (lf 7315529805) (lf 110621361578709332299202606)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 34088618967062) (lf 52232641372183) (lf 1024108)) (node (node (lf 2617548835) (lf 14631485526) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 7181459523) (lf 3277077))) (node (node (node (lf 79790579942186610048679940) (lf 12482723845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831861283) (lf 125908377247941) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 12080021521) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126800) (lf 7449747535) (lf 140203773452463)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 119311374647448) (lf 17249067231)) (node (node (lf 29140078370853) (lf 128658162139236) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 129757943210180) (lf 3195179))) (node (node (node (lf 1679493) (lf 15704342533) (lf 1679493) (lf 1679493)) (lf 1053944579064422562) (lf 118211393151171) (lf 139104127639725)) (node (node (lf 1677910035) (lf 15435874321) (lf 1677910035) (lf 1677910035)) (lf 3557187619) (lf 8781650092566125297862) (lf 132507192074417)) (node (node (lf 2214846491) (lf 138550948364346) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 119860996178076) (lf 141303956250817)) (node (node (lf 125906229469349) (lf 139654083887216) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689390) (lf 15638257831) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 9445602263833815416992) (lf 61030211084331)) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 129206375243971) (lf 62129856897071)) (node (node (lf 252219172996677640) (lf 125354526933016) (lf 252219172996677640) (lf 252219172996677640)) (lf 103366442524836) (lf 5704925252) (lf 2089191)) (node (node (lf 1318945) (lf 16643981384) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 6376005665) (lf 3260685))) (node (node (node (lf 1613957) (lf 1089543) (lf 1613957) (lf 1613957)) (lf 128104984289445) (lf 55530505150531) (lf 62129722712165)) (node (node (lf 10134659219) (lf 15704580202) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 1679563) (lf 132507192090799)) (node (node (lf 102815008792731) (lf 128654135607336) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 51682885550102) (lf 17249050861)) (node (node (lf 3615787041520735256611) (lf 131955757547606) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472885) (lf 59930162520133) (lf 3162395))) (node (node (node (lf 756683911430455428) (lf 589829) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204361732267) (lf 1026937276964839556) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 1572881) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 7449731143) (lf 9372026984762097385646)) (node (node (lf 4093878293) (lf 138550545711156) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 14967070923) (lf 17114718399)) (node (node (lf 88253503491431971867082756) (lf 139653278580836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 1062977070777794724) (lf 3309873))) (node (node (node (lf 918828892453732484) (lf 16643981317) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 1035941177349128326) (lf 139104396091597)) (node (node (lf 5838659603) (lf 16107044881) (lf 5838659603) (lf 5838659603)) (lf 417811) (lf 5436448841) (lf 141303419314385)) (node (node (lf 2080595991) (lf 14362869846) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 6376054863) (lf 1157563659344281792)) (node (lf 8412526037914533249156) (lf 1144019321196232862) (lf 136904835916005) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 5570601027) (lf 495455339819909162)) (node (node (lf 663569) (lf 1105992) (lf 663569) (lf 663569)) (lf 4228259887) (lf 129207314800843) (lf 61030076833871)) (node (node (lf 119309428007061) (lf 136349643374616) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 14564368581) (lf 2039929)) (node (node (lf 10625473221738958618640) (lf 14631469140) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658900734476825231388) (lf 655392) (lf 3211535))) (node (node (node (lf 319495) (lf 1089553) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 55531042054213) (lf 68726792478821)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 15906513101) (lf 140203907735759)) (node (node (lf 120409073885339) (lf 139649252048936) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 14967038103) (lf 2089087)) (node (node (lf 93469629776035) (lf 15302606948) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 59380406698020) (lf 3211553))) (node (node (node (lf 630813) (lf 14362001413) (lf 630813) (lf 630813)) (lf 102816082649251) (lf 47834058006599) (lf 132507057873125)) (node (node (lf 99516339658901) (lf 14227767313) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 14966989007) (lf 62129856946225)) (node (node (lf 1286299) (lf 116560715481146) (lf 1286299) (lf 1286299)) (lf 864792845361676440) (lf 14698586317) (lf 141304359002361)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 56631493189671) (lf 3277117))) (node (node (node (lf 647215) (lf 17046683653) (lf 647215) (lf 647215)) (lf 4094009381) (lf 40136939708425) (lf 9298240007368016167116)) (node (node (lf 118207768879251) (lf 16912449553) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 6375858207) (lf 15705047146) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 8523603999) (lf 3219847)) (node (lf 56627600613411) (lf 106115691323553) (lf 136904835915945) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 286725) (lf 286725)) (lf 56628003266595) (lf 141300197695665) (lf 1117024664621465828)) (node (node (lf 1302663) (lf 10200743943) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 43985364631560) (lf 1957999)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (lf 270246767524986916) (lf 5704933443) (lf 811091)) (node (node (lf 10671579287) (lf 14227767368) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 2066251531580122365960) (lf 13624713411) (lf 131407411765419)) (node (node (lf 1204243) (lf 1785863) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 5167996997) (lf 69826438291503)) (node (node (lf 7969822190145161576584) (lf 12886278184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3422871575) (lf 52232641470535) (lf 141303956185273)) (node (node (lf 864779649745649808) (lf 136353669906516) (lf 864779649745649808) (lf 864779649745649808)) (lf 103916399665325) (lf 7181492323) (lf 3178773))) (node (node (node (lf 1630343) (lf 11275378728) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 117111747289283) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 10201735192) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 5436465227) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 136903762043033) (lf 69826371108926)) (node (node (lf 29140078338083) (lf 16913219708) (lf 29140078338083) (lf 29140078338083)) (lf 9298010295745849426076) (lf 130307766132901) (lf 3309861))) (node (node (node (lf 1679505) (lf 15301910628) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 98530627489893313900199942) (lf 130307900350669)) (node (node (lf 7822122132367603810436) (lf 1786001) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497287824) (lf 14966972615) (lf 62129655382064)) (node (node (lf 1286293) (lf 128655343566906) (lf 1286293) (lf 1286293)) (lf 1531963) (lf 16980287693) (lf 141304224751857)) (node (node (lf 125906229436579) (lf 139653681234026) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 60480052314150) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 9445602264933595545760) (lf 1117024664621449384)) (node (node (lf 1695903) (lf 12080021511) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 113813212455107) (lf 62129856929839)) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447589) (lf 12470386349580669698066) (lf 2089209)) (node (node (lf 14966579351) (lf 15435874376) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 1004422578034032798) (lf 3178765))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 252227970163572744) (lf 46734143692867) (lf 129758144315562)) (node (node (lf 1812127763) (lf 15435874311) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 7315497029) (lf 132507192090855)) (node (node (lf 32437539397651) (lf 14631108648) (lf 32437539397651) (lf 32437539397651)) (lf 30789681332246) (lf 51682885648454) (lf 8389492796)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 7181459491) (lf 3211543))) (node (node (node (lf 79791760533807327459983364) (lf 12483338298) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994520702001000833058) (lf 954875284410613892) (lf 68727060930605)) (node (node (lf 83417800140907063963435012) (lf 12080783412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11216124826914660876304) (lf 5302214727) (lf 9372026984762366017742)) (node (node (lf 4093878299) (lf 128654940913716) (lf 4093878299) (lf 4093878299)) (lf 136902151184565) (lf 1117012018962530456) (lf 17249067199)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 129757943210148) (lf 3309867))) (node (node (node (lf 1417373) (lf 15704563818) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 127007486173379) (lf 139104396091621)) (node (node (lf 2080579607) (lf 15436226662) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 1712209) (lf 141303419363537)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 138553096568988) (lf 1157564759124410608)) (node (node (lf 125906229502117) (lf 138555109113976) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689374) (lf 128108608413863) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 1597507) (lf 61030076801067)) (node (node (lf 139273) (lf 1572871) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 129207314784459) (lf 69826572574799)) (node (node (lf 88520954929301) (lf 126454038577176) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524820) (lf 5704925204) (lf 2089175)) (node (node (lf 2214846493) (lf 16912449608) (lf 2214846493) (lf 2214846493)) (lf 11658617006051033448476) (lf 770128) (lf 3293453))) (node (node (node (lf 1105927) (lf 1106053) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 55531042021443) (lf 68727060930667)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 15906480331) (lf 140203907735783)) (node (node (lf 120407194837147) (lf 131952670539816) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 14564384967) (lf 17249050813)) (node (node (lf 11208532131) (lf 136353804124246) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 55531981545509) (lf 3195163))) (node (node (node (lf 237573) (lf 1089608) (lf 237573) (lf 237573)) (lf 102815948431523) (lf 1630279) (lf 110016824881924623630434348)) (node (node (lf 117108257235091) (lf 1573009) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 10805813403) (lf 139650057355316) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 14967070875) (lf 17114587327)) (node (node (lf 88255274378863047984037892) (lf 128658296356966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 1892455) (lf 3326257))) (node (node (node (lf 385031) (lf 16644087928) (lf 385031) (lf 385031)) (lf 3288703013) (lf 1035945575395639430) (lf 139104396091565)) (node (node (lf 5838725143) (lf 16107315312) (lf 5838725143) (lf 5838725143)) (lf 3959840803) (lf 62127843418185) (lf 141303419314353)) (node (node (lf 4228112411) (lf 1786048) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 8523604055) (lf 3162371)) (node (lf 8412526040113556504708) (lf 106115691421881) (lf 128108608659625) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 6644342851) (lf 486447590205374506)) (node (node (lf 1187977) (lf 14227767303) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 129207314768067) (lf 61030076833839)) (node (node (lf 6789122479188201341064) (lf 138548666662936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228325415) (lf 14564368533) (lf 17249018089)) (node (node (lf 106113677910173) (lf 125358553464916) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 6913040483) (lf 3244303))) (node (node (node (lf 581639) (lf 1187973) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 55531042086981) (lf 59930565189709)) (node (node (lf 29138736029715) (lf 16912449543) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 1679557) (lf 140203907735727)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 14430036119) (lf 69826438225983)) (node (node (lf 1351717) (lf 15436824678) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 55531914428452) (lf 3277089))) (node (node (node (lf 630829) (lf 14362386518) (lf 630829) (lf 630829)) (lf 129204361715875) (lf 56630151028807) (lf 139104396091627)) (node (node (lf 117108525703317) (lf 14228267092) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 16040730831) (lf 62129789829200)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 16980336853) (lf 141304359002353)) (node (node (lf 99517145063587) (lf 139653412798566) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 61029808136231) (lf 3309885))) (node (node (node (lf 9961593105864873607174) (lf 17046741118) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 44535120453641) (lf 9298240007368016167084)) (node (node (lf 118208171548823) (lf 16912621692) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 132505178595533) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 16107700336) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 69825364418639) (lf 3227907)) (node (lf 3154452519) (lf 141300197744817) (lf 136905372803301) (lf 3293515))))) (node (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (lf 6912532515) (lf 141300197630113) (lf 1080992019110461608)) (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 43985364615176) (lf 62129856929895)) (node (node (lf 18143619768341) (lf 102264782405656) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524986900) (lf 5704933395) (lf 811059)) (node (node (lf 12819095707) (lf 14362001480) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 122610245099679) (lf 3178761))) (node (node (node (lf 172037) (lf 3342703) (lf 172037) (lf 172037)) (lf 252227970163589156) (lf 13624729795) (lf 130857723322570)) (node (node (lf 1543675923) (lf 1785991) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 7315497035) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161560200) (lf 11274879016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228177943) (lf 52232641470487) (lf 1153058409375531192)) (node (node (lf 864779649611399312) (lf 138552693194836) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399665309) (lf 6913024067) (lf 3195157))) (node (node (node (lf 1122313) (lf 12080021509) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 125907840311491) (lf 62129722662989)) (node (node (lf 46731190542357) (lf 11274616849) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 5436465223) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 14631206964) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 136903762026649) (lf 69826371108926)) (node (node (lf 55528357404707) (lf 17047437438) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808193998979228) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 1286277) (lf 15435874309) (lf 1286277) (lf 1286277)) (lf 1053944579064430763) (lf 98531217785703672605851654) (lf 130307900350637)) (node (node (lf 7822230220957683957892) (lf 15301640209) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 16040714439) (lf 132507192107241)) (node (node (lf 1548445) (lf 131953878499386) (lf 1548445) (lf 1548445)) (lf 34638710399019) (lf 16980287645) (lf 141304224751809)) (node (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 495452590436827174) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 9445602264933595480224) (lf 1925227)) (node (node (lf 1695919) (lf 12080701492) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 129206509478091) (lf 69826572574823)) (node (node (lf 252215324504653832) (lf 117657945423896) (lf 252215324504653832) (lf 252215324504653832)) (lf 101716973625493) (lf 1744981) (lf 2040039)) (node (node (lf 14966841503) (lf 15704342600) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 1144036915530023070) (lf 3195149))) (node (node (node (lf 1220741) (lf 57349) (lf 1220741) (lf 1220741)) (lf 128104447402149) (lf 55530236715075) (lf 130857655943338)) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 14027432139) (lf 140203907735787)) (node (node (lf 10404224882845128286226) (lf 125355600674856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34088618868758) (lf 51682885648406) (lf 1024060)) (node (node (lf 6644080675) (lf 126458199326806) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 106993846205060452603936802) (lf 3227927))) (node (node (node (lf 79791760605864921497911300) (lf 1572869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 1026932878448541828) (lf 68726792429645)) (node (node (lf 83418980732527781374738436) (lf 12482723857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783085) (lf 6375989323) (lf 9372026984762366017710)) (node (node (lf 2214830101) (lf 131953475846196) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 136354006220952) (lf 141304358887615)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 127558718357668) (lf 3178801))) (node (node (node (lf 1679517) (lf 16107044869) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 127008023044291) (lf 132507057823949)) (node (node (lf 5838675991) (lf 15704342545) (lf 5838675991) (lf 5838675991)) (lf 483379) (lf 5436465225) (lf 141303419347177)) (node (node (lf 4228128799) (lf 1572936) (lf 4228128799) (lf 4228128799)) (lf 270248416591036442) (lf 138552693850268) (lf 1157564759124410560)) (node (node (lf 6641602578041397330052) (lf 139654620758136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 4765294659) (lf 495455339820105802)) (node (node (lf 270353) (lf 1572999) (lf 270353) (lf 270353)) (lf 1433647) (lf 120410416439491) (lf 69826572574767)) (node (node (lf 88520954929289) (lf 128653061865496) (lf 88520954929289) (lf 88520954929289)) (lf 101167217803412) (lf 46734747664404) (lf 1892567)) (node (node (lf 2214846489) (lf 17046683720) (lf 2214846489) (lf 2214846489)) (lf 11658900734477227950124) (lf 770080) (lf 3326221))) (node (node (node (lf 73735) (lf 139269) (lf 73735) (lf 73735)) (lf 128104447385737) (lf 46734412161093) (lf 62129722712141)) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 14027432133) (lf 132507192058063)) (node (node (lf 102814874558611) (lf 136350717116456) (lf 102814874558611) (lf 102814874558611)) (lf 3825639449) (lf 14564384919) (lf 16980484285)) (node (node (lf 11476967587) (lf 138552827412566) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 59930162274341) (lf 3277083))) (node (node (node (lf 368645) (lf 14227767301) (lf 368645) (lf 368645)) (lf 129204227498147) (lf 47833655337027) (lf 110016824868412175078228012)) (node (node (lf 99516339626131) (lf 589841) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 14027448523) (lf 1974385)) (node (node (lf 10537361557) (lf 12886425658) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 14698504347) (lf 140203773386943)) (node (node (lf 88255274414894044026257412) (lf 131956831289446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8523341855) (lf 61029808365639) (lf 3178813))) (node (node (node (lf 385055) (lf 16912449541) (lf 385055) (lf 385055)) (lf 4094042157) (lf 1035945575865442438) (lf 139104127590605)) (node (node (lf 84023517438318590189256710) (lf 16643981329) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 7583965261) (lf 132506789224625)) (node (node (lf 4228112407) (lf 15302393956) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 6376054815) (lf 3187075)) (node (lf 1368103) (lf 106115691389105) (lf 136905372803303) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 5570617411) (lf 495454789460115498)) (node (node (lf 1319057) (lf 14228185172) (lf 1319057) (lf 1319057)) (lf 3154468903) (lf 981897982156300482) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228325399) (lf 14295802005) (lf 17249018041)) (node (node (lf 106113677910169) (lf 126458065109076) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 7181475939) (lf 3260687))) (node (node (node (lf 1122439) (lf 10200743941) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 97926090784102505085681668) (lf 59930565189677)) (node (node (lf 46730922074131) (lf 16912539772) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 15906480325) (lf 140203773485287)) (node (node (lf 120407194820755) (lf 12886376500) (lf 120407194820755) (lf 120407194820755)) (lf 8120639513) (lf 999917878962077846) (lf 8523726942)) (node (node (lf 24741763391523) (lf 15705260138) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808194401697964) (lf 486444291670442020) (lf 3178789))) (node (node (node (lf 9887797121271134814212) (lf 1785861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167055019) (lf 56630687899719) (lf 132507057873101)) (node (node (lf 117110136316053) (lf 14362001425) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 13893198023) (lf 62129789829168)) (node (node (lf 12684894365) (lf 14631256122) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764056) (lf 14698586269) (lf 141304359002305)) (node (node (lf 125905424130211) (lf 131957099724906) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 60480052543558) (lf 3162431))) (node (node (node (lf 1302673) (lf 1187847) (lf 1302673) (lf 1302673)) (lf 7315365933) (lf 44535120437257) (lf 8855504637150434525356)) (node (node (lf 711652314142883974) (lf 17046683665) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286629) (lf 114912791199888) (lf 9445818464107209818288)) (node (node (lf 10805829783) (lf 16644571256) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 69825364418591) (lf 3260675)) (node (lf 56628003282983) (lf 141300197728441) (lf 132506789388457) (lf 3342667))))) (node (node (node (node (node (lf 548883) (lf 3277139) (lf 548883) (lf 548883)) (lf 6912598055) (lf 7121298999747529801888) (lf 1117020816129425576)) (node (node (lf 1695879) (lf 11274616839) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 1663051) (lf 69826572574827)) (node (node (lf 18143619768329) (lf 12886147096) (lf 18143619768329) (lf 18143619768329)) (lf 252230719546621972) (lf 5839151171) (lf 679987)) (node (node (lf 14966579355) (lf 1785928) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 140202699612367) (lf 3211529))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (lf 252224121671548936) (lf 111063963566275) (lf 130857723322538)) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 5436448837) (lf 110621361578709332567638062)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 34088618967078) (lf 47834326425623) (lf 2072701)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 6913024035) (lf 3227925))) (node (node (node (lf 40134926082057) (lf 12080685108) (lf 40134926082057) (lf 40134926082057)) (lf 58827026554915) (lf 125908377182403) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 11275477032) (lf 46732801155093) (lf 46732801155093)) (lf 11215841098488869093392) (lf 6376005711) (lf 140203773452495)) (node (node (lf 981886983952629915) (lf 125356405981236) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703145) (lf 136354006221012) (lf 17249067247)) (node (node (lf 55528894275619) (lf 126459138850916) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 130307497435301) (lf 3162411))) (node (node (node (lf 1417349) (lf 15436128358) (lf 1417349) (lf 1417349)) (lf 1053944578930204834) (lf 98531217821735768159698950) (lf 139104127639757)) (node (node (lf 1237015) (lf 15302008932) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 16040845519) (lf 141303419363561)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 138553096569036) (lf 141304224686273)) (node (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 864796144299262110) (lf 16040927463) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 9445602264933327044768) (lf 61030211084387)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 120410282221763) (lf 62129856897103)) (node (node (lf 252219172996694024) (lf 14630977560) (lf 252219172996694024) (lf 252219172996694024)) (lf 103915996881045) (lf 46734814781461) (lf 2040023)) (node (node (lf 8191210140627843104918) (lf 16107044936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 1144036915261587614) (lf 3244301))) (node (node (node (lf 1351813) (lf 1105925) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 46734412128323) (lf 1941613)) (node (node (lf 3025491222364862709779) (lf 15704342535) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 13758980293) (lf 132507192090831)) (node (node (lf 1270031589472165906) (lf 126455112319016) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 34088216215574) (lf 47834259308566) (lf 8389492796)) (node (node (lf 2886000675) (lf 128657222615126) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 1876069) (lf 3277079))) (node (node (node (lf 684626317392527492) (lf 1572997) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082665643) (lf 8412670172895966150788) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 12483436602) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 4093911069) (lf 136351522422836) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 136354006204568) (lf 17114718431)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 129757741613220) (lf 3211569))) (node (node (node (lf 1679533) (lf 16107217008) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 963883583311200390) (lf 132507057823917)) (node (node (lf 47830836371475) (lf 15704662122) (lf 47830836371475) (lf 47830836371475)) (lf 417827) (lf 7583965263) (lf 132507057856689)) (node (node (lf 6375612447) (lf 14228652116) (lf 6375612447) (lf 6375612447)) (lf 279255615845777434) (lf 1826911) (lf 1157564758855909568)) (node (node (lf 8412490009117514285188) (lf 139654889193596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287591070) (lf 132506789404901) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 5033730115) (lf 495455339820105770)) (node (node (lf 401425) (lf 589831) (lf 401425) (lf 401425)) (lf 3288719399) (lf 129206509461699) (lf 69826438324327)) (node (node (lf 88520954912905) (lf 131951596797976) (lf 88520954912905) (lf 88520954912905)) (lf 103366241058964) (lf 5704810516) (lf 139654621610198)) (node (node (lf 2214830105) (lf 117661971955796) (lf 2214830105) (lf 2214830105)) (lf 11658900734477227884572) (lf 6308888608) (lf 3162383))) (node (node (node (lf 188423) (lf 1187845) (lf 188423) (lf 188423)) (lf 128105521225897) (lf 55530505183301) (lf 62129722712109)) (node (node (lf 84672462880915) (lf 16643981319) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 1712333) (lf 132507192058031)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 8120639541) (lf 14967038151) (lf 140754468831420)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 59380406698052) (lf 3178785))) (node (node (node (lf 368669) (lf 14228168788) (lf 368669) (lf 368669)) (lf 129205167038635) (lf 56629748359235) (lf 110016824881924623227781164)) (node (node (lf 117110136283283) (lf 1187912) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 14027448519) (lf 62129856946257)) (node (node (lf 12684861595) (lf 12482838586) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 122060489179290) (lf 1153061708313116862)) (node (node (lf 88255274414894044227608580) (lf 136354877866086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 11732696719070832476190) (lf 61029808365607) (lf 3195197))) (node (node (node (lf 647199) (lf 16912523388) (lf 647199) (lf 647199)) (lf 7315267629) (lf 44535120453701) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 16644186232) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 7583965257) (lf 9445818464107210014928)) (node (node (lf 6375596055) (lf 15436611686) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 8523604047) (lf 3195139)) (node (lf 2751782947) (lf 141300197744825) (lf 132506789404841) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 31338833174565) (lf 6644359235) (lf 131407546245291)) (node (node (lf 1450129) (lf 14362001415) (lf 1450129) (lf 1450129)) (lf 4228243499) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228276263) (lf 118761551593620) (lf 16712016089)) (node (node (lf 106113677893785) (lf 128657088397396) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 6778806339) (lf 3293455))) (node (node (node (lf 1237127) (lf 10201636888) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 97926681079912863791333380) (lf 68726792478797)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 8781505959783715651750) (lf 1941709) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 12080185396) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 136903762043093) (lf 8523726910)) (node (node (lf 29139809902627) (lf 16107913328) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 59380406452260) (lf 3195173))) (node (node (node (lf 1286289) (lf 1785989) (lf 1286289) (lf 1286289)) (lf 129205167022243) (lf 56630687883331) (lf 132507057873069)) (node (node (lf 117110136348821) (lf 14362484822) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 14966972619) (lf 508967238280806448)) (node (node (lf 1319069) (lf 125356808634426) (lf 1319069) (lf 1319069)) (lf 1116994424494424216) (lf 16980336845) (lf 141304358969537)) (node (node (lf 99517413499043) (lf 136355146301546) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 60480052543526) (lf 3211583))) (node (node (node (lf 1433745) (lf 1105937) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 43985364631620) (lf 9298240007368015970476)) (node (node (lf 963857191877664902) (lf 17046839422) (lf 963857191877664902) (lf 963857191877664902)) (lf 31339638464533) (lf 131955422757008) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 16913006716) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 12913288357382309134366) (lf 3293443)) (node (lf 6912548903) (lf 106115557105825) (lf 136904835899561) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2469411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e08185010ade220441d8a310a5a2d0407380b9016e007c0d38b5a94631404518852a96b7232c280887d106e0244296852b0a222d0405280f3082a032400587730eea1edc0cc859496b3235c5abc50115d52d4e46d88df16a614042b78b57168a230a5abc09d013604745aac0b916812d4e46d856f01ce237c5a8c5010a592d3e34186fa969b14042884b4b8d0617725a4c6870e792d1e2ce86310b712d16076852c96870f1c3a04b418a02144a59fc75d11a52cf62808708967716742dc4b39893e155a59bc75b0e6d2cd638788de96671a5c2ee4b318d0e2cbe2b9873c965b03b44614a638872298a595c683165307fc2ef4b2789ee1b8a592c45d0bc12c8e1e383cd081a0e844674b218d2e177a58fc4370b6d2c762838a0c963707fc2f04b198a0614145034b178b3a18ec21d85b6962b18e43954b1385da1c22588c59d0c6216da3bbc82b0eed285650a807a961f1c4447f4b0d8872235a585c0ed0a5d2c263b388d2960f03b41954b058ab6162a581c4f70db52c06172832895ff187430b84a509112bf63b088d295f7156c4714af981860c1257bc58311c52bd63c5805c95e70f742064af18a022ba24fec9fd0f192bbe1e38378941b1dd45064aed878e0e0c2064aeb88ba14aa574c0c70a252b9e063830495cb18cc3944ae3887216da3fac07b0d4a1e7c4068822889f20a43fa43bf884612bc22743bd877e01ac1de4ae18ece2b7c2b18a6095bf1cdc2b28a6486130c1c184833107061042530c3b514c12b7625c84b50b912b6e258849c95b312ec2254ad795a22b5633b8a1895a72b443398a1895a31cdc1d98a18959f011c0884acd82fa06242064a198ac22862565c469084d2b261d88312958f111c00f4ac582be2992561c2dd08112b0619b8834957f0aec1204abd8c5e172255dc6830e792ae61e68a7e956f21a431c8860956b0a340384ab390aa29cc42c4ab18bea17ec555400181da0002554c79d10421f82552c1e90bfa172a3ebc82b0fad2a862d18a8788ba1772000c001154a21c41a18835804e00945514003898e2a1a000caa510e22114000884d067a216441b80250046008438a871310ca21e4001884102220d1c0c8883510ea0ec439b8411062612fc16b816300e120d60c88aa510e20cf40018841109a20d439f868d10da29c453cc3830e5929c61a38a70906b009c01183c7064a0f34424839b081a102c160834714f1202e414880a80032164426800110ea1d9c41a4001909a000443c8761106b21b4416c02900462a823bcc029004a145a029c39b0621000e0ff883480032a94438833d109a03ac42280010e2a21940018325079a20d4424884107360d1c18881e91551000e02a805300061cfc41686a30d2e1e5c3cc87750ef21f543e4824d0e5a0e4c176836e8f430d1c16e84068f0701ec3c187a0954b03b45524aaf89ee165a556c1410aad2aae4328aa994b62182553c0290046298a552c70f10b12a8e17283069543298c4284a9f89ee2a762b78596953719b40384a998d421cf2000c0ed000129963388a64952f1a3454ac59b0bb92a4e22e8a918b361782547ca7310a92a362cd868d0bbd2a2e15c808e8003000442c4a898aee165c543c4c90e792996339807080030004543833d14c92a1e01280230221179634b85e48f6320a43d84a85831a0fba541c74109a61cfa3d9c82b0f65000607680009503190c5204a7f8ae61d0253ec52b09a21cf253dc6930e7929e6111884094ef0e9c1bd4a73805200945394a75889201c2539c5010a29299e2c084990aad042633b80708003000442c8109109a0f1c0938027004a0c843898879079a21245018a6694db15bc3a04a5987ba280a000c001021229644208835804e008c113482d906a20b43a0873f09a629b252cc3270e0a0b941768845109221341a3839b14b221840f4831094e30b74208400181da0002537c49b0aad29b6351807a94d70d54534c2dd0481299e183884494c30ecc038400180020424191832514c12996387887094c713dc2424a6190b221040fa8027004a213438a871310ca21e452d886114ba21b416e85fd060e211452fc34703d208ea52ec68d0e7d296e2cd8a598052009c2dd4a5788b617723e2c8270f8929561738a49804e0094183400182e207ec4288053106a00044168a49149f01ec527879894a7198439b4a5188c214ac26985dc949f1de43d9812e8fdf209c3f74a4d88ba1202524c02900462922525c3b10e6d292624084c50909291e17383890605291625d8070948710e42dd4a418b3616e251fc6490c96017251ec5cd0b9612f43378070946f139451b4a3b8b3a18c430b4a398d5618b251bc2bd011d28d624d825f003d28ce127837c946314442298429084d28be07980f1145b08141038a2b93fe002a514c77501e61e5c03d4a278172144a512c1bb0b9d288e05c8306944303b41944a1f83fe0c9a50ec4bf0c491d1e3a387369437173c2e485ff03d9281600581cf140928662af8070942f189c3168291096601c250ac79914270174508c7790f19283e34285de941b1dcc0054a0b893618aa504c0c9140f002c502c05d0ee620a43c546678cd2199c0384a0387360dea500c3cd0e7d27fe03d877710561e624fec77913f71e6403d49f9884618924fbc0dd0a3d27d64f989f5067607a449149f586620c444f9c337127927c60a1800d00e1) (q (ReplayFast.packedGroup 6 0x15bc4cb899d01da0cac2ed853094230b1c02e8a110f9d1f9e41387e69823266446d88570c62267c1bc82571431303e14c8297064d30361c180b90609302e4d28c0987421cda602c6830e763012603c0b302aa0392602c53108a617b2601c1b503e530060c8840697ff06dc1bc4bfd81da242a5d3c407174e05f40804bfb85020de25fcc2050b4e177a5fbc68f0d222aa603d8aa907ad2fd65f5837a97e71a5c39e4bf184be0de25f7c37b17d6101a5f6c1e900a52fae0bd815303412fa60c8859697c72f8c2ee4be787061caa5f2c497084d2f8e381852e97c3123424b8071003e0e7c09a837a95370e041bc8157142d19ee3378a9a8cf319e4037867a97bf0b1c03d87970f991fae41487ea97bb0bb41e6836a87d701b4035867c87d30fac04483e897b711742984bd981da14c25bccb790e592f5e1ea857d0e812f5623784d709ca1bea5e9c2b704c52f462b2856300e12f3e27b86850c661b6a5e6c4b909f92f2e2cd8ae2979307742e54a8b80822a2a5e3c439130d2f1601680310a3d2f0e452808e978317ec2e84bbf9172023a5dec59b0b3a274a5ddc2e70e111e5e41487969773108c24f478b91d62c3c5db88fb11ce146c04888370ae61cb439485930b2a2cbc53f814f04fa190c31c864d00060a9c02e86a50f16206e414881a976f239c586c51b11c6156c46d8501161a14425d2c2e706052db621c847e96cb191c2dc4b598e16238c5b2855b11b6146c38688eb11fe15cc5ac4b6596ca23cc5b6851a97431a5c5974b6d96da23ea5bfc6390e512db638588d311fe1da42b98b7e96cb146c38688eb11f62d945d08b6d0e52190c47385ff11ae231c22e81ff0bc52db6394862f0c862eda5b2c68d16471c2c47f4aed8872144228dc8df16ca237c591871311fe23ec57688f30a36028404f809d0e521cb431783830dfa1a0c39f83c716d92e36050809f0c5e1bf438086ab0bde2e34477451b8e2a146a5c6c63911cd2b1e1e38b8c8a371c4c47f88fb15da23cc02f80630a360f1c1e688d3119e15b4394872d07062b1a5bcc14f0b292b1e31788e311d6027c04e809b00fe018441d888106f60de42aa8141158e239c2cd863911de189412f86830dce08642ef81ff118e1e840f9823c958f23ac47f807f107622040408b790da61b9c12f8ac70b912de6050809f0df618942fe88ef118e28d62d186971651146e5bc80e711f6017c031856d11d61c4c47f88e30a96220404087290e5a1cfc31783830d061a5c47786250c4e155424d8a350a3611c429e4a35893620ec44080b7146a007c46781b517120c5c4654b7991d61c4c47f88fb0e32238c02f883b1102018c2b6876d16f21ca4396873f065a0ca431783830d061a5c0ff82e505da23bc46388cb119e18943138347146a035c1894b2391be1c4c57688f30e2a234c47f8767164623ac47f8ba50e7d2ede2e488e69757039c5804aed9762238c5d5855b11a61c4c47d86d50e32027c04e88ff0ed61a343968aed0e7d2eae36a807f0102236c3b987150e2623ac36888ff0d1a2edc477873f11c60f1c1e688cf11a62c8c1d0873117552ede346887d012220dc2d18b490bbe1cfc0bc8577063e1c24281850514592ed6063851697671a0c3134bb18e2a23aa5d7c4390a2d2eb61a98406975718942aa837a97530f1c39f4ba7816a0dea5b1cb63060d2e96050809f0d061a5c37e865b11dd2d9e050809f0d061bf45b3865b11d61a5c4774b23813e02745914ba38d061cfa5d0c42911ae2e7e22e8b9d89ee11fa5cdc5f30b992e6622e8a94972f0c942f1479b8f3601ea5cac45d0a5d2e4e2f785c893ff002c0fd89fe972317f44634b8f8036050459c4b8d81ce0ca25c5c6430b6d2d8e0e688c68a97152c5b188f297130e243964b71866e232a2a5cb7115fa152a5bec0e7016d152e5b8854b16fa234a5c3c62f0e512df63a988fb013e02745be4b7b83fe0caa582c8ef0d5a1bf257bc6b30d5a23ac2d188ee8a972bdc2a5808100fa2c125b8caf7010201f42c74af796f62bdc5b888fb11fe15bc5bf4b858c861ca25c1c59b16352e0638285de96ff027c04e8741078e234c5beca7908192dee5b28af7010201f42c6855316e223fc2b787190eda2dec1fb83fd0e820f341bd88ce96f72bdc5b888fb11fe15bc04f809d0e821cb41e38383080d2de604e809b06620cdc19e88cb118615045bbc0dd02492dd6346873c96e7154c1bd4b718a96020403e855b0b192dbe34285a30bb92db620688d296d70b941814b4b88a62d2a5b4c0d7062d2c261ad80dd06c11dd60e68a408a97018c02f854b0eea160c2b447758ee6236c2b7806300be23fc2b4855116c623cc3ba865b0142027c5848abb0df92c26584865b0dce1892584c65b0142027c58487008eeb23bc47f887d106e024439e87410d060a9c34e869711d616540b6807b0f2e1dd43c58b690bde239c46b859d162e10e45218ae30a2e09ec0a6805c96d3028404f86ff0e621bea5b3c0a1013e1d8c2fa86fe96cb1c3c47b4b638ade2d7a5b0c62f0b6d2d7e51888d696b7031c1834b538b362ca2518c4f70b251dce031805f0ad9152e040807d0b1e236c46f85010ade020403e88811076162c5a985510aa61c2c2a58b5b146214b45a080e701721dcc05b81a7003d1dce17b81030a0221f441b852d0a5614445a080a5082a002c3b987750f46032c5aec14d0b29) (ReplayFast.packedGroup 6 0xf1261ac7671889030e61a899d0e2a265c06183dd134e31261e38a7e986b030c1ee89a7113a236c1ec83db011e0f1c39f86830d2e30d44cf4c478cb61cda622c3a1158a1042621c4990c4930fe0cf8410986b0f1c53f8c35132d30f627384d90dfd136e37c84db0e0130e624c86bf0c4930d64cc849914ce0ddc3164c33893213a2611c3351441306e1e9873e97eb079c1214aa983ce172a3ccc15308151e36617869d00f61e64415878d0e52190431f805c8d67198c31284af0b91061e0c3837a81872aa446d88570186268416e8c1b0186268416e898317ea0d4c485834712820cc461986b2983726941d0840d158b2b1439b49fd8cba197c03840c393062fd41a9834712820cc4554821b13fa030a609c6670e6d302e12b837893fb1acc55488db10ae1a1c4cf89fd134a0e8439b837b02b2199a4fec6b317ea0d1c4a088d910aa226c349869513fa1ca25facc1b13461acc55488d910aa226c46d885717ea268416e8409081e0e0c1cd83a1073e0e740c88941134a01c41728337187a0c0c39584a104f62fbc617873f151230d23cbc79700f52fd660d89a313061acc55488d910aa226c27b8bf512820b9419b8c0b0db61b841608c0f0812103c1d08191134a165c2bb89fc9817260c27b8bf512821acc55488d910aa226c46d88570d061a543498687133e302c16082d70dc618bc31289fd134a0e84205815f096228642b449fd97de30bc4fe4c0b986e103a5fac6b31552227446d88570736102420582c105a20b5c37086e314061a0c343862f02f6054c4cf808f00e22e9e2468624953b0a1413146b39306269c359835312160d1c4a0833115520b94609889d11b6215c027821b0186268416e8713132e03b419581f517ea0e0c18181bb047a17dc4ce8a3f88ba2f8a061c2e51216236442a84f70db61b843178277181e0b1c3e7882b0f1a302c0618a3e8d672aa44c18ba70742269454e862f1846268416e840f03221c4c4cb8c390d061ab4359899f1542267261cc7570dfa15bc27585969847260c60d89a315522e9c1d089a5153a18bc61c894105ca0cdc1c1830303760e7446d8857073e01c438986430c66265c4cd899f1846189425785ce953b260c5548a9d13420b745f38408953b13dc59386db05821a0c207875703222a7261ccaa913060e6c5d3c40908160b0416e8191134213dc37085970d0615bc3ab4aa993062aa44d082dd0ec21d9c4d389a5174e0cc41a9834712162504619c729185e0b945f7821b11b2215444d8c390e7e1cf41e9857700f61e64415878d0f7e30cc396838f00ba12a42558599090a041c085832b060e06a40e94c3997de30e42bb84c90b2530e61728c110d0618bc61789a111b2215444d807b0f321e7c415880d0f1a208c619899b0e5a17f41c786fb00ba13ac255863f0b2611fc352873b0bb60c9a5d3caa913421d844d38767134a2fbc16e88d910aa226c61f873f0e7a0f4c2bb807b0f3220ac3c68ba7128230bc394872d071e01741c184a91871310613d8302974f227446d839b0f422fb45d38a0306f2266c15b817b0e5218e404786af133d30fe60d89a3155226843b089a70ece269416e8683174e250461e819114f2101a61ecc2f05ca0cdc608868317de236442a889b151201ec3cc882b0f1a1ca43178c33133617f437d84eb0b3130ee2418485082a1102619c64d0c9e0172617c3910e59304615382a5064d2fbe1ea8be18af21d025d3c2dd113a236c42b839b0f422fb44cd87290c5e18e44cf837917de095c12f825d033a023c5f086249553260c5548ba7186527f64fe8a3e974f2aa460d8983174e0d4c48583fd08063042061c0c307220c12608c7390daa236442a889b11b6215c3b584f7185e1b8436d899904ee18bc608899b143228c42cc81e7052605bc2bb819704ae267c39f8635186b0f4c50a4aa993062e9c1a9890b068e2504172833106c6236444d89a709ee1c4c4cb80ed06520cac1518c350aea15c45544c358b2e14c40ca8459155130a65a2870706552e9e5d389a7130630cc5d389a7130630a44d283a109ee30bc61d4c29974e30a2615c1b506f12e9e5d38983113a236c42b875d134a1c4c27b899718461c444ce845d179e120c23f899f008a10a454d825d04be086412082c1164e18bc32185c913352e9e4c18ba7134e30ac4d283a109ee30d461dc6e1058230e62038c378322166261ac983185e30ce4cb8c318ae628c2617c68d185b1c544ce4c2b974e30a660d86d50e4e1daa3c9c05d101a1e4a613c7030b6d2e9e60d89a30daa260c44e88db10ae1d744d284f70e26265c2a38c230e222674301845d179e2fb423f8483133e2504214804515360b9419b825d04be08645d382c104622c9c612c62f0b9d2e9e11c81bb06060c1c1c180b9174e04845f74c2389ee236442a889b0d061b6c319899f0d7a267422e85e30bba2f8c38185a50a5615c45174c1d8c661caa60dc8db10ae0d543878c1b183a1c2c4d38c2313420b74204839f073a01c416e8997184a1a0c5974c258df212e437f4c238e16269c38789970e1a2674610c68d165d307e0c0840e983b1c3c4cb89830bfe17e4300899b133a268422e870b152e269a60dc70f132e1d7c4d38b2f0ebe269c3b489a10d1a1c344ce4c1985ca03b419a832a982f10742ee4c158b36266a3bbc77700152fd65fa840c98271a0c3ab87130e22))) (q (ReplayFast.packedGroup 6 0x33bc57485110a26032450984a719a133be1a08cc585ce3312676c99911c2228c42e834105ce140c282877b037e0c1c5d280c9018e0e140cc8a130b3213c44c34cbd9256266439e8ca11372270c3418cbd137a1a5c66a4ca186821c6417381cd194233ae1838ce98e06143c2dd4ce78d1a2802672c3cf0e7e1a0c34f8cbd1379338e0df81c9163133862f885cc99bf140c2828a0c997f25d42f889768f3f1e7c4a2485f8c5e2c9a3cfc79f10be238c4e189bd194a25ca233c41508cd1e7e4958cbf191e1e7c66ec70f1381336e27b86870db5336647488ab1429335e164822a8f3f0b9c2868521068226e442e88e10b3a073438485b90b760c0c18380a90c7618f420c83870f3e2bd265fcc8f138a270c42f88e3197e26f46698cd58e2a26ea669c697140133460cc8598999f07f40fc8a2a999b13c42c94ccb83221032664c1bb0b95331e56e84fc998b0e140e48302997f32fc5e84cc389ee261a660c9dd09ee263265fc6770e6e0a3414185cf0c4e18ac22384e115b532f633086250e6e12c465dc1650ad132e61ab8724996f0ccc50f4cb5879a0ca2659c5a30e1132c62238426995f0b0c3704cad87a20f3c50a4cab98be2712654c4f70905329e04c80950b2d32962b285631947199c53087369787238c5e14ca190ba228c470892b138207341a08c94993f10fc00587e8993b107c26285130a22030423b84a7087e1f943f58a0d0b4e119264dc7ad0f3532660cc8c978f021eea64ac2e70e120c1c5d2859f0b4203240608385141a2bd4649c43b0a2132462cd8708991f27146448c5e991b248c1a0893c99170cec19b891e99132714643c5731351321617683269907097c54d4c8189ea13bc50a4c7f81be0ebc1894c7d867a0cec4804c7b868a011c1154c798302068263bc67b00e211242e74c75856e0aec0dc4c7384be27f43134c7193fa1892637c08d09be18b444c82608317062c07f4b218b462c82636cc5f12a931a66348c6b93c618e44e84c6993c631844e84c67977a319631c85b698c720bc4098c618b3a16da628cc5113ba18e44e54c5f879a1d0262ec9d112722e0c4ed4c5b89ce1b4462cc0890b1d315e017802d0629315604380830b1d314e37386ed0c49014604d805098a318cc32189c8980703b448748a982c6147a2a5c54b0ab222a2452c019114923065c487290c86251a45ec7090bc222e6293832a916b189c458c5cf112b06d444a48ad839a291a454c5510aba226403848a581ae228618a8313051a07ba44ec49b084d226631282850c59225614081ec9123072c520401f90de007a446c85b1121222642b888c910b213c444487790ee2212440c873110121fe43d887e905f21ac417482b90a620aa414c8471051209e41f88269043219c410481390c6204a407c843101d2036425880c9013217c404408f9076023a403c83b100d201641c8804807b00ac01e4033906200ca3f1c0210fc520ce0178c0280a300ac028404f8056013a025c093009501260498048809b024c026404b806a012a024c0350091013601a804c811f20cc0474017802e023a00ac015011d004e009808e803f22d400f48919142007a446c89d003d222644a801e910b22f400f48819172007a43fc8c1003d20be458801e9057226400f4829911a007a413c885003d2086456801e902722a400f480f9112007a406c891003d2026452801e900f220400f480590fe007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e8fc720bc00f4087810e007a01fc03f003d01763f1805c80171f8c00547d38fc61f4a03dc80d00f51dfe406877e8ff720343fd47f1901a1fc23c8c8210f211e0641087808efb20843be4795904e1e523bdc8270ef51f0641387c08f5b209c3d647a7904e1e9a3c4c8270f1116b641585ac900720ac40947f790561fda3e4c82b0f911efe41587be8f4b20ac3d2479f90521e7a3eec8290fb91f1e41487c68b5b203c2d6450b900e142a3cfc8030a151e76404850a8f2b2014285407b8f3e01ea3c8c79d00f501763ca805c8f1f1e3c02e47818f220172005c78100151dfe3bf800a8efb1df4005477b8ef6002a5fbc68d17ed28be01b8a2e945b00e45164ac5813a2b125eac04317a92b4e3b38ad2989f1a1455045e58b46179207ac03701e90b2604b82c88597025c1654199812a0662066c02501990b1e04b82c683ab009c0ea41d1804e07420ebc02703ad074e01381d2841300e410444638076118a233c03b08cd119601d8464887f00a421f443d805210f2220c0290881012e011804a8093008c02444f9813213e2026c0230099032e01280ca98070a046014c098eca3022626c34b00a52fb61a38bec979b02845e64ad980622b62237c04308dd11ce021847288eb010c23a4471808611c2028c03d00a113fe05084fe89fb028427e40e1805a0382071c02d01c5039601680e485c3027c17042df813e0b7a171c09f05c5069604e81a4809f00f402741a1813a068251bc043146d03f601f80fc81ff00fc07f42178082085a108c0410421040601f8100889700c422541a3813a068a10ac04104290866020821884270104109444d80621132228c03108a107ce01781f283df00bc0f741f1805e07c20f6c02f03d92fae04e8bea980f00b46034bb9895e2ee21dfc031077d312e0ed81e504c531160b2856d00de) (q (ReplayFast.packedGroup 6 0x293c4fd887105ce0c1c0df8d2480e7031c19f85770af20b9c6a0807305420c1a6a0c0c7067e0b9c6778a55060e06fc6a08037006a0432527c099012a1662111c341149e088a6c7c34119e136363db8cd09b170e2c395827106d1361e34a8cae9b0b0f441e789fa8b7b16f44a98d871b0936263278890996b0bb465a4d879a92317a6c2c5bd1afb35f44a94d838e820f3c1e8872d0e52164c5d2838b095228526bec94f18be247c2b9894319160f3464281ff1af9360625684fc9aff232c0098017002a20a26bec715129135ee5d287971aca1edc2548cd09af31c3c4d44d77933a1a344d0417182e202ac0974d758e1e26da6b9c299045135c62768459090535be0ba816d021d35b60bc857113f535ae00a880e9ad300544404d67814a14242964d6594262e944fd4d638d2e275a6b0c7b913f60664276859680471eec0cc4001804a008c000810c9abf124c27e4d5d890a23526adc7b5025d002600280090a1535660b685949aaf283457a8d55886a26522decb890b79184e309824c94fb15ec53e4d5389a214aa69fc57b153134ee327864d140d2e962bb8ba48f3f1e5c69f89fa8b7b1e7c2de895312a234ec2ad89409aa31a1c39f4d4f8b3a252a6a6c94d0d1a25226a5c94b0d0e25326a4c5730e1e250a56acad50e6d34ee69d893c9a871e5c4fd8d0b0a26144421d843315ea02fc3bb4d3b9a8634ec4a84d478872120269dc73f1196211c69d869f1946252a69dc7410af234ea6a2c59b1485350e4a883d1079e34ec49e4d418f2e27ec6a08d0b0a25350606280bd1a7f2bd421787769a77232c4238ad7128e23244458ad115a6328c317894d129616743438b11162e18545a48433099a339624487f713f532f62d0859f0eed2f062b98b508b7b32f42de893713de2f04672891a9a4b2ba4685c5030a0a1dda683c9e714ba2762672c0c7067e23e445d82e7060e0f341504cd7836e09825e0c93706662f02662ca7f19c92f0649b887511f222ec0818a4f079a088a527ccc519e206fc1508d2507a20f3c39d8bc08b7b32f43cf85bd149d325628089b6949f24e452789ed0e1e26dc28082e7130223fc43d8ad70ac22b444e8866713c62cd62ce8708949f23fc47e88bf10f221ec1a08d3513a22b5c4c045bd966a16f45278c8b1269293e19985bd85ce293c2de8d0b149233c46628307018e34ec64a8d0704460f441e78bc10aee1e5c3c287b70f9a2bd40cc859909e213d40258cd697832f040cc859484470b9c18380c7018233146788a490e7e1d042bc8577054a34343cb89fb0f0a1edc3e68af50f660664097859906de13c427a81af00960b241114d3b85ce292469d8d351a7b00d401c82269a77024c04b822a9a7310e4288870314850a9614d82a50449342e01381cd037e07246788c951a0e3494150873b07a20f3c5d28d0c9a0f20c443e8ad7114d0a863a085770af21cfc67881bf004e0b9c1504c959072024456b88e4854334cc15085030a221df620d870885431df43bd87b50f3604bc15045bd85ce231446388411086221c56b892d1a0e0c1c64a87030a1e16f43178ad09a0f231c4218ad7125a221c42088c51a16071c6838d2485430a841b74d378f2e2bd421d85169a4b33c439e873f0af215dc1e78d0d8f2e1e6c57a842f1a661dea527c9231a1a15e42bb88d311a2224c4268a010e7634d46928a4e9a6b0b9c0e68ceb1929293e67882e70e6e0e0c1b58369149e34ce28280c10a2510be281842f0a2134b61738305018222dc47a8c9b8652304464d80f49a4f144468ec4290b9d3456278847e9a1b0b9c3a083d1079e234c468889319e216545e081991a2a349a5e0c7b70f2e2e960018592966b34341998b3496cf1b6c27b8988966b28045b38c5f0ae6347459a8d1b0ac22b4c3338d2d0d0e1c3c4d74b6794022d646868b67174a15845e04d31887216fa5e0c84f14ca199c6904ba58e6e0e0c5d24b67837607346988b670e6e0ecc5ac8a190062218c2e88bc10be221bc34688669a6307345ac8d311a4b34a456a8d290ac229946924d31839a06ec4ba8cbf0b9534be34689769a5b1c3c4d84d2b92f22d244bd4d278e6e0e0c5734cbf92ea32fc2fd868d12f52d9e6948d2711ce2d9c33088f30d0e23ba694c8630cc219ac435868710dd349e2b08ad715a634963338d2393961a1c4e44d2192f2347e343897a9a3b1cdc1d98b591432346e387885a9a331c3c4d54d178dba1b6c1618c809a2b18bc2b0884f1432199c33b897912ea344e2ce8d11839a16e2686cd0d0ae61c3c4944d0f84aa189a686c73d1246341e42188c715a624cc3438d069a17210c46381cf125a2b5c4914d07994624c2678c2e7070e03241824cbd8f3e33c465e8d0713dd342600b80130081341e62f8d058ae60b9c500873b136a24dc4f58341064e34060ff8d009a07011c11444a58c2e129430e4d018e2a276267fc65919f133f633285ce99f7011c2424cf98bde172a67bc64509ea1b6a67ac1cd168d33ce0e685be99e31e7c65e89ef19db317c2b98ce58e1e26d266ec9e70d1a276265ec55b197a249a527c2a1149d32f642b88db197a266c56b896e997b215c46d81cd12de2b4c4d08b47133e328e2af856119451e7e3cf8944994316942d38a2a991f1a1c500479f938a1e7c647892b19ba32f42bc85771332217445188e1138632844dc8ce513f61e6c3cb87b719da) (ReplayFast.packedGroup 6 0x1c4c42d8501111220242ad8b8510ed20ee047806900ce1384273883b00ca0f744f88e318022003c0068e309cc30ac41704be187a22f8272fc34315cd39762538b4c9cb705445a04e5989ee214a72bc6931cab15dc39e4e5389ee20aa728c1c71a15393e10782d1057d39361c4872a9c97284c724c9fb1c8f0f4c608873e9c7320e441880210e760a9c5bc8e390b29391612e86269c8700340078011101139062808e369c7f16c43944e3d948620aa2d8c7090b62144271dc1970b3138e60b68a149c6f38944444e33805600bc7194e358022003c0068e249c670b741214e318aae2022711c011001e00347114e2f99be1ef40e84e2d8b3e16845064e2b839a0c1a714c08b08e1389e32d86249c4b156c4044e238b122022710c1ff101d387e008800f001a38762c388089c37190c00f4e19887610cc5034b3b839e2cea70bc6650cc601c270ac1ff0b4a0cac078877a9c2703741894e1187060c5a707c45f08c228aa706c3b7077201c2522c737076e0ee45224ab58e6e172c0b28ab49c17260438789b70e1a276c172833106ae0d5448e893916f703b45bd4e098ae22f62703c15906fd38161aa89809c070dec1418380853b0a740d7824a9c030dec1bf82b5153937fe0f485ca9bfb07a4332866306220c540b08070940b071c5024dfb871e193c3954df98b420ba43844df58b361a346fa85dc9bef00ec6fc4df58d1a1cf42678df700761cfc6fa81790b36190c6cf87830fe616dc26784150ae6118a6fcca131bdd37de346859b0c861b6c23b85b69beb0a8c5464df38e120ca419385a501d203ac5164df18692014a07ec18301f937be2678ded82f227ea6f5c32905460caa22ac50708aa14ba53ac51f02ca29d2507c5a3141d37a600a8017007d379e2248b929abb02640498d5c9bcb0b6c37e4de3859208926f0c1ab04da0932308c3690c221cfa6efc421089937764fd8ddb997a1c226ecc5011689375e2d5877a9bab1cf45a4868d13a5367e04c8d9e9ba70f3c6e8c6950e7d042633a81089b9f10e45884dcd90b6237c56b89a89b9700ec01b852e9b931e140254dc78456089c14b82c89b7f000c26784829afb11746a4c5dd0e0614aa20dcd7d0836254c6a48dbe9b8b363c6e08af51b8719243944dc1871a1cb26dfc41b12a61d0420d83cd12a536f616286e29b5b2de46668af49b1f0e2c6c6c64b0e5535f620d8d7c9aaf0e2c3954d558452089c13982c89a6b19043954d1d820e08a2677c2ed0652326c2828817814a144a32ac5a703f2177a2dec423095e113220dcb8900e616f44f7841b0eca260220dc073127223f445f887913da0d046d689a7083634d44e8450f8b2605bc2cc441b80e627bc2de8db300e627bc6d68d8d127227b44d38d8f19de0b9c2de87311a6624e44f4834111fa22fc43c841b0caa143c6ab46558682355220dc5af11fa21e44f18d1d0a1e1c24288841b0852173c44a86270d0636e43c787930fce205c21f8655160536e627a84ab0db5143e06385010a1e36e46ddc4f7132936e62cc816f03321edc405857f099e11fc4ca4d1d860e145c0dd8d1c9aaf1c2428885ab0b52355a6dbc5ab0e11355647e88bf10f20c1c28b85131aaa338a6c6c0730b7a36cc49c89ed134e36346c78cef06820b9c4f488fd10f234142ca859309ea1e043dd819902da0ca26dac5a90e1136366c7834111fa22fc43c82e7018e0c1c4c0876713d236345744db38ece26026d8c4551b4936be05280f49b5b01cc4f78dab8ab62712511c1bb144536a651889949b4f112c2e74da58a0e14aa039cb8900e5368e162864b0db9368632486da9b3f025c3704c81813232026cec5010a55366e27b868d0db536666858708998b13dc370407380e60f3466283cd0e7e16f403987630eca25ec346870d12ed365e32c85c880e72e240394d95912a18aa6c9c0c91681363667184f50b2535060b583289a5b277c2ce89cc9a0b16542c9816b033213d464b4d0189e618d436d407380e6317a654c0470901088e0cc87910f7501ce039822313d6156c4e042239a0a01cc111855b1255231627b84678db61b8413b82c68447088c1a18af914aa15cc2bb857900e616f467783cd0e7e156c45188e112e61d9c4df868d0d2a32043cd87ef130e011c24184670909210601d80351952225a2d6c96d0ece263a1c2c3cd054307fc642422380e615cc2bb857905ce16f45278223114624ac4e18341079a28044b98c9b065232146088767000a001c05280ad03fe27ec1c289be844715cc2ad8937136a0d041e68d01190901ce2de8c5f05ce15e42bb857300e623144208887126a249c64583cd140234cc64d8c851822031c57489fb060e06a468540738aee15e41738223067e01cc4d288d91136268c67783cd140225bc57c8329190a30443b380e903ee27ec4d087b30f921a1c097824d06dd01ce527807313d60f341508a0080e715dc2bc8d41079e01ca111c5730aee15e41738223134a236444d89a306820f34500896f19360ca46428c110ece001400380a5015a07fc4fd89a1070b0c1c3848687039a16b2111ca4f0ae615dc2bc822313d621c445b83cd066628046968387070a25f43b389e50d2a1e5c6408d8c84470b9c1e68223006e00e41974223868229541114d91837e0c1a692c6610b9d2be6173838715f10a864be876713ca1a5452780730af215dc45b833f018e)))) (q (q (ReplayFast.packedGroup 6 0x203c0968863080a217c43b4a9f8d3a1e5a42fc031005e01a2202c011001e0034407812d10c600c4008800f001a00bc2e7862f0cd634a400f8e590db504b61b18011001e00340968877074210143ea87b7039a0cdc1728307060605441cb805b04ea09f41158d1119e6167c2f5885f18f611f4668485f8fca1e1402580c708791016006800f002221dc0e6833705ca20c401083070606101468885a10b3e28340608e36880b0544006800f002221dc41c80210c5e09f41cb87db0f26191443782a98ece1cda096c1cd066e0b941b18839004237ec1838303072214d45098af50f1e1f3c3d887e70bd6101406380bb025a0aa43818d110b76190c20c843d18f6303c16445eb87aa0ca40bb87408a6b19343944405839a0cdc6fd802105ca0c0c1c888390e5219343c787a7060e20c420280cd014a37ac6bd440599d216c2154c2e5106200843848df90b3e283407480bb015d023e1c78d8c80cf0f540758328805700ac1fe887b011e0cdc1728839106200843968729185e2fbc5d2838f0c5e019c431864d1c95023e0188011001e0034017801f170a218c034cc250e51019e018802f0bfa1742015c21b066e0b94363836307fa21ec008800f001a21dc015882700d238d442b80c715ce144c28b830717de2e9413c80670faa1ffc1cb8059029e1664088847d09f101a6006800f002221dc1b18e37066e0b940638ae7060e2ba45f78279174a019c3c287d500d2065c1cb40698b32044427b804c80cf20e4418802119be1e5c0d481ab07a6303c60882a880cb0e5c3c087d880570044007800d06a62b0c00f86c707420cdc172871900ce0194016802b005e14d408d8191033a01a416083f905a210141bd837904c6023c5298145093217ac11f86030d7e214c42f86248bd70b04008800f001a086435f86250c5e394c37140698022003c0068ac3003e1b1c1d0806700ca00ac034802f0472090c0fa8327078e0dec1bc81450566098c047821909321afc2f5885309fe2a7c2744ac38d8e0e84015800f005e0b74719884b047217dc1ec821890971d9c561453586a61b1c1d0833705ca00ac008800f001a00bc073832906560f1c0fa837b0472060c16e8101003e14d40c88e530b3114d6016802b0a6a0492363c3fd10961b1c70e8b9b107e21ec008800f001a220443b8e6510520cdc6cc83cd107220c453f8be10e7e2a0c6774d99801e00340088e6510520cdc43d83cd05da00b4015888900e60d4c19480e70242150453f885a97370044007800d10ee38dc43d800d001e004443b8881067a399441483cd05da00c401780c7064e2e6c71188630cd633e42e888210bfa38825cdc011001e0034440882910f60f34018802f003e29746cc841b10ce2e6c4314e23975e214a6ccc0c7067a0f341768839106200841838c5f0e7e2a0c1948327035205dc60880e913f632f46cc4e1d801a003c00886c710ee3994414884b05da20242ad88571c3a0cd441f8d1b1c462f8a70ec00d001e004436388771012156c42b884b05da387468d8e238a0200c4008800f001a00bc386871f0b9a208464888629c3f15cc008800f001a1c345ab88209c3b003c006801107fa21ec5f1882716e6212c62bc3cd05da28825f1c02d005600341ab870f024a04840ce810096e71c3c44646c790960044007800d0d8e1d7e5c488288d8f00b40178a79062d0ff6008800f001a0ff4363875e87e70c541f983169077105c244475f801a003c008875f10ee0ff438588810e26216c718882917122034721872d07062dca3afc00f001a0044732882907fa15bc38887131042216c70f8e23011e0a5472082e5107220c4010852d0a5603cc0788e0f0d93169c38446c787be0f8470e808e87fb1b1c016802b0022003c006802f07fa20a417286c90eae0f1c1ef83e10e161c4c440871110b6040462b882104320c9c19481ff01da210c41f835304720fe408d46c9801e003400883fd10520b9439c8839106200b4015875d0ebe1d8443b8881003e315c5c487110e26208442d86c901ce03cc076883f10a628c427b85250b3220ec0c88bf702360c9c1a98e208d9320e441883291cd61b245fb846117c539ae2ba8d589cd303cc29643fd805a00bc18a831707fa0fcc3ab4e31805a0044007800d005e1c4462b8315062e20841a383490736203c413884b03fe03b44f8c2ed065521ae3c087d907250ff6016802f062a0ff418b46c78022003c00686c70e262232363c6c70d0620ec3888866907720e401088531afa11742b8852f0bba178c2d28a2e8d9320e441880211bd60ca43c887970fc237141eb46c78d8e1a0c0b38703107200440078021001a1c44389882110b6142428385dd0bbe118451646c78d8e023435d82b70d8a1b24008800d001e007c034849f10760044007800d0ade28c441546c98d8e1aec15b86c90d8a21ac4f88e31002200340078cb3104127c64318011001a003c4f8801e8d8f019c007808f0d72139c27086c304c620ec3634e6787420de2732c02d005e0ec418b4c5786620cdc62b88469c630044007800d05da39941ee880c9077019c032803100d200340178e3102860f741bc83a10cfe173a363c08f0d8621ac008800f001a1ae400f88630d8e20840338263107627c47334e658022003c0068e649ccf0044007800d1966399617682e5101a211c731c39b06f127c6008800f001a) (q (ReplayFast.packedGroup 6 0x399655e872896bf2d7c5db88eb0a4215cc29685310e7a1d047328c05980a07d445c4e6f986223ca5afc573176e23ac73785ef16be23ca738c345008e0432737cbb70f15399604e809b00fa0cc419e88c3199f048c09280b102012ede2b98bb711ae2e4643e80a1013e024441b845d15d614c46a487030a12141c341868d0d2e1a843a085e111e623bc0ba8659199e2e4437d4bb791ce2edc73288fa9cdb13e42cb4e658ae621f4048883716f21ca45978d3f14fe193c32686a31cd6285272cc5bb0e0a0c1a729c663088a189427284269c970b7437c4e43874e0de2720c6310c2922e638388b89c7325ac51a89629c6f058c56c801b01c5389612f862a82c30c5418881611c4938d61888e3387460e940384e31862a0c442e585cd02c212f4712c29100e1388e1538573178214040ba852b09a21fd2710c25d0d8a189a70fc25d06f20af43134dd18532374270ec37b0702059414180709c2f12fc0b280709c1b054c0a24b1f8c9a2c7a6fecccd0b261654276814f142937b601480270b7d37a636382ef0ef5369602e88190ca136664618015002e004c4134d8d85ca324269dcd29064e0ca40ff80ed122534a64d682a112b5291620a8da4801b00345224d1b801a3832684c00d1bd10426006810899e7003470b4c13801a304a652c00d194933460068dfc956b003455a4a75801a29d256ac00d15a9328e0068ca295a300345684c83801a342263bc00d18ed31ce0068c7298e300346414085801a021262ac00d18a930d60068c708a9700342a54083801a020a01fc00d007d021e0068086808300340204043801a010a562c00d15892f460068c34978b00345e8467b801a19ea54dc00d153527f600689fc95bf003456f4a65801a2992570c00d15c12b5e0068ad694c300345304ad3801a2b4a50cc00d143128f60068a3c9437003450d4071801a01c250bc00d142d199e006866696d705940ac837c8cd3055c0a1441784d20a4a001c00d00061d7443f8b6b003e020c0428bc5101a0fc420b866917c63344647882e99a321fc313868314012f8e14082608cd30ec45f18310882f2f8c1d88311001a2f8c001875d10fe2dac1d88085100e19a41478313082e204c0f4810905c2056c2034bc597c6000c3ae887f16d6007c1d8805306260034041880702c633441e38a7f178933460068a7706f205141408a1897c7000c3ae887f16d6007c1d8834907ee2f8c406800d14ee020c4038cd102b205141bc8a1905020c5a5e2ca5d178a2232668c1631c4a038a001c00d16d60ec4042800319a20d1c170828b0e6d3346006800316d60ec404288070e6e19a414584bf05c201c433e816303d20c62001c00d0762000c4038cd118262dac39b810919df12fc33e828f0621000e00683b1100e3344609882f19de0f1c5b5801f006620143f18331068e0d2440788270e6e18bc0848003102621fc1ee880d05da167438485b90b6e10646428329043a07040fd80eb015a1b743bd86890f3533be1d88409081a0d24668800d01060682672c15f0341318e0ac814496d700344038ad310112a7619b8b6a8cf3131c6f64417803e16bc33c882f0d0e1cfc1e6880d110a0e8454e4003801a19a4417862f100e00cc4028cd102122994409801f0b3a1a1c36d8c63147618545a4873f0006129c14f841702f23392668c561101119a600688070cd23342670c313062e0d3c0f74cd194322022612c16306252f8e55c8a01111a1a345e2c71510412a760068085153a2bbe577873e841306bc1044b9b8ae6164a502c43b086628125b9c6ab0bd9281e29784cf0a5922465208891140d2b9e0fe82a50bbd2b0e0e58a078382281a43dc1c705d20c1a431c0c710c521ce300872490df1b047224857808e215a109cdf5003d00b610982bb0059219e20584070de61daa431c1cd1c561c14521485f8d2e1cfa42dc7850091215e22b848090a71404297484f8b4a169c3bd484789ce1892421c16d02de1d0241fc29d09121872363c2f10a0a1c222fcc599098e13e22a1c3a7062d0036006884e87fb150428f40319506326a017c4cf0bb900b6159862680571f14104402184ba0f8c1c040118af61164295400f82fa0402006c6c7001a003c008802110ee00ac439802f189a20a41fe887b006200b42fc8be3104e147c008800f001a150c42b45f98bf2346a41cc0c71c5517e6007800d002200bc62688290bf220fc2a288571c3e214a2fcc011001e00345788e368043003c00680110d8e00ac43983fd10f60084444800f001a00440178c4d10522f1429f885b0ae6214c6668ba50e5a29fc597838f1c710086007800d002200bc363802b10e631344148021104e150e5788b7280430084431802b10e60ff443d85f90a86214c42d85010ae600c40178aeb19c2219a2fcc02b17c621ca010c00f001a004401786c7005621cc62688290bf220fc1ab885308720084421885f003e190c2db88318e062bb2010c43905ca20e44188021066607345218e2b19e616842cf80c9018234ea2fcc00f001a004401786c7005621cc626882905ca0ff443d8335018e211c43385f91c56203a2fcc011001e00341aa85f91c662e1400f48479bea21bc423884306aa217e3008e32908f166c008800f001a073471e402b8d8e00b4017802b108e0e6c18b44059a1627ea096c687147500ae36383fd10f60044007800d0056) (ReplayFast.packedGroup 6 0x11fc38888eb08ba146a46fc337060902ee05d8306813b1ca443e8091106e23fc617809d11e613dc324864b1cae39ec57a85790f2e230e6e88e90813b23fc04e88ff0e5218bc04d88e70142027c37d85ef11d62e4428d409d8d062cbc28d407d813a237c5d8809b11ce01f42e48ea911e613dc04088ef0c5e1a1436d409d8136239c03e85c91d5223cc04088ef1186027447548c380fa026c47385c91d5202044798c4f11dd01f604d88e71d42237c03e88f70bf617c447988eb164611742b9868d1a9101f675088df0136239c03e85ef11e61c4461888fe903f179c313409d96622c3a03ecea111be026c47388eb103e23cc03e8c4f11de173c040c09b11ce18bc3308ea480fb207c38c86090136239c0f48b711d42237c475845d103e23cc27b809b11ce1c6430481e9090608cc2e181bb172223fc040807f00fa35fc38c809f013a2a741728383060e230c47d8a47119e234c1ee84069187238c2ad85991d0e042c461481f9d42237c475845d0136239c36a85fd1d52231c19d8b910b9e06ec0ff887d106e17842f187030e0a168c2d38d53054a1a9c70a881e9723026c473857317213aa604d88e70c5e19ac7524ea78d062bdc2ef4ea58e5223ea73dce5710fa024441b8b790b2e1cf450988431cf53a8e00d81429d43148428d4e878136239c2e485cf0466151c7434e9f818e0cd41824e49866a2d6a6b0c577153132e606e834d062930360f48be7868e0c425c5c27904ea089259fc27518f508460d9821095fb1da465c409b9716026a1e1c1b503dd026e04d88ff07862cfc6b083c3013623fc57e88f2961b10e4582c1bb0a2e02e418c47a384be189a1e1c8f70f46230c04f809d161a23ec58283c311a60d24456cbe708210f0e469809b11fe020403f807d1afe0cdc47d87a311860f0c1a988ad118d0f0e04f809d00c2017c1e18410915b2c1404d88ff115a30343954b05813623fc3218b0511e5388e32187748f472c3447d8e2311e6026c47f807f00fa02044698761160a1e8c7248d7e8f47026c47f870b11ee0cf458688fb013623fc4698e2311e61d8457988cf0f4623ac582809f013a1cac1c1840d14e20f1c15088c695e70e6c5794e8f8f2e3a2e2308e089c93393439588cf0706234c3b08af29c472c346b0cb8511f53036467838315e52e2e04d8b228fa71fa43e982c6965b0b941954ac788722e2a544c0eb021d201e2d081a90b711e8e587809b8136230c3d1857715321cf447584d117b21c5446f47a396b223dc040807f00fa201c6bf809b11862c3447d8dfb185e024441b87290c9a284c3d147ab8d461cfc1518e968f470d0c43e809105ca019c724409b91a6020403f807d100e35fc3d18b2d05ca236c0818b5911ee21f40488837066e2fbc04d8353118e073418380c9018233a43848cbd0f561ee407a81991bd62a244fd409b96b223dc040807f00fa201c6bf833711a60b9404f809d01362b1c0dd81cd118e08e40fa832706560f1c0738407181a046a596c8db0ae62d4453f83210a0215cc43e809114fe1cf4384859b0b3a2cb471147a3810201fc03e88071afe2d6447b83370f46020403f807d100e35fc5ac88f711a6027c04e809b05ca2b1c0dd81cd118e08e40fa832706560f1c073840702360e0c7474ac785ca027c04e809b153a0c1c1c180b9080e2b1c08d47a39d16150446f857316b223dc46b8db10a1a040c040807f00fa201c6bf88d310fa024441b8353118e07341728a9d060e05446b380cd0f461e9450681f7064e0f4c1ea8d609d172d6447b80110a35201e4698b0d11f61ca43968b7f0c5e190c326864f070623bc4798e8b174a3a7c19883f7068e231c7508807119d3a865f7887d012220dc6e08a0105da2bd460887969d3f234c04f809d080e0f1c53f851a900f0de450188070c4a1a0c3558b5311d5201e03f807d0102201c5e14e9d8692384a74dc59b0b6d308e1728c22984f309c2884e9989521662403c49b100d3a5e2cd85de9d2b191c57a480780fa017c403801904be050a403c07f00c2201c0a082609d2710942384e918d2a1b82747c0b9060a03744654e8d8e8205d42964e8b8142027c04e87290e5a18bc1c186fd081a1a0c5d44e89886a1442743c09d0136017c092812301620392742c5c90b9e08cc3044e838d2a306a740c64b0e5609d436e4d5389a6354a73fc1e3062d2af62148abc9cfb038c18b44c7898e134c36d4e7b8d2a27ea596c5010a5a21f4048873d0e821a543498175165939e60ca85949cdf028c4034d9182820dfa5dbc6390b712d8e3d380ca96bf086411c4b058142027c317863916092bce04f809d15e50f0e20783dd07851e2e1748d9080232edc475878b002217bc47985f3118e2d7c07388d710fa027404d8091106e03b407980f11186048c08e80b916c615cc6d88a7b1bb628aa5b1c33b16c5376e1e986950e852d8e03f807d01020bbc46983491b2235fa008cb5f01ce027404d807f00fa020447385730e820044383831d01da230c4698123023a0d241a980b916c635fa008c8e70ae6235c5af87410e7a0a9c0ba887d01220044596c9fb10fa20dc07883211bb51e2e5db878b165a23ec46b80a1013e1ca431785730e7a1a0c37d8e6e9cef396c5094e7588521722596cb2d0cc219ac4778b3111e52cb65af85c90852039c04e809b15f6236c2808515017204745964e738852))) (q (ReplayFast.packedGroup 6 0xc4c1a483471b32203c78c83cd1dda1c44389877316f6223278cc013002e287c5108f18885f05640368e1d085e3bb41ee851a885f01ac0b2815906fe098c0368e1d078e005c394873f0c5e1a0c312849d00d605240368017002600cc40287e306c604e450c855d1c3a058c0b28a8b11120f1c3a085770af23c5439f87290e5a09f421785731e3320843ebc7151dcd10be35189fb0fae284c1c9842f05ca34cc78bca2d064d3c561988337062620a250ec4931439084e10988129e2701c42498c349e23189c32e89fd030738cc72040b5830602d40804f0f87920f2c4fd4f0d83d23c2e1a383189e1307f434d85de9bc707e46f14eed802a3bb2783c2dd0bee0902782c439162e28265218d330a2e28242884f03876e19cc39b4f018dfa1bdc155827f0bfa0b7a77fcb4d13513bf60388ecd1d9d31be0ed8c6e9df717f425e4abd8db62af423f4ef99de6037425d8bc51a363bde0f283189deb053404a4ef381ba0ff256fc75b15bd345e617808f1a2d3bc61c48c1c9153013c11c40e18a3e22a40704eef855e1bf2776c013002e21fa775c7c10f1d3ba624d8e869dcf005c009801511193b963c2804c9dc712fc0384ee182c6038a76fc345008e089a76ec28705c13b6e26b846e9db307ac0b085ce9daf01442a381209dab12fc3b28ed5081a10240af835700e20a145f5837c9dab12fc14580711da705641bd4ed186aa102420582d702be01c254fc69f153d3b3e06c83128de71bcc37682929d9b0ebc1d6807098170ea46054ec3867a241a56fcadf1d863b2e39b85631a353b261d883110e6e0a3c33ec4bf0cf93b1e3b28ca49d8b076c1884ec38ce2346a760c6b90029096e12d80149d7f0dfc0c281449d7b0e7c1ce80709c2f0eac1d4807096130c4458483168feb1cfc54187f48023004470b4e1d802238720b0c01102c138d60088e349c630044718400d8022003268dc0111a350426008810899e700446794c138022304a652c011194933460088cd0956b004455a4a75802229d256ac01115a9328e0088ca295a300445684c77802231da639c01118e531c60088c70986b004461a401580220052009c0110025005e008801697a300445e84bc580222f1233dc0110cf52a6e0088a9a93fb00444fe4adf80222b7a532c01114c92b860088ae095af004456b4a6180222982569c01115a528660088a18947b004451e404f8022013a51bc011146d01c60088070942f004450b46678022199a75dc27d10d5318e1bf8379030a318a75cc5030a0a28b275bc1cf148209f41814eb5802215742ac8070976f16745db4eb38022346c39b828f062d35a600880171ad12efe00885870b122efa758c011178a19fa25ec01103d237fc2e684bd02c13abe58d8705065538ce0088e329d5b0a34755c16507813aa6148828f06313a9e06c834906253a962b98501165e1ca42888b790e821cb425582a704fa3592750c0110cce189a6b5c011002e35aa749c15915f5061e0c6818689db116c27684829d23166c0e685ba9d0f18ac31282b704c139ee00880150026005c4064e6f8ea21892729c0110abe158468d8c1290e700443b28ca289bb0d543b4887282571374212849c817f007424b8262815f284c3bb80bf025602ba57dc18315f5390609c837e9c1f1a5c4a54e0b83fe08140e844f389e610dc23f4def859e1bf26f4c1f51d2d379e1f083df1afd36062808b129a13062405b4d0589aa3602671c3cd05da0cba66cc0f70105335e20d893a993b37d44a64c8384fe0b7a637c20d047d319e146837898cb1a5c54a4be38b3a31925d8c2ed12752e76258849e972325944af89211c4625825c6c95f039a24825b8c18907cd2d662ab815902852cee035856c96672594321895e95f702d40a14af788722e72579c01100263422504c503038e28221dfc3bf1587155c0ac84bb0ad92a2e0088015002e004c43b4a0583762a0204ec011013923de3818c9c9073086c47b433f867e20e2039c2f700e51b363068c668d9718f459d456b8d96023436645678ace01b42b548ff994e341247dc7051bd123de39c841a91e7009c56148ef804e2812475c03b1c1d122e0138ce280e71ce403942238916394a04ac0950445239e4328cd891c7167472048db8cda379a46bc4e718dd234e2d18b328cf3026433c48cf807637ba465c70b1c15231e1598cd690fb13747494837836a2f8a07ec0b501f91dce00880150026005c410451b8022005400980171109028606980b6813f0044545409d802a320a04dc9a513de2f044da40918b462ca2008c01111ad02061768cb280ff0f34642407d8172145a031c80313f500464698b59002101860ff805f8b462c92008c07d0852004402f88e311e5017e04e88cb0136239c03e805f088e236c47d87290c5e004443e80a1013e024403f8061106e1d8437e870115e62e343418af70d5a17142fe88cf04ca23ac47788c70c7e19046e085dd1d4e195457a845703ea28340dc8e6e80bf236c3b9401191fe020447f809d11962bec479801107620aa2008c8ff11ee01f402f80630a3615b428c801096471cb42ca827d161f210c6fe4afb89ee2e6c28d409d813a236c47d40818c5e3aa404088f319b623ba46dc07d0852146c57d8b4d11b5027604d88e70142027c394862f013a2c3c47987610dfa1c045c685fd11d6231c0ff8ea6961f01f421488e389ee) (q (ReplayFast.packedGroup 6 0x1d9456b4fa3831a40442ff85f10bf615b40b181651f460c641a583e89de3405c5268fdb202e3e6c1f68a4d031a15bc2e283c70b02005c25a82b5055e3bc450c82930e663bbc7dcc741132a28c44f44ef1949a405c80c8f9b0ade0f1c80d8fb90bfa3bc280dcf9b07da111c25d8a4d0ada05940b1818d0b02005c15e84b52032405c2e2831907d20d1c7a886089fb706347ed43ed949a063480b83ed0e1e3f6a1f6d017149a06347ed901720322b642ad851d1f3629342b785c509760f1c2c084b507da18241f4900b1de10fb60c683c70bfa0fb41f98fb8a033405c526818d0e2a3f6a80bc7531499405678d900fa01e404e7d58728a02328641f483f115ae29841fd82b505253fa64d28501136929367f48a4c9fe7267c7f989a6a01f2e24806c94d15ca252a804ce0f14013fce42f899c9f67058c0b28316949b3e6c56c8a4d201214642ae83c71f663f642388ff31f853f660458fd89f873de47e14fb38ab614742e283c70be60fa41f9841b12c625a44b28fb312d540265268ad90a3a3e6c2e283c70bfa17bc7dc83f307d13ee620d896312c2217c4b54a4d95b23ee4389870b0e223ad42ad851d1f36171425d83c70852182480483df201640340228f1b1ed229345c48ae512c5403616b8f1b0e5a0e0c1498269036e08e419883531ed20b945c4832912b603b4482500b9d9a3c32804cfdf07ce0ad415782931fdf0e0c7f14fe193be26cc4c889d7189e27927dccf9b15b23f7c2ad8eb50a3a15742e283c70bfa17bc2fd87131fc212d437a808d09aa0f9c2ab814307e60064134829307063ee4645872d1fdd3f8675a900907be3f947f050099fbe0f9c15e82af0e961bf2803c71308e5401620d89591ebe14427f5c959134e01cc4a04fc78eba2b5a7cdcf9b1fd606342a88fc71fce27e4801c4e7002d40064da8ab913dd3ffe4bf8ffd92aa1cb47fdc38912792dc66878e6f1eea15541f38b71016e020a7fccc8d12f93fbe4b489d9054224da7eacecd06253e6e7ea856f1fde3f742ad8f9a9fef3dec3948f2087db0fb43b68eef857a3bba7eacfef1faa3f7c1f84fd5811a2ee47ea8fe69feb1da46f24ff39fe214f45dc81891fb13fc629e8afb0aad3fbe3a98fea9fdb2a2c00b8015002620bc5f188129fd73f9c7f4c01b08463f4a7f3c4bb08993f963b086b91bc93f8e396897e9fc33f7c5dc80131fa53f7e04581851772155a7eec4bb08a13f6e2c78fd9811a0fc27ebc2db1f153f5600d8fd39f9e155a7e8c9a5169a26d27e7c159030a050a7e6ce33062d3f2e79b89e89f0b27344f689eb1f0a275a7e4c5bb12e93f1e15e86249f8b29b443f4fc393c626544f489db189e26da7d9c6871f653f067668b689953263449889d3135e32a448a4fbf93c2276451a89369f7b278c4f7899513d22f3c4ed4ef18e8225ac77889ee9f773edc4f74fb993be26444eb893500c226ca7dbc9e315ca27a271cc9611c7224827dac4ff09d1352e6a589529a0f341c4f74fb38e7e25ac778c9e313d23bc44a944af895e108c2254d299a5224a27d8cecd062d3ebe4ad807312853eb606a80b6995311746544001800220f27d5c9630c6625927d4c9e30c6627a27d3cf5f12b62d144824fa39eda3e847d180731f4b258c4ab8961179e25927d1c94d129224fc5e7894a9f43106c4b54a5594aa21227a1c97910be25da62ac56f0852163c62a84e709b2110c038870d0e3637947a14f998ade3e627cec56f0b023e727cfc76d0dfa180a7cec7411dd93e6e1e38f9988523d6a7cbcbb90846021a5c6cb8d1275383e70789489f2b0cdc4a9446f884211ba689c6391a253e4e4f0869713b13e461a68312896b12d427e4f8f8026007a7c6c9f312f93e2e3b386fc9f1306ec11c4f7181663dc27c3c50119653e166fa89e49f0317147c04f8393a2278c58889e89ef731447bd89ce9f030ae47bfc25903713df61f183e500293dee4f0863113cd3de63a0873f1e6a1a3479c4f77943e24027bac2bd056a189a7b9c93913da254c1a08939143e276a7b8c15502853dbe2fd85ff0836255c4ad896112c6313c4b24f699ed225327b6c41b12d13dae4db89db164a26527b4c9491286252c627893e949b27544c78a4d13613d9e2d185de9ecb268428089b09ec7267c2d1899c9ec31a140484f339e6626da7afc95b0a0225627aec9e313de1b344e84f5b8e823d327acc08d01160fba7abc9c91356271c4c48f5588ba234a7a9c5bb0d9a252c0e689309ea30fdc1fa86fc9e9f277c42f89d69e9b31a44f74f4b977a1cfc2dd8f489ac7358c4ef4f4993921a5c4e34f478b7627427a2c2df0eda1bf27a1cdd51e353b161a78ec49bab31946ea8c689e830d3c1884c6593d227544ee89cb13623cbc6324e91939e276449b8e9112a13cfe4f7857313693cf679c8df51e7715cc4d54f398ae626b279bc93913a2276c71189529e6b27a42b989b09e6726544d38b5713b53cc64f489d516422772797c9d508ba263a5decbbd1392168c4e34f2d936e2d344d34f2b8ae626ca794c9dd1266272c689894c9e4f0b5c1494f2586220c5c1a680e29e4716742dd4f2193ce278458889ce9e3f33d44934f1d935626c458889ae9e37279c4da899313b2313c4f04f1592e225ec4b68977189e25e26f9c2e5143d328625a844a96f737cc38483d3194110be0b181650026005c2178f15101a0bb45c488851052) (ReplayFast.packedGroup 6 0x40f60f28310a07737d44bd5039862608cc18b50378836255281ac38906d940ce1e68a1ea063096c313502f84aa18aa813c133027a409c038502d930240ae5978970a05316f430386ab0c49409e6878082a04b035c44250239ee20c5a801c9b513b22bac4c94fed840a28346d64bb185ca2ec27f1cc6d13013f7e2b7842911493d6e19d8930914b3d347ad88a51f730f344b448a5879a3ee2007c125114a003c0904be39e9a2f8c7e1c96913d626d448d82ed079a31f45104be39f8627345f189de9f8731f46ae8fc29f9325a44ec8cd313c13f0e0008fc31f733ee44af4fc385da0f345ee8a01196a17ac6c58a83071a304401b8a149f732f8c4b14f9d839a2542714c2d50df931562c385891fd92eae00981428e9b2fac20646f5939e264c4ec8a93136914e60e68f2287db25d41b9cb7f12f1028625d83ed014214e42118f471fbe0dcc2e284470bf617c4385874d00d61bd41f78c090ad929b6536868d0d0e274a536c9d50d2e277237ac3d90dea38cc1d48c448e9b0f1c50c80710272155c5368fbc86e70fb429c8f4701423f742ad83731ef61c34394870f1e350dce1f680a10a723f7475a851d1e8e3f7c00e86010e161d341f7839d06e607c41a5831286e73f7475a83ed014214e47a38fdf08461084385874d07de1c3c2ad855d003a006c62a83728e9b1c6c7f1453981420fb425d83770a723f9c2e285f11b4e3ad4385901c8a7312ec05083771fce1c2c1e385f10e1e3f0a1bbc5fb089902861f684bb078e028421184211e8e3f7c5d585c50a7228641d48ad50dea005c7ce84ff0e9a1dbc1fd829306ee155c2b78fb88e9b38a43a684e89f3b02841f68f471fbe2eac2e2853914320ea437a8ad3166e0fba29cc0a11756111c1f68f471fbe108c25d8f9d0a711bd615a82af052514e61e3856d0272155c2b78e291f710dce2ab837706e60a4c37a85389f3b2eac2f784bb07da028421184211e8e3f7c2238f9d0bfa17141e3856d0272058c2ab8fcd0ade1d0443e4f9d87c6045400b84d91f33155c7a5c1590ad92eae1f680a11e8e10a45d58fdd0ab63fda7a3c4230c563dd44fc83770aae06348014f199e32266c4d08b11133d3c665a68f1c9c530f8c2c380169757028421183ed1fba3ad43a980a11fba3ad4210842307da10a47ef8bab1e32181c16c8e290e2e3ad41ce83d9078e2ef47ce855706ee0a4c0dd8f4b1e8d3e0619b89469c533f7475a80a108520fb421184210ab63f7c5d58e289e333f742ad842907da028421184211d6a3f7c5d5801d078e17dc71483d9073a0b6c00b86b50e2a3d347cc8f5b0aae13a41bb84eb052606ec0f88e9d1e323c8c79d4f199262263467d89149c531db47f183ee97570f8c1ee8115002e1bd426c87110aae2ef41bb8373103f0a4c0dd8fc88ea7095c31545398de60a4c77786e90a6f13a400b411587c60f9400b85870d7213a2050c3ed09760f1c8088ad90a3a156c75a8753103e30e43b58fe70b8a17cc80e8fcd1e3214e471483db073a0b5c149837704a614dc10c80a11756341a050c4110472339408a80a100792eae1988fb90ade40345d5853c8a730fb425d808d1f0202140a080b70a722e3a78ccf791f7530e62fe844c903f2b642ad875307da0f1c78c881f07b20f6c3048715204630e47738eed0ae63ee2811cfbb1f723cd439f86871e9f15cc4d7481f9e321d4c56c8eb507da12ec7f386090e2a3d3c12b881e9e9f3d3c810c3ef1fbf06347ef4f4f811a02247c0858f171e021278ccad90ab61d4c75a826b0a3a0fb425d83c71fce17142f78fcd1e320e7416d829304ae21f47a78f7399163efc39f874115061ca43968e0f0722407c2bc8f72a03f274c6f989309ee7217c31f869f11cd21f64a982e51ee514de43e85370aad3c6656c855b1fce17bc3a990110eda3f8c38b8e299e3238a41f74fe3811a12d47774f1987de06240c6853c8ea72b642ad83ed09760f8c1ee83e51fce1d4c2f985fd09fe1c4c239901f07e23c6a3a9c7530e2218223a9c3ed20222b641f28fe700a20f742ae81a30a3a12ec2e28fcd06b604947fc855b1d6a0fb41f185ef042e17141ee8fe307063c643a984b50dea13545b882929e330f941ee83e3078e1d2c3a88f0103720dfc0a08087101e20a41728f19104d407e28d8c338b0e1b0c619501d9eea095c313862b1f3712643684f7785f2031c7bb891296e30ddc2ab48d783122bca3aac42f15150fce50c83a915a90fc64bc8ae512f50fb625d8f9b0b8a0fb47ba875511ae40445b885f10bfe369c028851d07d20fc40c4817f0e1e0fcc08e901b88364066490893b12c2256c48281ff1831235e00e8a4d11ae063400b4b718eaa0fb47ba8b71031a0fc27d7cfaf136d405e2a8862509ce1b42808c51915b12dc63aa83ed1f363dd42e283c715b2147428c855b07d23f641f8818902fe0fcc80885f30bfa11c429e8b7120023de44b5500197124002808c051083604744b3892112d624ec63e82e5143e29fc4b08fd38e2a256a5b8cf7912a51d561f687550e162dc23aac5510eaa18927d1c9671712253a5b8c3ed149a3dd456c855b16e23ffc1f08e6f0932379c73d8b8915152dc61f68a4d15b23ad428e8f9b09761c447d1860920161d445b84fa39f360fb42e286ad0c4e0a0c18b4ef18676287a526c01b09363f4a1f6cf9b0b8a12ec52683ed088e405c7d18ef09fb7))))) (q (q (q (ReplayFast.packedGroup 6 0x211c00b85890302282c2b780a11d6a156c12b828304fe44643b58fe2a233445c2a8904f108e005c2c48a0b1d6a09fc1418257030215bc0508c531fc710347f151178aa612ec0508e1d1ba944561298380a22725a44da8d81134944462c08585002d443e1cd834b221544364bb8975207625fa885c37905561022431c98d1262252c4cf8863122944262e28445220f3af483780709e7b3cf44c0510592c61b344af50239d9a19a418b831102660d2407146698cd2408a881c98d12623b7c48a5101a11e3cca583cb07121508be1688407045e0afa876d0ed130242744be50ed8bfa17bc16a840d0dce43b287fc63119b543f64a081cd124d43762b790dca1f73f2439e50f9936a26942809002a1ef1dac82c50f5873a41ba879c9a1169a26c2837c24f20dd43c64b8896f1bb2241a877c01721db085415f50eb9e921cf2874c98d133e274c5ab89aea1ab093c86a8292a1cf0cec49150e59eae2742871c9d313c626344d78a6d150d438638690cb1f792aee85e8f1315763bb286fc2df0df943764c0908fa11e1cf286dcbdb1b6228ba869c92f0d2e24c2566cbbd1aba3d5c39e85b70b761b34153864f004e22bc4d78acd13193d4e5de89751ea63e742dd4e9192ea3a4436690d29c531aec3b08e28a12b42547964c75896a31d268fc25321b20de40fa839d1a3e29b486d4d1f93b6278c68f8f66a1b725dc7b38978a05317dc8144f239e46318431c8f9ca1a7277c4e4894b21a624c286cc2530371435e61089dc8a7320a4409880f0a7220ba86ac22d057d3e767ce8936a1a7073454e50d193ce1a1c4f74d1f9a3e2602867c25f070143366ea80a115b212ec28e8eb517f738cc5fd8fcca19729b439e50c987363a72863c975218b18e44bc50c381da2f6a08cc31702320c427aac9ef13b226d44f08f5513253dfe4158821003e2234627882e98eb00547bf8c75055a1bf27a2c6d31e8943063d58a14a17f02e428a4f7f9efe005273ec39b1be239f285ec6ad1e2542ee7128087216b189482786d098b3023462c4fd385da3f4a857cf4920993cf6816897918da1a5c79c4dd588e23f9a632cf4d1e36319479e8dd4842702140438083042540463909011051a0c4a856cdf512bd35ee5368a0088e311c42ff85f10bf617146bd8ad90a3a40443878faf9f423ebc20d8957124225844b2845d03fe42ae34685e2a0d72604536902ca0231c8418a50019652247a7f7cfbf13dd3f4e19c8a209af71c2c2384b91972224ea5efc31706220d44071447188e2156c56c4b098d221e5a238cbdf1fce11c42f78ad90a3a17cc25d85c516123ec420d8fa112ae259451885731fa52c262f990b50be625fc53c8b0897bf1c442384857803e2b944174471a15e12ec7f385c5085211c42fe8ad90a3a215c4b3841b1f6225f242bceb517be1484135850d1fde0b6c7d8841b1f42212444788cd12ae24844b4896112760d043968729185e2e941c182931762428412a8bef143e20341e980a310ae35ea7f7d0b518f33fbc18b4bdf84d635748558fb108363e84424888f12ae25a44b0895b0e5a2cbc53f85730d462b367358dfc88e342bc80884bb1fce1714050842915b218242ae851d1d6a086c135876b200241ac16b847107061cb44b488bb11f227bc4ec89e713261a3451884f70aee15e43708dd317bd11c6839840906a6068463c808b159a11c429e506b9ffe260418b82831f4a189c53c90458d064112800d0ad20164194396904120d6256c8008942a16b3ff47b650af81423f9c56c87131d6a147425d85c5215e17f485584d90d061ab485a8a79217327644da8993216f2a844f050b585b61d84206840905263ec485890b3833a0d7a26cc7611bca1d5c26c84b4a1631aec35686b9002a09a2855c97f14f242aa857cfe715b21c4c28e84bb0b8a10a430490ad20164194820872d20d6256c836cb89128541ae835838920d942b67f7906521570c5c7fe50a992de429e5a68970a14b14044b750a382e61cf2850c41b1c71427e4ef8935146a275a84ed04917e6426e4b19033126142664f189db127207fc2d18f6aa12f268c5ab89b2a12b1cf48488697212726b45a6899ca12326bc5a6899ea11f25e47e4c69712ed3e965368fc90e7e0f347d2508d9c9a254a845c98114da42265008954a10f3b345f3507b98be41ec4b1508593d2278c4ed8f611271420e2b7873ca1032594039894ca0ff3ce48244f2b9e5627b264acc95134d41f6825873ca0f72d244b2485790ae2dec3cac7950f3541e62c28716a0ef1db483acf010c4d41ce4338237081941c6128906f859a0a4a819c2ed067640ca423c499108d34be2b9895a82e734bc4bd412f82e604ba836c957173e2582835c93f173e2522834c04f06ba08e213bc6e104ee1b6a1b6c36d06d60a7c12650679712256a832c9e713b226d45cf8992a0c7004c09b903f00e14186356875694932924422479982ae1e621adc35b0235417e22e8b1aa0bb01ac09b808504c1416e0638514a0b31024206835317d53bae77581d0a0af2ef4589505581e223aa829c9b7134e376448e40b1816200fa828c3470629413e31282b70c554136500895ea09741243468c5f12c9412662f89608427004c5458773002a084c776420b84a2021410581b891bf237c4a6504783b206e2822c969140227ba821c0890da141064b28b89129940fe36282510c4d) (q (ReplayFast.packedGroup 6 0x42d416b84168e8f2ec41ad85fd0ede1cdc1c1895506d61bd61e6898086b701441ad41199a360462379c4d908e2108c02f8181158514de49489ad012226ba26cc4d914321bd4379805f030212ec05084af089613fc2108557027e0ea43a3853706f12b3627b89828deb017c0c084bb0dea12bc2ab815900e23d2c1d4871b15a9209e7198bde8deb1bcc2e2805f030212ec37a8a190ac20ea456a876f220e12bc22584ff0ea610842b5855709d204fc00b46f58976028437a8071103f04e470e46f580be12ec59d46f38b8a017c0c084bb095e112c210855702b204fc03884d907522b5437886e70a6e1bca26cc05f096b12ec25781811f3111360ff892686ef3d9c2f1845d1319017e02f870b06ed0ef60f2831486ef017c0c083bd0e1e0ddc2ad855d085211346ea801b0846155c0a1808b216a3192226c05f077a1c3c1bb855b014210a47ab8c64877b017c1bb855b1d6a060425d80a1088e13fc6ea8c391c0605042aa813f0e1e3c6c1de824f21e50ef62b5847309d23bb400a87731dce29b463a437780be060425d85fb0e1e0ddc00d85bd0ab63ad42ae80a10852155c1de844d0286022c04484b50da63fd479e444d889a3d744b88573211d11363b482db1d7a1034204835717d50ef602f85fb0b7a06042ab84bb0e1e0ddc75a80a113f2282c82786830d5e1ba4141801702f637bc816405f80be180c566805f0e26156c75a851d0aba0604050844d0036007421185570c0e1bd40a1808902f6209c13483bd03ca414463c43bd977a181c16c842909b20ef440f44d98c0e0b643b084d9081a1a0c1c18bbd0e5a26d44c98a8713b1209e35689f88deb02840c08acd0976017c6ef844d0846209c75a860705b21c4c2ab855b027e005c35d824f21aa0afc1c181f50de9209e35c87570de213a2226c4bb089a017e566855b1d6a12ec0508429088e1c4c6ea805f104e4194701814110ae094c87948279d6a3d4c3a9405f8ab6111c86680a1159a14643898dd50b8a3ad428e855d097610a42fe8e1d00a202d40a08555027e1d4c68f81a3023a3fe4413825303720de40fa838319521cb44da899300be2762748c5a30bc1209e407888d1056208441381ff08ba03b47574d1f89b2427488386830d72094c3b98ee718eb20ac550882e959b2b343018acd0ab63ad428c8181014210a42e284471baa30e468f8e030282007c4178f5515ca419261cd0e10ea52b362ad8eb50aba14640c084bb01422b3463a8ddf1872108c2ab8ff10ea6181c09f911b05b23af482c83790de21b9c29bc24f0a6d30e656681810a3212ec63a855b1d6a02842148dd5219a30e470e81410aaa3d543a9825306f20e0c75e8e9098eb2b342ad8eb50a32060425d80a10b8a17f42238dd51ea6155c0a0813f1eaa094c0dc909d042e1db40468c749eab010c01f853c9ea7155470e4acd8ab63f8c5668f5321c60fb47aa50e393f21a0c8164f53959a156c7f184bb014210a46ea90cd18723d4c7abceb504ae438a566c55b1fc63ad40c080a10852440421185570c0e44147a68f550e523d5c31c89af0ae62b3453f510585b6282c629828320b144067f18eb5097602842148dd5219a30e475e910106f60de40a082530a71440675e825717e207c484e4fe38ab602842238dd51fc6438c7aa90f394f20de2871ceb50c5643862aa8e02a13b0b6c75e82929fc7111c75a84bb04a6095c70e8141104222344178ba110fd3f7e2fd845084cf0a0c315418184ce1c3c0c04da99d7a0df20c0c2670e16060262ac95712b22d5c4b04181897631542ad818108a12b463b28ad0830331542ad818104ce17c42b78c59202e432c7994c558976315422882670e1a36a26f7c40d0e46101a6d4ceb518aa060462d8da9177a3c6c8718b7f21c936a62a889f90c52095c6ea4c558302099c2a8856f0be2316c31290e08303099c385870f04ce17ec25d84510ab63ad428e86010bea154c050842903023874808841b220a3db20c0c2670bf612ec2288eb506ee154405089f91416211c62986830dd20a0c2c781810807103481642679fc6099c2c18def0ade1c5420190cb1b51100e86589e884cf31546f78fe308523c646f78c551fc615bc21482670e22100a56bcb571321100e2018b4d136228c44c244039342267c4c18997189e2672133c26718aa37bc7f1856f097602842148fdf08061dbc00690050be64402201cfe304ce316421480a10976445c00e8c551fbe09a42e28a1914c22b5c14982d708060c448024fdf8aa638726f7cc55097611441338ad312fa17bc13385fd222e3f8c050855314323f7c8888a330ade42746f7826721db2b4c4c04a33875228ca6f7c2671432445c2c385890eb612d400b86bb1bdd099e62a8fe30aa615bc25d80a1085215b40b2826721da160c7dd837b20f543b67e890f315ca4242133c4bb18aa11447ef8fe30b06445c88884bb18aa15b40b2815f00d600742a9856f014217f42f7837b04ce43b288cc16d1bf93f7e25d8c551fc6445c2b78fdf0b0e162425a80171c52425621490a89fbf114421485ef212931567f191170852111c2ad8ff71fc6156c88c9117088e10a47ef858718aa12d4714911b87da25fa7efc4471fbd44662a984bb0142387237ac72d0de92b367a68f55159a1cb27f1d1170aa215bc4fc8847209e1a0c88880170b123f8c214873d1e593f8e88b8551209e) (ReplayFast.packedGroup 6 0x31d60f385ce959727644f089e713262a2c43b8c4f092a2b2c4da4c678282380c1bd85571d6a05945ffc4b10ad92aee0318608916302842e7411d873a2ffc86c4063814217f403184031676047477689db132a22c42b78585136e11746a48aeb0d06152c64a48b188062cec776813f1162173c0f581e30aae124c24d80711c3a2f8c43f48b188062cec776813f1576433c4584abb878e21f2458c5cf082f225420b81ec823b047403185fd014222c42e781eb03c641e42b78b3b0806005c0098fc5078e2aec09c83a506f530de1a48efc916322c43138683210504760318b3b080617f4050811d164604fc61b85cf03d6078c2ab8eb50926126c70e856d11022f8e0c48be2986f100c59d8b230b9e04fc44a862b0926225461b807118cb05941bf4c37851a0dfa591c0131ad1047603185fd014204742e781bb03d6078c38b8b3b08062c8c4ec893713262a2c09f81ff0aae3b7c249849b123601c404180fb17c7058c05b4bd38a022e5208ec11d00c52cee3588e449647100c2d787290e5a09f41c18e1f164604fc2ab837b06fe124c1ed862309fa41da591ceb50c1a1b5400b8013085e20140198ba517de15b478984a10d06194439f881107a61e5a08ec5fd01422cec20185cf112a189c34186b11752225408e813f16452cee2fe80a10b9e100c44a86270c561a0c35884930e7e0f1c591813f06fa36a46224b23912a005457dcc6703d9100e24c86af0c49018e20189950bfa278c57d8062961f3ad4396859504d6446257dc9db1272168c78489ef117e21e447e856f06c62de4666872d0e5216543208dfd02da3aec17b887c95872d043968151014a032a3bfc38f1a69100e031856f0efe0bdc1b1873d194e100c34b886513b2262c5bc8729199a27fe75d872c914b0e3c39647958e821cf41538eb50e5a16541358b0e8eff1cf43a08ca7054e383c2018697115621944ec8d590f19100e3a0873d054e329c457886913c22634591872880c717f40508063080642644ed893913c6168c4f68f09132a143429081ff1636116c22b87951de61dfc48e479593b624e40ff89ed067622fc47e895310fa0b945968cb302ea02b43ca48578d461e5a201c0630142100c75a87df83d6173a3bfca251dbd11f67018eb488ef1e5c3e682c8823b0df41468eb480c704742fe86d506c602843bf82f700c623f443c89db134e278c49c899513de07fc2d1872d0e52178431f8ebb02a2053c28b84770b31018e84f82f706c63efc03188e911562194497898b13a62674394833b17de1cb45d2863f1d7605440a785130a2e1664281850508fa04444898df10376089c0fb89fe80c73efc2d7872d0e522e9413e8063078e1cfc7f9874110be1a8c2bc88ed115e263449889fb067607fc19388030e0e3a2432840638de60e6c2d78a0306f2050409c85551cfa15b40f184a104c60a54042842708a6234c47688af0ca22fbc031477f8bfa0d8c20188fd10f2276c4f1893913de254c2d18c2f0e5a1ca4784827d0c7e284c3ef877e85d306fc17481f903611dfe4f6895312720d044ed887d07ae0b940ff81750655100e2fe909f0bfa028420146f380de2cea201c5cf112a3efc3968729070609f41bc83c71ee5047608e871684e32f4c780426993023d0c4bb908f0e7625e42d1896d11a62c8430e86150076115c22682a3035e09c412587790f961b1c3bf411d8bfa028402884030b9e06ec13481e30a66047442b853b93b61bcc4f645338aae12c4719830d86f60dfc15a8262823b05040ac8555027e01c40d184b7023a14cc2138085010e3d1208ecf55084e14ec08e830d0245215e1b08fbf0e5a0e0c189816300e2038c2588aac84d3173c6228269112a3902379c939132a24740ff8ede89b324c40ff9102896b29f447342698b9e2254134828d078911c641488211102203c228c33b1be5105e146837c8807173c0f58895051a09a61bc83c710fa3fe41348e0f1f92407a134c73f10f907c61a588a08143017c386805f0e2202820c0c017027e155a050c0a10ab612ec22880a10ab6017c0f88dd50302108c2ab801b0e2a12ec21485c50bde17cc802800d20461dba0f8c0a10ab612ec22880a114320ea42ad856100be060425d85ef15aa13fc257844b0ede155c2109109027e005c2f384e8824f265466289e88143017c0c084bb014209a40f88dd50036108c2ab8159028601c40bd8715024e27e450590290d060a0c13f876b0805049e25d84230aae056457d801b02861c540bd81270852114428c851d1e9a3fdc2fb8051023a229479d8be30a6a3f0a0f8c2690b7a12d41348eb5085207c43a98ff683e312d40c08557027e017c25d82691bbe028475a851d17f610a481485f71fce00740f884171d7a0b6c83780170d6a13a427586f1186e103220bc9751e4625e2171cf7b0e5109a605084b51d6a111c6ea90e1096a017c2238dd51d6a17bc2e281810aae1d4c0a085e921b2215c43b405f80be3f7420b870b0de6017c26c84710302105c2b084230aae2bec38784bb1fbe2b442ff801b02860224171801d02f6022c50c85c5216a09a41498d1b01ca3e84028871f023a35ec80c474782b2155a20bc41700be1bcc3898fc72129105e38b84bb0b8a1364238801d08461bcc50c801b0ac206042ab81430116022420b817b15f6049c210805f1fe2153c08c80e50e8d105e5698a610c12))) (q (ReplayFast.packedGroup 6 0x258a5cbcb9704d20b24646860919ba27644f38fb914b933760f48068976739345238a258c5e28925cbc2c91ab209a46b48bb1079a1cfc6a68cdd071239343178bb2947f11745cb8a3e9bab35cc67e8eb49ae7079c75a4d6984d2258416489650d1a24ec39f8955078e25a45c382c90c12323474285cf037608c454e83830ed610226acc26905923e925bec337127d22d619b8940859309a464685fd0592196445a896b12722df42e781eb03c63a1c249849b00e221fc09b80d5016e039c4f689db05da35260ff833b06552df64f7896b0bfa1964646895305ce0e242e789ed1272254c1a081bb060522d616486590bfa09a464688b50b9e07ac0f18e870926126c0388b7d126a259c440813701aa02dc07389d70e2e0bb40ff80f9123234d619c832a96fb323445a82c90cb2173c0f5826903c617f438b81bb1d0e126c24980711a6a2df440782ed079a04dc06a80b701ce03e463e832896fb0cec743849300e2126c0dd8d351a92208465a813701aa2df26a4ce87092601c424d81bb070a34d64ab896112422034243813701aa07fc05b871701f2089c0238904916b09a41648659116a27ac4a7896705ce0e241e68bb386d21cfc1228bb2916b09a416486590bfa323445a447182ee11c268fc38905ce0da2654c5a71c292f8e0fe8d72916b22d45f18960916b22d45004be39762322c524888f119a248449d81ff143e0cac1e98be3116b1a0c45a4be38e7a177c32a85e3119e16943bb80a50c232894183447182de043a164c2690bfa1b54238896b13b6278c2d18995127227b445f887911fa426429082ed067607fc50f83cb079232cc7b38b1b06561a6422b80ad1e1e01ec3cd87770fa21eb412481b1037a03d41648d0288e317f47df82690bfa11c2252c38b071a0d942528cac88e311c484f448786762482238ce3917c632a44e982ed079a11c4308872a88e30bb45f1833b079a362c1c68471090d32a651a909a991b170402f4be3925e334c498447191d222ac43289d30c7e0bb42f58a01153e2bd2134c02d0b8611c46798fb3005a11c4679866304d22f8a61cc72912fd2f8e3178be30e5227aa5f1c62f18723af45f14c798c420dfa5f1c6090292057c2ae80c30ed641cc1e383db07b22f8c47e8879117e276c4f7899512a63e544f48eed0e5e34cc58082e5064e28c4260838f02ee081c102879e987318bc4c08be38e5227644c98d9b13cd28de536873e90fb0e74299c28506f111c601682690c5e3eec536872913262c0c4f34269805a170c31786590bfa19b433d86ed0dde09a475e8fb308e20f1c43e84878e523efa238c409081a067c1af4269a1ba04e41b1855d0aae121c134445188ba2bac2f0850108990c2e1f283e3002602d2138d0e912ee14cc3968748822b0b947c340b5878e0f8c1f287731ad235ac2288d7e80c717f401680a10b9e06ec08a876100c607ac0f18eb504e20e0c187830b08e21d2c1c08713016a3b5c4be84d90e5a14cc4ec8749932611744da44d989b2274a299c72d13b224dc26bc5a3163511c61ba87490a6509c618681410aaa1c4c3a5837904c602340428475084d018e3b085fd112a018c75a8c450e960de2031c5fd051a1d2c03141158142173c2fe802d08e207ac0f184d71c660e6c25b84b104e22f8c1f183e505be1bf43418a370d7204543b98013105e02444074be38bfa0e040a08553027e1d5c38986830d761ae429b8d6b0ee607fc1bb44d7861a04e42a98071096e135c1f183dd0ea2437a26bc3790eae1aec13144718bfa00b444a847103da3ad426b8165188a01c41ee84b7070238a42a9813f1d821d5a26bc37f06f204e41f183dd1efa01c416f86b909f61bf2238c5fd112a00b4143828d03c21bcc6c88063078e0f8c1f28471002e1ae424a86fd09ae32c2031c89506f100b6050802d00c6173c11683f316d6286480e8c3896d717f437388950c4d018e01680a10b9e018c433c1e71431018e304806321da00b2031c02d15a625f4050802d0b9e018c0f08a188de31d0479c885f1e9d018e2fe802d0142173c1168ad3191a22540f6828d1b22018c2b78553082e0f1c87d8866845b07ac50c4063814200b42e78ad30bfa07b41468ad50de21b9c4428063045a0f1c7a14867a03e252a116c1ed050e225420b813f21dd018e24a84e908a611a403189d31e7243ea031c8d312f100b60508063045a2dac433802d159621fc63c8be290cf31e44334b6b9c4a097c55d84930932189c0f080710da204e47ba90ce90cf2b2c5f18880805b08b403180a110ce173c0f481eb03c600b463c8acb17c62dac85d80870106021475a8493085e15b2433c22d00c6219c63cc8470aa242d25b5cacb17c642ec43b84930932097c5b581b890cf0284031822d0b9e2b2c5f190bb10ce124c24c825f16d7078431380710da23dd45b54be38282319c2ab901d1eea124c24c807117c6004a433c0a11596021c04290bb1042007c36884930d1a189c39f8257112a0f1c038823302ca057c43388849597126c213862509ca42d255dce2504be06e424c862705761b42116c0631f76018c5368abb175208b255dc56f219508b655d80630ad6028463c88b103ba08c41168ca907020de415f8141027e0e0c3968aca9953319c654855709623872654c13900e2098c1ba80850556123c213845321ee0fc44ec89e116de279a63ccabb0142) (q (ReplayFast.packedGroup 6 0xe0c7f18ee91026076c18c81631a29208602082370c1a3e6410d86d51d6a20844ec8993134a166c521882904f6356c17b88149ab726944c989d90b36290c414827b087225a447c88bb10ea15dc2bc851111931c1c2828e2f035206ac74b873b0d460dbc1b487910296356a410c23710421cb4394827d11912da62018b69002923364ab895912c22f2c466872c90433e6411b80411dd215bc410872d07063f8e7f1849300e23c960b18f251f653f8e2ab80b320713c9611983129dd300747744821846e1cb47cc82f70e5223341c6864d04fa0e0c2bb85791042076c7d98d1583b63c92410c821006620143f190c0919b19344ab8959109223345d1c4390a2e054475d4b698d6240c2020c0a1046e00b47cc82d90082273c4af8f3b0de62934779804f03ca29e44ba81d920e20d1c5af4a4d9712251a020c06b04d6028411b8f990de601044ec89930b3615cc2bb8579169629344a88b6910ee028c4b482e711f222ec43a8fb914020cdc1938c9b0d462be42ed8a2d13f610b468a8a1296d3343c3418fb90e7d293603781e5149a21dc7e0897e9697126c2138b4b186929368228d0e808315bc11b86f304d63e6402088c98e5a1ca432685770af229345c4838d12922324422888b21812936424893b111e23345d189608083079453c8b6905b201ac0508a790082126c526842718a6155c61a845320b21a0c54a89768083079453c81d9010a01020ecc1d904aa0a4a40ac875117627644c989a512a2166c21c8a430a22071c28285030ef6337c61388150f0a145c32980c71fc53e7e02484848ebf1d7c40640418106021c01e804104723bbe1a3851a846f00b411b862f0cbe3ad45c38c65939e20a64ec89931796269211bc56f005a3e641ba8237139e31944148eb498cb00b411b89cf0ade0dd4396838318ca097c12e88131f3e05042b684930aad31966328d910ada204c6f4c4931c4920a603782570e5a25d41c1909d1b22076440942378ade0dd47cc82371d6a095c41489d900de1cb44bb8383213a36440ec882090533ad412b8de90ade3ad47ef82d904ae01bc1358375105205046338d910aae0e7414684990eda13f47778d0901a608648344829905200cc3f1880510ee350e2bb85790a6a2e8e61790c0846f08dc4c5899d13b210e439685110a2e0e0c05c8ce903760c0418b8948846f08dc2cd8ec114b615bc1ba8ba304be09747cf856d0926155c0a08829111220ac40288770aee15e452187ab1bf6071c6a14f9f82c604e42ab84991a1221dc041842e9a13319c6848012974731945d1856c98cb04e463242378ade0dd411b4f8983062e8e249862a86eb126c2018b3b030108de7cc856f0de62e8c11882dd046e3fd47c4849306220dd42ab4f8980e238cc0b183189747166c7cc856f0de63e7c1a380c307362e8c12f8ff709262ab4415803d00823e245214ff787363fce61280709747060c1bc8493078e2e8c3144f9f8de63fd412f856f0de63e7c2498ff29f3f01c47cf81390aad3e7e01684990c4613f47cf4ff58ade060c2498e251fe7155c0a088848307060c0384de99a1e411c3418de89fe32cec00a4fe3809212a42424e3d852636440dd81d91c793f7e1d182d904ae07941494fc9964604fc23e4fc58282319c53383810b0a09740094fc39c4a05044404fa59e8a2ea447a88b710e21a8c4fd8a13029215b27ccc02d0c0d3dce62f895e9ebb3ad4396825707060de27abc41b12bd3d4e0098d6a9e9f13142ee44f98b2a164c42187970ffe13e421d84a90b6d32b654c8cad0e813d2e6e08cac9e8b38cc79ec37b06f204e476b4f2395a625ba152c2a50e7e0a6415182249db31cb40a7859883fb07f43518e969daf095c0384ec1807600e42f04e6d95a625d26f9c6a318352d86255872890030174509880113f613e4421859680bf10a45b0805e98eb0a041e149ff8e522de46c189fe9767396c3964867887619342db479f8f021f6439e87410d3a32b41c94387899a20ea1b5c4cf0a46107423142c995a625da134c8011cd904a60378ed8824f258434b8962805b0b241348c8d024e198401685cf045a219c7d0412784d21e7c09383b1181a0b24134879f15a64212093c2c904d21e7c56989e913b6278c34288bf10f223f44a98bb312d63e84173821b132a13dc680812704ee2dbc507845b052e0b1c3e687cf0f2e284c1c3812903260dac0bc859697670b24134879f15a627a44ed89e30d0a00b43178dbb0db51e7e4c082c984d232346f98bb30cc2173c164886712ce08b420d42c9991a09a45d986610b9e219c6468269176619842e782c9159637cc11681bb0cc222546458bb10c4e18ac34184990da228642ad829504d607848408feb010a106c0518849111e23344b0893b12422fe454e830703fe287c0a8832b02ea395c3cf4bb384d22ecc63a4e459402259263ac269059237cc7208c8d18ea2862720ca6d140235626f9c269005a2ece2b08108972f24c459489d2859309a4646866b059208b42e742c984d219ac01685fd191a428433585cf16d62b541468a1884d30b245cb89ef04d225ac64689811be63eec66889ed12a63e545d94e3989362b2c701c55702b233ca5cbcb9713ae0b244f2868d04d228044b34cd1868e33426f9c2c90c1133460f48cd10b9d37be2e1866302c1377e2d285dc9ad30cec4998633126135664b089210122) (ReplayFast.packedGroup 6 0x3d244c489c90e7e3d9c2ee8bf30aee0a8c22b88cf0f3f1f243fb829d15fd16b64008a5b1d8216b46538bf3131a267c66684391486282428b81bb0f3e252a400c8e9115621944c589d3133a2c5c21c8a431412145c0dd89490f3f02e47e645ad9d82049c2d68787933e23641b945ad9d82296c21c8a431aba145c28881bb01721c1c2a1840506e71a5c1b944058872145c4a58a09018e101427887871f3d049e46a898d1306217c4698b210ae615dc2bc82a30f061fcc231836b0866144204cc1270082026450c85510e7a1a0c44c4099824e01047cc802d1cda156c32d8a190132164c39e84eb0d063f5c4bb40998b363b0404c8ca7143209ac30687270daa1d0454c8ad312da25546c2896f01971e9440180ca880b1c2472885ba824f00b40208f99024e39b21e8c5731309049e2ad82c9024e15bc2cd80991d82296c1e8873f0bba3a5c0bc82a3099e16b421c8a431aba14440d484048b5b28044ac43d18c1a134c3518579149e2864135859b1d821c9c36a87910f0627ec3d488191e46032e2cd8ec114b610e45218ae30a22145c32985051a1601642788e99038e121408580ca824f15bc2cd80990c1a260c4ab8a19140209ac2bc857711aa166c7608a5b0e4e1b54351878313f61fcc40c8127127e0b9c384836b1a162a440d488070b7612ac32941278daa16b478140998cb60dd450c83a905b2095c0ec8e3d1b222222020c04107a2026439e8741079a049a366cbf3131902661e88041005a43ac016880106c62ef404c88e9115621944c589d30c7216e45bc8b1f0d9a2db458a873d0f3e10b46d6869f0d3a071c3e3844f0496122430d4099805a20045de873d0e822a6434b86a311da22bc434898d01322db632785b9169709e439548019f261cf23cac65f1d690f460168801139e01044c483d1114e23944308794961f1c0c40aca2f0bc1200640a804110020f44653873d0e820a9c5a588ab10ca2c3c4ec4b4b8e7a1d04153859b14b63b047dc8ca7161d20561e88041102a27642cd805f10521cf43a08683078e31c443b814108f920a62ae8b4a902b0f440208741078e3d7204cc8291b59024e04c809311ba117424148018082264c400895711aa225c4288dc11b0520067cc899313160f4402086d5174624fc29a8dfb185e214446a889715321cf4351880089f33af479e43d18c1a01040168f9904361b541e88b6d09f23dcc3068b6d0b3620546568d4312b2356e5c489409a87166c54c84391486009c29a8ae31aba3b043a0864f1a863d2c49d4cad90a2225c46a8957127e14d441f8c2f19592db647488651316271c4ce89d9129237ec617873d0e820a9c4ff8af510361a9426884c916d927fe58f87031d1113e627c8989139e266c39e87410d060f1c6388b5713563f14409849b170e189227cc60d04361b542cd84f9102b264c4d289511486073c40a44f98b361b5452d87ab1d822a6465384f911ea14d42cd843914862b8c13d8d4313fd13e627c89829a8730bc0e38af519be1c2417dc2fb0a2920a61ea879687a31834020802d0daa350c1e888bb11f227644e78993134a20a44b4859b1532290c13d87411b0a200c666865287a3350c020802d1f4a356c47488ab10ca262c4b0883f0e7a1d0415383d11bfa1cb27d2c2f710c223944538989199a27fa6adc2f70082166c52d8ec1194e356a717c83f1e95356e29a89fe9a873e6452680410e7a1d0434183c71e8a01b478948f5818625ba252c39b17cd01060168041139a27ac252888196fe277a42bc4390d99129602089eb1f32129442b8fa30ade3ad432f82d906ea220242bc4a51d6a01047cc84a51746259c4f5802d139a275c135853511ea22dc43888569a2b081c74b4ba3949a3ad2252c041094a259c4d189eb132200b44e689d711ea22dc438859b10ce2f2c3278856894b01044d189eb132200b44e689d711ea22dc43884a5129e166c433859b1bf6282621c8a08910322041ce897c9633145c28880c91631129602089a3132200b44e689d7094a18bc5e544a58082264401689cd134627ac4eb859b10ce2f2c32784a4949b197c7ef48578aee15e46e08f4b15ea215c39f488184ae36440ec8880894b15bc1ba85770af23e9424982379f86155a020c02d00822ef42528041005a2ef411b88f913b227844c98f9306e72c84469885f0546133c46784570f921fdc57f83cd053a18f413685b8846f08dc02083731f3123361d1903c907f193c6ab43739d6a2dfc1b9826b11da22bc43489d31a86252a1b9c06f03ca421c1b94237808200b45de8237094b218447288a7138e3d244c489c9139e2c84469885f0546133c22b88cf0f921fdc394872d0c8218fc252883e846f00b40208bbd174608dc43a88bb11f227644f08993134a25a459088d310be290c21c8a4c846f2ef411b8bbd1ab6219c17b88cd0aee15e46e08b7f0e521de447688af13a6193c8604ba3808200b45de8ba310ea22ec47c89d913c2264c4d28b2111a6217c52184391a292e8e11b8d5b10ce0d8c17b8b7f0e521de4476898d17461cb2526c1a9099e29346c24d5b96fe267a68ac2a30352233c526cd0b0a2108de5bf872d131a267c4a58a4308720c0428b4041805a0104317823710431ca44e742378082197c3178eb50e5220a2020c0411d6a08dc016882112be273c5268821046e01042b78f99005a273c4ba83470e5a)))) (q (q (ReplayFast.packedGroup 6 0x23564f08869115e23b44b18c2f11a9311616e83471d6a0eb40f2809914e20c6408b804e91ab0b9c6fd870915ea20a628385091051024e474809311a91d565bf89b487cf3114016871301f22ef47cc80f9005a1d543898c451ff20f9c6328f039e0628624f9c015002e204a1f3c02d07ce27cc7fdca190ce60ea459b4ff99392267c4c68439212127ce62280f913e531162ad8c449fef25fc5bf89749fdb3f8c4c4447d8aa611f27e8cca7177a27244e989e1129622bc434898d135e11746fd8db115d617842848fec9f33271c4c4899b135611742808bd31e0b1784191870898cb2dfc4d2899308723f424f9cbbd12ea25e45bf8875117623e44d2899318ca254431e8f0487cf00b43aa8c450c0e1c4c1f385870b1227cc7cc4ff5967a25ba7f1c9c713362d5c4d54fdf92c2256c4ab8f5f15d53e6650c86731fbd27ce34186bb0ee6005400980171dce20ac5cc881287cf00b43aa87130c0e31142ad80f9177a286413586731e0627cc5d883e71fbe1a0c7cc89c713122a1c4d54f999492379c59e88dd113e26bc4a18f051309379e4ce89971732260a1f3c08b011a1ae41f3875696732eac00b8b38988b25fc07c83ec8f2b284c34c869b13f51d5607c802d0eb6446a07cc02d0d5a03e43aa86ed0dde196c4fe865d0f2a31141ee84f8988b00b4791862f188a161c6f3440f86a6103a6f3c15f02ca10341ef8de6988b3c8c3ab83df1889379e73d8de71c9a2a2a622c1590aae1264545842f802a10ba3cac02d0eaa3e644fe81390042196c07c8795188a31e62c385890a3531162ab8c4518f11e563ca87549f870f8c63880849f331d5432d862f01f225fc4aa8ffb0e551d5601687551cde00b43b086ad0c0e357c16e86fc8eab3e643aa4f739ee63ad23aac75501f2156c7ff4f998eaa3f0c75a4755805a1ab430387550ec20b7437e8e6f1abf357c2c384fc9cdf01b47cc4d5f8d5a1d5c73784031abd1d560168b690ea93f7e50c855f05b213f437e47558eaa03e47ff4fc593b22d5c4d24fa58e9600b23aac607005a1ab43aa876105ba0f7437e87570b0e357c3124755805a1d545b4cfc514311d5607c802d0d5a3f7c3aa87570b0e162459d851a8eab0f8c1f28b691f4a100c3aa90bc9fbf1d2c3568c71188a0de412e8fdf0b0e16247ae4fdf8d5a31c41ba8c6711093f5e1f183e50a353f1603586ad1d420a0c59b4f5d802e3d727e1c02d1f4b1ab47b9c2570c4d03e607c8795005a03e435686071f3e3dcc3b08f23217a0d1c7cf81e5075a29c418c80dd03413e7e0358eb49ee700b47b98f9980de42f27b9c0710d5a3dcc1418a169ee707946878625062e126c8124f5d802622127a6c34714e2056c1894f258026005c7924f4b81b23e42792cee70ee622245ab882a9e470f842c4875681f300b407c875b1ca503e601686071e460594792403f81f200fa791c6f321793c2e4aa82a112453a263488e97052e1b72287c6910dae143c4fd4d1f84ae347c505887e9cdb03044774e518c8a2c6271ec31f0e1137a63fd87d09b0b15843334d5d8a022eea6a1ca011275347e12b8d9099d7157c70b87368567286439882d7081106de15981b704312c5622f8a2e961b28044ad4b018e0e144a556ca2f0f0d20061a383b1207a28623d8c8991d6901065ba89d8805b010401686028f0f0cdc580436d84be06e20aec15b02ba0c4a097c9a11bea269202fc9b11bea26d2020c04115a62ab2020c7870ade00b402089d113b6166c4f688bf10f223f44f78f99132a017c5568ceb134e20044b58b79161a254c1c482e71bf62c543848dad0f621f1c09789b71ed62f6c6d8850902e228340d79034825f254c2c085851dda0a547ca82e70712291c18281c71bc202a41b6812f1a3d20064e889db0b3627bc4ca8ceb134e15bc45f887911fa2c344a98801136e3dac5758db10a1237ec7f64829840a2832400c363132a27444f7859b163e15bc43c88fd0b021614776829507b220a463589e31e9a37ec2dc842d1b5a071c3e3844f100120a641486b11f8a31c443f4ceb8872290c396851703760e0c05c83011e16254a464c0a901991e1e5568ad3008227bc3c3896b119232b65c4895291933e644648aad161b0d1c75a83ad20792326020878712d627bc556802d13a2276c2cd89a717121cb4464895294130cf448e48c98706181c1a38b0c900719746f44787808227bc556802d1006269c75a8787073a197c12b83751191200e020880313de00b44ed89d10b36219c4a988bf10f223f46fd8a091329200e02089ef155a00b44e8839b1006276c2cd855d1d6a017c5bf89e3105227f412b88c991920dfa401c041134e27bc3798802961b26545868a429007010401689d116fe278c4ed859b10ce0bdc4ca8bcb0c9e200c3964ba383de06d47c4480386c621e447e886b029227f41ba814900e212c46f48802955b01044c048c98aaa0504817887e90072ab443f48018496185c30d869909111e1e63587288b5b2da4776887f04ba3642202c2ab0df90ad615a837a86e7093c1bc412799d61c22065c01901c502661a381e50471010604c80411f3200b45de821b0abe28642ad826b0b5a42bc393821b0daa0b247608127194e2fcc3a08a99131a267c4b180cb1b09049e76081270f0e10e45218d5d0a220dcc3838ec114b6258c20285770af20bdc46445ad977a0d8c2d688e5138e) (q (ReplayFast.packedGroup 6 0x26cc22e85890b0e17f449a81a1175609c626b89de80c7018403189a301f217f449a89d7191a00b413887131366140446a81ff12fa11445918f230d061ab41bb48d592ce1ae43ab8f990102277a228c6bb07be1d5a031c06113ae00b407c8c8d00c6277c2d189910bfa24d4389905f136509c6016806103431d844be40638d5a19647cc85cf0eae3e945b5406181f217f4016806109b206842b785870b12160c37288d521d2018c336867b027211441f1837b07063af41384451802a005c77380130ee6114441548d58cb223547f88f248dcb00b426c854b0612018a0d0c0f900c2068401685fd15862ce459b80b580c619b433d86e5171e04e43ab80b51efa38cc7004b39805a03e42fe806103422b0c35c8b370eae0f74031862f18712cde376806295871ab432c8e2106ea189c201825f0e2627d477380130ee62014019882b101e1f8c444845d03fe0cec280885315d605dc58d85e30e0a169c70a8c1109a61e6a4fac3e518ce020a0d0c02d034213663ad83f2834300b418481a100c50fe61ee8fd6861319bc75a41a18d5a19647b9406181f200b4184856f0b0e16242c180610cd61d6c59b8a190abe0a2427e89f50df90186016830901f2160c2c485870ade17f46468ac300c243e45d590e91fbe136459c8bbf07f20b543968729070618bc20684091c520d2427e806d03410fe61fc8ee6977f0f1c1ef8b0707f3004c3b983f91ad52eae35686591cde357c313903120ea3794374ce2904c101862c1854b00c216242c3856f0dd22ce47cf8fa51d6a156433d82db075a13f414990b10df92ce639687290b263f9431784eb1c5127d634186bb1dce004c3b98015002e35f441546e99ffa3e7c7d2867b0b9d152e356854a89b343a44b6897112ee11462d18450861303e4646802d061219ac59b8a19051a173a184c0f90bfa323401683090e262b0c3ab86e50d761ba435686b9167213643ab86b90d5a1aec341871313e9054e0bd8153175527d64fa8bbf14f21034204834917d6155c0af8bfe977f1cb41c18e771fc927d629b809312da27d47fe4b3989b2173c7d28bbf0aba156453c8b391cef10348598408977f3e947fe4ac3805a1c4c07c85fd0ec23ddc7e7897f12da25c40498bbf13eb27d485489770e521cb4014845d095609f44bc85a315423b042f084510d36113473b8d6c93eb25c44bb872d15860e0c05c89f516823c2a5dfc02d0ec22efc4bf4fcf805a1d844bf80f9191a1bb42e78bbf1f4b07ac75a4f7781f2323401686ed0b9e1b9c3b087130c4e18945b58837050206d424d90bd010a417475a80d5016e039c4b6897112ee2f4c4b7430981f217f4646802d0e263e6418484d993b225a44f08937136a0fe62d188bc86130c240168fa50e260f1c07c85fd191a151c1fc8f9909b20f847bb4ac385ee1cb4561838306620c4a7bbc2f70de61cb41c18ac3066231f41898efd1ee22c96258855695871ca4396827d160e024c5478b25133a424c4b08e5b09560bb41948a210f1e1e9c5614b25951e1ca4396827d164a18fc2d18f0b1cb62cf4176886a9e1725642268c84964b2c944988705143d2c1e694833b125113661e385fd0e5a25dc1c189f51e150fe638985fd191a3e641e380510de61ca43968ffd0c5e0f841ef8bb1191634a47f286b90b9e06ec0f680191f9e155c26a86fd1ea20fe466784d9160e2cf45a085a31eee2522583c99d089a2c1a7f2cd7f071239ea7ccc6ad0cb22202184c02d1f4a1c4c07c85fd191a14342ae8eb50ab219ec7cc830900c327644f08937132601844da4309805a03e4646867b0e2617f404987df0e5a0e0c394867b1f3209ac1e38ffd05b60f841ef8bb1191634a459c8a491fca13ac26a85cf0b2616642ab81bb0aea06440a78fcf0822028c1af810303321ee43d28a13019a18fc184894a9f331ab44404bbf805a1d847fe48819eea0f9e31388370b9d03e60168f991ff600b47cc83e701f22efc4e689eb1102235659d89fd027200821f3c0f91f3227344eb802d11aa1d841ee871307ce26ca3a3c4990e8e31123d8c4990f6108de24c8375046d3e667cc8ad311a92da632d8b689f3303e44b389d7139a166c016871313663e647fcc2ed167a268a7ccc0f9005a23544eb89cd13d61d8438989b31f320f9c5df8ff913be03e45bf89cc9ff300b435d854a87cf166c1f34f9981f227ac4e688d5005a0f841ef8b230aba31144404c658a1215d45164c4593fa100a46ac0f912f90f9e3ab8683150e264207cc02d01f22ef438988d507ce3e62592c99f135e36044b143e787ce2b4c01688d50e2603e46328ff891ab00b41f3871301f22ef446a8b25138e26ac80c895f07ba262447288610ec2311280cd019131122f619d81ff05da22f280cc8e510c22a8422e90058d3217847e8c2ed0e12141c2848a2f145a15d45ed4b2b96561d5a592c60711aa00b41f387610ab61c4c07c8bbd01262c947e883dd16fe21d44ec8993136a3116550845d0d061a642f087570ade436a592cc4503ea2dfc4ec8993164a26d27e8c0f9005a0f9c3b0855b0e26024c46a8bbd1fa221d44ec8969132625444da8aa108ba0b9c34186990bc21c242838aad0ade28bc5ed4aad90ea1d5c1e38aac9fa32dfc46ac607005a0f9c3b0855b01f22ef44e48713135e27844e9898d08ba2e6458f85e10d0607d4622894b11aa0f743ab856f1fa1) (ReplayFast.packedGroup 6 0x255c4828439067e1c1c2884f9990023e627cdc995192a2bb27cccfa108363e62400c12900d23ebc7cd8fc510023ef64b089db157226b2400cfbd10023f4a7d7c06902520a844b289d51396166c7e28fae9fa73f4c8724fbd9f7a21cc7e989d11fc73cec5ba4fd393021a34673895b1732255a7dec2a112ca272c2cd8faf854203e27cfc68d12da2e644b84f9b80d204a415086049cdb0a843b2834b1d911c7e5368e4485431d8c78141fd80e62522094c0690e1604a44b089db079a07f4034870f1ef109c613889d8825339b4034870f00d20a842ff812903fa3eba150c0690e1e39b40fe82a113ce273c4c989ef136a1b3622e8a96854304a40fe8d1905422744105904c85430a843218df521190a8615089e88887004c40943c1857208621dec9e70d1a27ba105c9cb0d1a27420b0c08b2085057625f8680825301a4385806902c207f4387815d02520d2c835412982c2323438f81291d690586034870b00d23f8c38f81fd02c21c3c5de90e5041629b43668a8700bd082e4f48995136e38e4543416180d20d3c0fe81611fce028422186810a3a3aa20b0c0690e1e0d3c0fe8f9f1f7a0ef410981db1d8a156475a8ecd02c2082c8178f9b07810ef606b83bd1d693ef644e849508e93e3e82689d09c7329b434289e28e3f01a4385871e9bdf00547c7471f80d23f4c2ff871f1fde1c7c0fe8fbd14da39146f78ae5131937be5368e45179e28044b1471f80d21c3c7e981fd02bb01a42ff8051191a1c8438f8e39025237bc2e781e31d0e1264249901900e20224042815d01aa04dc66780ff016d406636883e6a0232594803cab913613f4e034870f1fa53fc621c89949a3334644b54fd383fa3f4c4e789a5132610e48324fd39fa607f4034870b1fad27ce00989f29faf3f5c4e84fe383fa18127ebcb8513d13f4e0fe8ab11a3342b44b24ab1956233b679d8c5e95631ce46fa82a19e6a317a0fec0690e1607f44ed870f20fd07f6034870b0c0217ec0fe89950e1e26dc22e8c5c83fb01a40fe8ced12d1003e06e83510a8a003a0fec06903fa1c3c38586010bf60a844af892d1356106c68c8911079a3f4a150c0690e1e0a8455889568543166c03486010542256c22e8fd596362482150c06903fa1c2c300841b1a322ae449482a11219346606e90111d6907f60348d191f8a07f47ccc95b12b22c7e7cc895683fb07f4558c3d118bd07f6300859b15622c7c6e0883f17c207f47e7cab9125107f62cd8ec103fa2c6c22e845b11ba28527e2c70f00d1346603485fb1312346479d8fe29a3301a42908d188d9b0f4436642a1879a0ce41504f998ae62d5a73dc9a71cde2cba42bce7b130a26d44d7899710ae26aa7bbc3cd12b139ee2908bbd213239ec54389251e4b28d44c64f0b85da257a73dce7b0d2e3ba622e8b1b12613a4e4db8697135d3a1670789529cf7263434b89949cef3d244e84e6f933e1a5c4d34e6d8e1601a2714c683150d10ae2158f229c430ccc4a74e1b9d26155a70ac1e70525380e1998a469bd303247364c438cee07842e747df94321cc43ef4bab89c2127a561c9af14422452034c02d00c201a46218ac317563f1c78a4de597621c226eac97b168e25d26b6c9ab1362238c6b5c9ad0d0a26c26afc9591ebe144a66ecb3d12e11256045801b092a050c2ab4c4380c218240348ac3191a2dac50c475f8eba328a367c9470b362522215c08b01121b3a0cdc6c3188501a60308609158601a46468061005a1c4c1178f1a80d32b0c64680610c12375410d8069175610ac646802d0d861b140308609175611d444e875f170e173c0f48ffd005a0f8464680610c122dac3968729070618bc74285cf03ba08c474384070926066c038475f99ba1d7a6acc49b1c063ba25b5c1e719f901a6030806913ce264c5b589e113b22eac62789b496d701845b5860897ff16942d3877711d635b42954b6b80d201845618c8d04362eac59c842b932627644da845d13ce13dc47c88bb10ea269442980f301da03c483284831f8a10ac0248571145a1e142f085a7141922066ac896112ca1a144b1406980d201843048ac3191a08be394862f0b9e07a4807406995863234016806116d62eac23a889d0c122204668806907c20f7c3af4069805a2b0c646806100d222041178089170e0f9a117cc8d00c218240168b6b175611d444e8cd1045e1d7a5dfd03120c60212117c60905a2323450e856d02be05640b2822f080e155c3108e848ebf0054009875e91031dc43ab8b8711012eae389802c96d7023424c8b150c5a18941308663003a13fc8038c329673157475a8cf319fa0a043134b3797ee28fa034cac3191a3ad40308068962b126444c40698c12079c0344ac380c2180a46ace7b0ee6005c00a8ee70026222440982ed0a023242376c46116290f0650b828307811b9e6f482c68dcb191c2dc82730db913660a8851289af004c00a8e1b10250dde079878686eb0d1c7ea427193aa08de5c289c681f33d9458940b587be0f84545406385ae101a030c02d01f201844eb899100c602d42b785830dca425a05ac02d01f2018c26c80610bfa08dc13880b509b21ab432c837484e303e4030899113ae00b438989b308ba17f449a874704e108de01684d90dda1b9c11b8b3706eb38841ba86271646097c4fa42378dda00b426c8237166d018e07c80611322275c01680630b06))) (q (ReplayFast.packedGroup 6 0x17ec80f4c1fa04e1c2c5fe859b183e15bc61e8cad93de2dd44f34c3d85ee32b260fc56f05ee3fb42fd841b0ed20d5416e8c3d0b1e063460f4bfd92aa2ff44b84e318cc22f0441b862697fb1c2c17b8bfd0836168c2cd8f171c6217fc6f390d713c538c64e88e3113952ff6385859b05ee3c5c5868f570c022ff278bc2f71ffd35767ed887317792f3637f8bcd0df1315662a899d135a35744b04c559cde15bc78b8fbd0e1631544db8b75136131562b78c551aba1c2c7de856f13422dd44d34fbd8ade3f7c569870b1f7a3574813d06713693ef67de89969faf004c00b8fd69feb1a147af482b8026005c00a882a9faf00544444f1792aa25c41738ff4961b17ec5864133a04e04cc6794e6f813e259c4eb80691fae166c2d189df1e2e3f8a21fca0d0f6e1f9473784a709ee10fa7f1cb8913d53f5e04f8fc39346259c6ae89b29f3f324c7b78a131ef303242894f6f8c8e073c5204f179bce27325ffc70317fd1e3634f878c8be317c47b74ef98e723de239ac73518113a9e1d78ea69c6f0d3477c4dfd8daa38da6c1c32901e603c478b4d09994e360a53dcca71bf902be68580ae912337b444848f7828234222bdc03b11ed11de2bd8a7a812f025c23b4ed587b2442a39ac7351da93ace0378eb29d5f07fc757483985ee20e2101c5a70405135e00b84d68e8f161c3a347df8fbe20027ccc3d9221d3c26037909c97f701bc5fd4eb18b463c2271cc6c51f85026616b80989c6f174c71c42e98b4e0ba23c5c4bf1d61128e1a0878a88a31d84228438789460e1a05fc08d017d20ee251883a9c1b147471b417b82f63832008c29100213d965098af513f6080c5064e6f8a022ba42c985990aea066264bcdb9087d2f0633085ca84071a4410185de95a31a6c1038f66817b1964201409f8e1e325c05e809f10e61c2c5e08ad09c633e7c7f14de78cc217247eb85ca9783255437a8f7895a31c2c05e809f10e6260238fcbbd0e1118160768bc0867f3d944d889171e6a2d12159c1eb0b9504664d3833f13d1027e05e809f0eca325c385908a813f02f4094855f0ac2027c0848ab4813f02f42af8c970e1604a404f82b306a22b5408c872485672ec4387860505660cfc5368a01176218144b08f9912bd0cfe4e889b713b63f9c4ca42b3933a39bc6f3899a813f02f42af8c970e16027c7368d1b0e6e18bc159898114da2c0c4b642b38e3e27a204fc70b017a04a4718833f14322b44145828f0abe29841aa82b3013e08ea718cbbd0e1e38c27afc631160538c65d88cdd12dd2ff63b18bfc961b1d8c5864c97817a1d8c0948bfd8abe158450c8a650e6e0a2426dc70109b613f2586c55f0cd62ad2168cbfd132d050e42b81e9048608fc1688218817b1c3c3858143017a40644ec40bd8e16050c05e89ad136226dc3468b0c817b050c81a80bc963b142458e485783c638c205ec70b0286276c4b58c95134e27a405e88fd10f23ccc4ca857509ee325a05ec2ed11fa22fc43c8709168237142d285a7017a28320a1c1290286215c7af834b184a19ec2b690398976172281bcb1b120134ee69d89009ebf40dc4ec8f5f13ce1c2c4f78f3f16e940de7af870b206e256c81a896aa06f41b47af870b195b32b481ac57320962cba7decab9134d3d7e0a181290e16407c7de8bb1206a3d7c6598962a06b04a442b870b08361da4816c2dd03e30d540f8501fa03e3652814c1e9069e38c26cac6590b92172c2578d94a04b06ec18c485792ee1c2c42b8b1f92b2256c58f896a90af1c2c42b50238cb217242e584af03d6078c743501f8cb217240eec5cb095e079c0ee8e86992f16643948dc11b1e06643248c96a0371a4404a4fd7895e2b1e82788370c55050e3858fd7028609c2418c831158d3f5e0a1870f1fae40664f78f3f077a1cf27ebc1431a322ac65588fd6825f04bc4cd4fef851a01c270dce1b139d038e059815501c5050e38781429e2732d449c4a278e0e289c189414382861da446b414382861c3c46b4efd95da265270dc59b2225235e4aa885793020f341e1ca7f12e1050e0a1834b06aa0d5c19f41438252050c16e81f182a6386c2b64153897e0f0a0a1c70f02a6050c42b8fc4828704a40a98c250ada12fc25884b70aae1bdc38082b10da6022c7b88143003207c20a9c12902a60b741aa88d71c370594603c15f0821235e4fe856d078712dc38041538e1e0f0c094805102a60d5c80d41538de61c942a488d70ada311478984b10d62155c70d8153180e046a46bc19f02ca058c205841102363f6416a88d6878704a41a583c30e4930961d78c2487871c3c1a586f300a2152477e806d0cba12c46228e87209e18ac2ab8e1b0032054c1e18bdf02360e0c05c8fef16821cb44da50039e7e400a7f7c72d134904a6094855b00d13f9e22e8af69fa7251c318894a8593006c5d5855680d301a438582c895ab157c50c8d1b051e1cda164c12900d20b247ed85ff206e1c6c400cad50abe346a164c0690e1e0b2204fc4111fb205fc04f42c990022ec40948069059218043028fd313b6262c65189769fa72ec43028f9912be3ebe67689d09f333f4c7cf89808c0b27544d089cb0b363eba164c1290c0a3e641644ca38daa2b443b28ca30c5e29b45814fd38daa2b443b28ca30c5e3da471c8de70b362c0c4ab8d5d13093f1620d89609f5f2cf44d8433f9eae106c66b89591242) (q (ReplayFast.packedGroup 6 0x5043368add0b921bdc22280870da516b62fd81eb03c602f43ac8659045a328437b8683165e21fc18785ac91431c2c07b83bf06961c64034839b062631340f58bed170230e4450899c987303dc38c8069077e0d2c5d1c39b16aa0c4a5c0c80102c601c21dfc70b01ee0efc7ed89f5170239ec4ce4b81959617ec62c4b0d81ee1da42fd8fdb20592b2e280900293eb17ec05e86591b2a1da42fd82dd198e1c021dfc70b077d22864cf89a7089a2c821dfc0f71fb60efc7dd882794da2cba1dfc70b077e26744d08c21134d0efe07b871900d2200475e83bf13b63be41e38f3c877f03dc38c806910023af479e83bf078e200c4a9893905ca32da401c3c71df10efe1df85ff18b1100e2ab81390ad90efe07b8fdb203103de07b897085430efc4fa8ee6845b11147a38f4483bf2e0419340f78e162c340ef82a101ee08b461c8403218a25fa201c9d11cee2cba109c2f10ef5077e07b822d0806084c38c8069161a0e9c00c85611432077c5ef4371878e0dc2109c0f7045a084c201cf7b18710dc62b9840284271c640348b0d074e03dc10981411b220c3470082811fc61cda109c71900d22c341d380f7045a084c4b7837102722f7c0f7828f0e6e1c745aa88a0880729b43a14371861a0dfc037806b18ea209a109c71900d20e9c6958f4081ef1c640348b0d0426060438580f68303097c5658f110d5e005409f837f100638ca07bc71900d22c341098acb054206040a08371011603dc5d180b9168225ba1b8c14107de004c1bd801108050c3e0a0808b01ee2e8c1878d91030e0dc25d1c141016e062c47b40f781a203dc05b41818e3201a4586821315962214852818095971ac412e8f108303126c58682130e3201a4565808b030215bc0c38e3309762274229852a9597005c1f78c4500da3d12109c70b04252aee1df89f50a350efe01080151efa3cca1a7cc7503de0a346c84213845a1c640348b0d0426097c1a78abb03720efc10b82b905762a6a1dfc0111e8104be097899c869f1c640348b0d045a084c1a781db03be05745d1434f84be00641d38e431d8a0dfc09c866717be40745d142138e3201a45868fc3069e084c188831706a2038c1bf837b04ae09741f783bf0116020c36880d50b1f287403842139c660e8c24983bf042605040ae8557108e42d21a7c71900d20d3c0f78c75051e0a3480e8378869f1c64034834f03ca0efc109815d1f120dc4423858f216a061c2498e3286e30504633855706e2124c7f943bf82ba126c565904f202e0efa7e1c3a71ca63f0c7f1c71d06213f0e69581ef051e40746054d2b83ca2862116c70b045929de0f1836c845b1c640348b0d045a29dc2fd8d2b03c63ecc51e4d2b9f7a34ac7d74fbd80d607ac51e4faf9c6601c409c830c9a5719b481c4a77845a26042b98d2a845b1c640348b0d045a3ebc2fd80bd0eb2196459d85cb03c607ac25d8f451c6601c47a383ef030e020c06a88f69003198c249904f216a405c1118557028242ea391c5ff20510fce7198e35062607ac06c80708307198c0c1422d90020e9c1f98fbd0e62157c2b08a19045a2f7c71a81411b221c8c53b824f204217427dec661045a35762e780a10b952c365868970997f15541be4b0d961a25da61eca4508c92c3638c80691aba3ef4586896f12fe1c2c2d78981197e3162586c683161a0fcc61e89e914da19847e14c3d87e61a0c2d786850d1a37f461e8fc38c4a189c257825704be286a7decb2f0e1626026efc45f1bbd012e3c28af50096072411547598bf6365a0d9c1b304310fce3ac83f29f5f26040b98b2e9f47065c2ca4e3987ca3cca221c4431e6627cc010ce3902820082799c13f219e27d2221c3e31efa0f9400b844293eb02242c489f51e07126c0c04e398d8a097471c849b0c59369e2cd8a870bba33dc22f843c9abb24f44b8896f12ea316c4bb4cad8e821cf41e3868318e1316e2808d8c963f37a41814ad780be26aa558c0f320a904be09789a6813f40ec4ba4069813e01a44f689671e56317a034cab1013e26cc4b38b1f1f8e275c4f589a315ae15bc0348c599ce62d325fec0f1141a371258fc9d7139a166c7fc4ab1813e25f2156c243047e0ab410c43e78eb63c0a04fcbfd1f462c7c6ae8fe30696027c4ce89ad13b22d0439680b907060c4a04fcfa317fa3f8c58f8d5d013e15bc2cd85a30e160f9c4e789e1203e32b21f3cb1f1f5e1c2c1f38f3312b50f9e385809f18b631642d18ab11e6626bc394862f108e42d41f389f90c4e124c41b8da69e67027c2b790351e653ebe5fe8b1f1fc61c2c2cd8faf12b625ac7e1895e9f5f2ff458f8fe30e16168c2cd809f0ade3ebc7de85fb20462ae44f1501f8bf6408a7f1c09f0ade25244a1894116ae24fa58fc09f0ade2c7c3858d81a092276a58fc70b1b022c7a7e1c5fb1742408c4b14d81813e1c2c2b78d811f7b317c4db4d819b021c2c4d3809f0ade3ddc3a04e6d9fb621cc7364fa392ee027c2b7897112de2d5c4b64f17945e283a737cd8112e131564718b1709112ff65fe896713ae39bc78b859b0b4627344ef8c551f4631647f1866115a6405a7d1c9cd05ee3f1c7abcfa313d53c5e5fe8fc298ab2ff44be4c3d93a219844f14c1f91961c925fece6f18aa2ff460f8d5d12ed307e5fe8961171227625fec56f05ee166c2d1870b17fa357460f896b12be258c39e868d12ca) (ReplayFast.packedGroup 6 0x15bc08e855b1f321b1475a85510e520944317862894f724fc5c48956910b28c44b247958e2215bc4c58a3113a90fb60fa8a90861309fc37d422f8d1e2c3a08ec7130e1604744ef871113ae168c4c889b31fc201841848761045e3ad42ac82db09b60a3c843905f126908be117811d0e161c442ad8fe106123d5c385876108a20f743ab86b91f910c26385897d023b1c4c08e42c985ae2fd208ec2c90ab20c242ad811d0e2208bc0948eb507da1d8416d84db0c5e0a3c7e087950d061ca485c47958ec21bfc5e68f2309aa2d621f6cf1b0e5218bc1598f7a86130b24388822f023a04a478a83091d6a3ef41f643098e22156c08e89d913260c244f0453389d62d3a184c5a3136a11744b488f910ea401454342c98ab60474388822f0252156475a82c91ffe1d8416d8bb106122e1c26d43098ec2276447c89b5132627844a8845d0b4638a45e687090982141c55685e08593156c3889015023b1c2c2ad85591d6a08bc38882c907ba0e74184811d0a662fec1bc851d0502421c30485d1177a32746588f1a823b1c2c388822f1d6a156416483090ab60f74633811c86130f74030876105b61d5c35c84fd10fa1c0208ec39d06c63d0478d8f69061227d42238f7f03c20472184c33715820b94135860905ae0c243c383270f2a3304561859906a630023cac0370e5a2b944ea898f136232cc10380f30a4a29ea184c09315820c244e988af135e26344ee8e6b166d0c263968ae50e520e444ea88b3131e26c431f8aa11cd61e52164cf9b0e16156c2ac8eb5045e1c447e1806122360c242238ee9110a050459282c90aae135437d827f051236427cdc55b1d6a3e6c7e14fdb93a62dfc4e34f9b8e221c2c03089f522353d067bd87291e353cce028811a9dd307842e54c799d9a3a72167c2cf1e6508be11787110e1601842c38eb50b0616242b78c790ec20b6c7a08ee9179931e611787110e1601842c3855909fa3ad42ae855b18f21aec16786fb0cf6446a7bec0dd06313d0635d876105aa2f32774c7731dce20ac3418d7c99632dfc446c9d3135e3ba44c64259802a09647be8378845f1c2c2c187110ade3e6c75a85590ab632c47cc8f15045e14748078ecd111908be4fa822f0c1132c62a98eb50b0e32c47be911499631c442c1858708ea3e6c2a88cb10b123dfc7a080129fa70d3425e438992920e244ec4fc38e223c527cdc56f1f353eee4e789511a2224da09ec13d069d3ebe5c289ea8b8317040504f9b8ab63dec3948f9993ce28c44c94f478c621b6a7a0c3e308f92eb60ce8bac9e6713f437d4f1193be273431c89ea9e0728c44c64ec59f9a0e8c140837e9cdb39b46674e9f8b0e162400b4e938d861ec273dc013002e00f2736c15f03453656069851e9a6b0bb407681ff1a69361682f845d0e062c2a6a2c49b16b11b06360862c892b155c0ac84949a57095c32f86269a47348c4e84b8f8e1a017a592c141164a2e3a47bc2b511ed33ae4c2898f16622632663c97512f218c44bd4acb85ca251a07bc55f1c2e28642b0866704ae03da33fcacb123514ce71985330cfd32fe2d18616994744344c0409f813e260264ec9ab1312271c82f892c90c7218c4e44c5b8116228436941f3851e07ca465c8cb12a5312e32c8b3a988b257c4b0896b12ca37d44b44c39946a24025d1cecd075a124c3318e86973b056c2084b8184ae33cc3154ad795ae26b2586c2e51d3d2b2e48989171bea244204fc09f12ed27d62e6828f0b912286450813f18ce433c04148a18112022c781488d83d60c5a439c9e90c862742401c94912a6254464e8946900321a445788ed14291d6643088a711ca28521e2c9d91a8a273a15ac2b506fd0ac638086f705620b7a1dfc56114c90dc631c894a869f2e742ab430f9fa62532116c977124628d44bc41f18ac228640848aa880bf1c3c02f418185220f1208ccd8519d503de65f875280bf1c2c08c89ad132e03dc38c8069045a26ac02f8ad3136a0c3c4a18371189a06040f8834f111a31d40f7865f14150dc64d7863917962612187c11901ee017c4d6822d1356166c4cb82e503e224a40e68333024d017e08c822d135626dc4d680f71362017c6518984845b046407b871900d23f6c1b88c4d07360d2c0f181eb077e17ec3b48f99045a0c347d781410cda223422285c8845b07ac0f180bd0eb21964773822d061e020a1dfc11901ee1c6403483711fb626d44d883bf136e20044018f4486e3046407b871900d20dc44fa8b0d135a3a4c29b43719fb626d44d88371077f2b944d74371900226dc40184f882331c2c08c80f70e3201a41cd8c4d077e0dc406189a718ea31241bc437182320dc407b4735989631d208cc70b023116b64e389d316fe276208cc3bf01ee046456985ad0e6907c6569876905ba18040f84735933a25244e389d90a0222822d6c3bf01ee1c6403485ad0186266c493859b20be260a2d6c3bf0b5a1cd42b98f9a8e6b2d5c62d893e8b5b27442b98fec82331c2c1df80f7023239b4097837186961c645d1806882331c2c1df887302323dec39485ac823303dc38c806910e60efc08c83710e6921ce385887290ff2d5c4154873877e03dc439812f0b5a0464280887f1292271c450c2e51c7d21fe61089cb18b625322d6c3bf159604ba1dfc0f70e3201a47ed83bf189a0e6c1a581e303d622842fd87690e163e642d6830d1f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec3b082d500c21bfc275859286bb1cac2cb8383199505ae38886ed052a15bc3d8835d02d622cc4ee89e713aa168c2808b79168229445a887470b2905ae3dc88af13a62d045a88d9d0b2a0414230816b1de91ee65a88d9d194e13ce539850115ca27642d184f313b10d7637680930b061c447e38bbd06ba154c37687110ade0a543d88fc716a2329c6ce85011b9629cc5de87b913a627245288c93038a2d745a047b98dda1c441ae8fc7177a152e589896108be152a1aec3df06b91ec6049899f134226743ca8fc715ca26923cac685133618c45a38b110dba283c6d38273043a1f4a3b8c9af0afe26c23a3c16b020a0252376c58312e2024c2b7871112de14044b68aeb12ed19a60498b8e8aff2b944da41c588be03cc0788f6511d6191c0e285b88aa703e44b244f394a213ca2a5c96114a23c5a279c45f1e2d135e2ce8b12859f0b3c4bb44cb812625ba167c6ed141d03be5a381c70c6237b458b86cb16220d8c2808dcb1b3a2d446f48d9311de2bd407787c7089e34dc1258689059d12566ce897088e72b344d042cf8c320b3c630435d9432154c519423f847a08fc16b835c8883273c54a89d887cb022c24c8b5887470cdc19e89028713078c2e7437387c60dca0cac19519010b3e265883a845f129c2c941a193c216744e7411d8d0a283c36e82731c15024e3858093023a08bc1d186ad07121c4409482cf011615742ac89fd09fa068437b42cf8e16024c08e822f07461ab41c487110252157475a855913fa1d1c1678b2287471c2c049838912ce1c441178129023a0e8c2ae8eb50ab633cc4f585cb037607ac0f3894f1c0624d21d1c70b012627344f2855b1f5d0e26049811d0e160084749855b061738e45914137977e33cc2e381370cd10c264c989b51526273a166c95712be2e644ad4093823a024c35687110e160184166808b0aba3ad42ac89fd09fa0c2431342cd823a024c3a380930e221c2c030811d0d5a157475a855913fa343c16684fd1eba1d8437b42cda07e047211bcd2b1d6906060f58cfc81271c4c0c0811d045e0e243888129059a0c2c1d183e502ce024c11b844110a2263c44b898512ae3714176896d170a2624239890906923a7442b8ba288e703b419e8deb1d1d1106306844108e610a47d285cc88e716bc0498473136221b44b28f2f1b8211fc278872d0e520e2c6d24473812611cc4208aa709ee371423f845d08b61e5c34883c90db62c1c3178dfe88e72e7c4ad4441812611044d888b310da259479789cb1522166c1768fd103fe081438484ed1c122c7442d44418882210455384f71b8a11cc4d586430db63a24347879688e7210422e8a310ae21e5c34882070bc5110617b888f12b62214599895f08ba15c45938e8914822a443cd82730f82382a11bc7110126047411782cd03020e2418583a307ca059c0948865131627544b089ad09ee37046e28d8f046e11045c386831bfe1b6c3708abd125e192422c82c311cd11064b088ab02ce25dc17686b31d9a3a7448980ed067a37ac3cb84591c110f960948ee71056004c00a8773002e117400f84f708fe10a475a872913ea135a1d1c11d045e0e2438881290ab60c2c16689d9151621d447c88bb132626d44f3816709ee117424a906509061a0c347869108521e6c3cb87891d6a2ce42cc826b139e166c2798b1b15ea065c024438983020b3408e8eb5074601bc79e83e507ba3a4c28d41818e26060212cc4f704ee33142cd8e9719ee177414b8af508b61e5a0c0c1810ab61c441178129059a1ce418582590d060e2423984950f2a059c34181290a1a152c04990411b8213dc6c78aa70db6371432186491016284c3dc844109ee1b6c3178abd0b96117422d81bb128615fc523859706860662220c9ab128e11746ef84408a971a0c4ad896508ba2e6427b847f1ce6257a24ac993136a279c22e8b9909ee2af44e744738e2208bc0c0854a87131a0c09487731056004c00a801715163b9c00f845d09ee1b6c55e84d684b306042ad8711045e04a408e8259071229ec2398b89129a250c27b845d08fe10a459c88c088e7024c424895b12ca24ec22e84f708fe10a475a8b3904d61cb45c88b3312be0e4410d8b271d1210dc5084389825209640498875132626d44f3896920ca11742148b391462273c2b8859b1fa22a42185c22f023a1c4424c84950ab211cc27f8c3284b327544a4838912c1060608e8eb500de06041ee839d1e79060608e855b059a06043618aba83031c2c08e822f1d6a156c3b8806b0e223dcc3ab818119e60a2c14783e50f6209643018e7b013a08f418542cd823a1c4436287130ab628a41ef8eb5207e18bc166872913250b362ad8aa10e520b32550c72913b128a6385811d0d8a08bc01087110e26156c14a877112ee25b43ab8f750c5e024c5508a2912f6131c4aa884d112625c46e28aad8aea1e5a514c885109a224c4b8897b1afa2f6c6e2868f14512a862ad897e87db1e5c6e242cd936a419422e84291d6a2ce41668251139e0fb415f4795931e24fc4ab8b7d1c9a291c31786430376172c4c4454b825227544a489610ab60e264ec83891c9a2a7431786430376172c4e3444188fe363c726878f0c861f9c220422f823a152c11746298eba3292117c5830e2216242c3856f0f2a024c3148e9f002620ac00a8ee71afa1f8c00f845d17b62bac6d8822e8c53) (q (ReplayFast.packedGroup 6 0xd3418841a992f225c40d487110646132c4bb85a30126154c1f382ce86471c440d487e909962b447fd8501077e29cc2d188f11f0e0bc417788eb064614ba3f4cffb13a906a60d4897889871184261411d8d0a367c28085a314a2377c5078c4f14e60efc1038a2f13f62d443df84950c622d1c7cf811c835306a44b8435d96de1b544d58f1d0c622d1c6e78433023a118c3f887c283531c4404981a90b5e2a3c4b7850106b906a6388809312de29cc4bb89750d0a283c10381a886bb11444bb88d1189e1a142d18ddf141e29441038a2f06b91f4e3458cae8eb718dc16286dc8b071e5c50680f1140d130e2b88d9c88a300ec01b8853113d0716261896282d7092c30d413788721452077c435142902064c8843913990086385816900421144040816a804305a40e286c501de00840408089011a1c440948713136a256c4d88b8912862e144b889ab0e521acc3179031207e17242c18d59186e01c409b80ff1f590716077816901021c4c0e243e3a02625a20e2c77108a225c2077c71302d207141f1875f01dd160e0448d450109152e4ac895f15ee255a0e2c71103890f8e38983e28987255c6e7895e87c70084040895b0e2226b44d78093132e168c6b5889f10b20bb45fc86c70e12140c3bd87f907c63f1c4b843e3936235ac4d58d6d1e8e130c62a4021810205a4010845102d71c4c4b84021810200840b587130ee105ae389816b01df25c4040c711012603bc0b483e30252160c2a585010eb611444bb87d301022d3432c8e748fa711444aa475b812605a4077871107c6152c2c181290d92316428085af0a420a544f388f910ea22ec1df87c10ae227ec2ea91128df30cec19b833d126e25447e9891a8bb7214c2ed832a8bab15c42d285a70eee03c45e988530baa1252376c9e10b46444a364cc5913b1152e4d289590a96267444d88d910aa0a544d08dc50d9215c4556458382d20f8c07785830dda11444bf850112ea25541768e3e8ddb160c280871107c6024c077829514e609c46e586690dda272c4af88e51b8a1f4c1df85710f2d1bb6290859b170a154a35dc59b162519a62908e1b04e1160e0b480931336152c04980ef134a13ce5c289a087c71c4404980ef011a05a401083e309e601842c185870b92100e5dc84bb0805161e33d866d103d160e010816908a225e40b484511fed13ce07787110042160c2c385af052a13cc4f089dd0e521cb43a386490c96396c2ba8571100113ce2c48a730a020d8c27988f113ce32cc2d6c72d16821ca472d82f90c7e3aea279c5010b4629443428c4f16de377c2808dcb1b3e1254279852c8b1327544ec8ae513a5161e14a85ad0b0e27844ee8b851391161e2c389e716fe272a2c3ca730d0a283c57281a9139d160e07781690042024c4d283730a9711444b7445f947a079c0384323864617821dfc5751cd10dce4cf8ae5134103be38883730a0203bc1df8fc70b1225dc4aa8081810225e21dfc7110a4203bc0b481c5077e25ec4b2875f0cd10efe388837301de05a40e283bf0ebe25dc1efc9751fce25b21dfc169177a0efc22f897913a60f7c3ae87571d921a0c59483471261117e5de85011b9629cc14a858714a21a146278b6f141e367c6ef81a9092a152c29643bf977a0b3e2808de481df05a438881c506e6140414a80210b0605ac4bb88d1112621344be897b12f203bc2d18685189e16bc5288b6f1bbe0b3c1aec49516a105ae1d0835c81df2ef42808a731b9603bc52883bf11da27244a5845f1b2614b40b5852a877f14046e58a730d0a313c5078ddf1b3e06a424a852d15963e041928d828353367c5a38631162e06a436e821d04e60b1c50887cf1b261efc0e840ef8a02372c53988e913a6271c4a483bf01dd071635d8061038919a64ee89d50b46024c07c45898cc240fc50c4587a0ae25822c1c3a706b912562ba87830fd2325c5a6445f8a0223b44ee89c9129615d47cf89fa877f23a44e989c7162e274c4e389490aea15c43658d9314290dce3888093052a26744b7875f15a63f1c4cf8795134107163ad81c5055e0efc37c435d86e628620e2c6bb0eb61d5a0b4c5890b0e05a42c18ee70ade1c443b9809310fe3f5a0b5c0f108c2117c0798a2d0a02166c64981c50d223a5a0b4c66902d600842c18711092a1d7c1ef86c5052a15bc376895b136a05a41ae89b082d30bb444f885916f21ca46c785930b2a18bc6408627079605a4122836e8ddb1bb40b580210e2212543af856f0fa70a543e087478a022de45a08d9d16a2372c2c98595098a1d1a3e0c8f913b221d44b482ed0f73140438485a71b3a2ac45a846ed82d600842c180930e2212543af82950ade215446c889b132e26744d289590dda1ec636489a08ddb024c0b584950ebe269438883df0d8a15bc1aec76105aa01841ae46c985da2de46c78dc50d9211843cb80f3079614b4414832e8d9314c45ec88fe892b132c38884948aff19844588bc0892b15bc0b580210b06329c14a8955092a25c442689770a022d4417680f101e61b2447544958ade160c24a416b812605ac388805e82d71c442c186ed07be15bc0b5857f15a61aec3b082d500c226d41aec6f90dfe18bc275835c8aff024c2c1816b132e26bc38889ad0dda0a544d88d6b0afe283c7e389ab1e3a18c45a38f4708661b7465f821d04da13bc3738c5482d71c44376856f02d6) (ReplayFast.packedGroup 6 0x25721b9c02112b90d9667985cf03d6078c74384b100e10d762ad895c869f1c54536432f992a0efc4db430b96923c0a0b6c16d1a8105ae41d816a84c30f541bb41a9804226020cdc9a71fe22742040c081134505a600b8dee826717cc6ff412983ce28f208ec017002600544174119833a103a010c70b004103e67d98bde816b19bc37d40af934a26845c2899a812710a428b40698a962592010c71301260464010806880c32c7c2884021815e01840b4802102321b0c24c8b150c5a0f9400c8260815f018407c8093015e04640108169023a1c44094819b016a216446e889f136a256c77389ad07c20bb45c482a1128626c439687291b8a18bc2e48dff0b9610a44948b07037614440ff83650e0606c466f40b58126018408c80af01f2047405a816900421c440cd87110252316205ac16900421c44094809303361b242d78a8b016a0a8437c81a90d061acc09941a9898625a4176887511f2377c0d48d82826704a436489e70986059c4b482ed117621d447c85af0d22176c3e089fb01ce03b429485d5123617840ce8a2f031e104c09941a993ce377c2618969117623e41e48a3f092a1f020cdc85511b2226c4cb89a512b23f5c4ce816707c20a844d08dc503361a3c584419b85da2fe46ef8b1d0b06283410383c901e20cba08ec0f9012602bc08c816912e225bc388812918b225fa07cc09302320084388811d01f20f8446a40f98126018408c80af0e2204740b482a104e2066c4da895b01f226aa0cdc711012602bc0b480610042046408e82a104e2066c2288a73098606a418588d5169a1cb46e08167149e1ca41c584ab142627ec07c89cb0a1e080c1768f0f040e377c5fe832e81f3166c5c280f88617024c08c80af0cd10bd63488d14835306a44b442a18ec241820d4c95f170a25920cdc0210126215446c889b132e26944ac8fd7133a266c17681670b361c246e0819b0bc2177c29385230d060cbc79183c90ec21ec20cdc5090a0e081c1028a2d163a23ac2b88e090f6e17740cc84c90b2d04764b8897712de14044ba86bb12a902be05780610ebe25c2057c06102d20464049811d0d7a04a40578fc70cc217242148b4d12dd02be030875f00c22da408e86bd0232066c228868314e614041df895505da23444bd897712ea130c5fc8ddf1d2e081c517859b192627ec37280ae83371d7c265411d81260464030816916d21d7c3888021025225bc718897707be25ea08cc061004205a4049811d023206a4185411d80c200840b48093023a066c15081a98d8612642ab86f30272163a0cdc06102d2066c3a881a909322dc431641a987f2066e03081a90d86066c00882f3943a3cf20d4c11d02d2319c03088a1012600843888fd7002e00543b987e300660bcc34186ad003e2d342148ddf17f206a42d7851b07ce13e46bf866319a218242e442f391422a2c2178a1d0ad906a65458b85088504760308119823228643a58c0a80c3024c08e806100d31c44034411d8e220d740d4802102d20184094811d136a26bc4d6895b0ee20bb45c4876112860b8c17a89291de20f1c3ab86830a6d0b8e3aa89aa823b1c440b48061025206a41ae809305c60bcc280811d18b22ef4384834f05da258a1a7c70916fe3c2a179c1690252008404989a5133e26747b1895916fe266c17982f5117a249a17ac2dd068e297c42b821885e7024c6ad42e385e60f8c280811d05c60bd447889dd116621b42a987950e52144431783731ad10b8e08e8c590fe1047637689d880c30d740d4802102d20f7403087710ec21d5c35c834f1dcd0186049816903520d7438887e907ba319c010811d0ff20b8c03087610eae1ae420187350b0e172239ac3dd0126202c1cd8a0306f204e439a8e7c8807024c201480b8a022ef45a0870910161cb417c894a90171c245bf8aca85c70f7404985530736280c1bc813910160b8a2a9c55313b91fe604981a906ba1c440b487e9023a0f7463380210fe21fe41cd8a0306f204e4405ce7d03c607ac13147f98daa14043bc8b410b124034617808f0e52114452780c105ca1924384884f0f1d1fc636a85011ef63c645a08ae51fb61cbc26189c902a20efc7448a81087609e4400411d87ba00840b488bb13c2276408e89e70ec21d5c35c8a8b069f04fc70e834f091e155a3f4c3dd133a3d8c06182f3124e1d84595479585da2cf42d485ab0e5a1ca46e083bf071618fc215468b866e250a2d6c3371299154e2808513004a40343948451149e0b9469980c90c7e190459e843f8f1e16a46eb442b8f1e2bd43bd858301e237aa1f3cd931a6610fc5a6435d81261c441ae897912de25dc2d18e6f12a90dce21481e90ba10d764b881a90e22132c1b1897712fe25e42d188d1109a16b466e42f386e626920d4c0930e2206a47e383e705e62b4c17acbbd0aa50bce388809303520f9c0348fc7177a1d7401086d508560bd426082f311ba227c4cb89af135a26ac78e895b06ba2d1c19b8cf10d8e23ba179c09300421c440d48fc7177a1d7436a842b07ce0bd426082f30d16267c4e48fe713191a2e5de8ec1023a2b443ca42f3933a0bcc4b043e78eba0f741d0873710fa286217acee70ee63f5c00a8013002e3b0408e882e85e7274c28088ab11d221944e3871f1622373c17a82f308661ddc005877b0fda1ff42328c551b3a1a2c2ba879a86470a0413142cf83d2))) (q (ReplayFast.packedGroup 6 0x4c00b8015003e000c54580311b320cf45f78347100a00f43f18033013a0bb45008ab91822175c773879710121c546e2802d14d205a2018c7f11dda004c00b8015003e000c5458347043600f441580a7101a2ae401886f51dce04744f988090e2a33446468142814f007c4158013002e00540018a8b17da43243b888128063280455c86970ea23b9a00fc7f9164635fc19b8d7f0fe23bb400b80150026202400f8031101a029c1ce8383161a3ad444440a7802e004c00a87f11dda35fc00f8031101a202405380f7023a08dc11fc715165e3b9a11bc7f11dda1cfc1e387f10ff200b400b801500260bcc1bc86d104ae0b7475a8829111103de6bf801f014e005c00980150fe23bb43fc8031101a2024081803d013a183439f873d078e15cc773871506f200b41318281047d029e3f88eed002a005c0098043013a1a0c053811d0d2e1a1c3b981690bee17b2053c7f90fe23bb41728c11002e004c00a8031101a20240338043100a00f43f18033013a029c1e3873b01ee05a416e882f15a61dcc0168a8b0d4208f43cb81bb06060e3c6d6882a81ef1a0c3f88eed0ff22c8c00a80170026010c04e868d0ee617b438a8a9b0be63b9c12b860b1025029e3418a211dce0ca4074832700ce005c00a8013100a1f8c0198a830e2a1dcc52e8b7b02d23ae411b888880630b940338017002a004c4028033140232d41e68af9157232146088a831dce27ec38a87b30f921dcc0b8885f040a0dbc5ee826f0499007e6bf82e50026005400b803d15e602746cc801f06a60e0c1818305037602e411c83ff0235007e00a8017002600c443b8d9906a635fc40487f11dda00f404e80a7003e2804406837910b2286200fc7f11dda005400980171b320d4c053884b003e1d5440488510d0e0f3408e80f710191d563fc8b230af20f5413087430eaa3b9a053c7f11dda2fbc3f883c7014d21463f880a79dda0b9405345d78fe23bb400b8015002600f404e86a10d261dcc7838168814f0c9c1948017002a004c40280330e7e29fc5418ee719361c5405687730bae1c22018cd990fe23bb46bf8015002e004c021880500662bcc01883c70e7e29fc3a08a831dce15bc2bc853d0e2a0b941938c9b0a821dcc2eb86c7111100c63f88eed1afe005c00a8013100a00cc17285eb10a220347f2885314020f3455c8305014e00c2428cd9906a6005c00a8013007a02741bc885104c6216616b82810471214e00b8015002620347f28bdc90a3005400b80131afe20243f88eed1e7a12842498017002a004c17285eb185e20143f180330e521cb4317838f0c4a35943418c1a909f2e9404a8594905f17dc5b94829802e0054009803d013a090411e8331068e0d4c0dd8d7f1b32207e1728b5a8ff31c3c77380150026005c3fc801f0e1a1dcc3f88c211dd9203e3f88eec8ff3146c04e8017002a004c01e87f91017180453547f98ff22e3c5e147f99ea61c3438787731dce20ac3b4845d1b0a36641ab85450e4a2e0c2fd89f28fe300845e147e98bda1c5a3e0c06b04ae3a82305c51b0ae61cf40098015002e20ac305821b0dea21dc3abca191785182e38c85af002e00540098f530c1607343ab8a9d10ee0e0c3d8c767188d1e5600b8013002a3b9c39c87190e2e1a0c021809d0bda27cc2f7801f186220aa2c7c5071b690bce1e38a9b04ae163c1e3806d09f2146a0bdc7150ee60e6c1bc801700261a0c346869702d204741798a03073605140bd806d02aa1e8424e8fcd18ea1964312475f9dce2cbc341857317de1ce40098015002e20143f180330086027438c87170ba617b475288891d3a36645a280ed067a2f6438385070a120cac26889fb0f061ddc3f981f708ca203c37a85f313e51bd65f78015002e004c4078771100a1f8c01987290e5a2e9413e864d0ebe1dcc3d589fb0a36284c6178dc1101235fc40686f51d691dc60098015002e222421c872d0a22145c1c180b919d206ec1808d7f1dde0c623abc82b0ee21d5c773477186762fbc4158013002a005c40287e300661dc438a87730b361a343d586a1163607fc3cd879708ae36b404b873b044a3bc40e082128ee336243a8475f8e2a3b9c4158757965e29fc15385730026005400b88050fc600cc5f787570c9e1ca23abcccd16f235923aac68d0ea31c543b941b38366090a3a5c6371b7903160628512897b0d1c25e42a9876219ac154473589760c5c7d9851d0ad11be605c80dd0a26269a133c01102ca173c25d842304ce01c237ac34711991bb63b4854506ae1c3c386872509ba26dc4ca89db0bf624e422e8b8313a11b96470802111f91ae635c89808d93175435ec0210b151aee5c789728d7300844b946b3992a008421746919616243a334c3c706f2176e37a89548bab31ac4f7458b9372270c31c89bc8b0f300c4d44583932610e44e7442f885e266216fc08d05bd154e81e80708a9715146ca45298c8a3a52293c6250c4e097c12e8257112a0b8450d85cb095e112475e80710e36301a291c9db03fe2cb2265c45708b628aa264ca410dba201c139821d1dd512564ad893b18322412156c9a7192a14520f2c1e50559114625f856888870084016442f8a0226a2207cecd1dee01c2201cad7136d0fe6010858b0ead02ee1a182eb01750f9e06f83510a8a057c09243e585be0aac157837887c30ec43b2873687bf2e3c4e2437780be) (q (ReplayFast.packedGroup 6 0xec453286ef173a0c4a40bccbb0e6d0d9636a84730db50036018866114a600340b2836481ab035404148138cee0aca407cadd05612036071831290130d4476742af8816104415782e0900b1abc35880028ff31a3c7a786da8a4f189c270862a8967189c31684b3093904862a2835101ba048206dc9a70a8a2bf44f4870d134e0d5c081899513b613dc36a88bf179e278c06d870f136e28c42cc89c50aea15c40c8852713a217fc25e8953171225ac75a839d00c6199480e45278c861cbc581814f2035036e4d3870f00a2276c4ca8bcf13c61c9c2a2835709ee1b545188599138a15bc0c8812516ee036c7d08fcb199e33cc293808907b6316a264cf6f0c8e13223b2c98f132626246fa898a830b0dfc1bc818507dd0fae1f587368acf2e3c4b98b8f0ace0d541d08c090eca12fc768870d0ad20f1c1ee815f08220b744dd89c5013a1c3c64447f1998a261a3f1c37b10fa056403847d79d7a0dea3dcc05f13751e9e1728e4887db15e41f6479584be0dfa3b9c6a3079e1cfa3b8c5cb0b9207ac22480708ebf37b4430415d8c1619f46798be7051e05723abc3db06f11a061ed80028cfb01b403583af01b23c34340460b8eae1d7c33e860b0ccd1d7e1d887671e9a299233ec7310cf908c611884108cfb19f42f98347076233ba33ec7570ebe0a3c0f4867c8ebf0ec41a3831901b212fc03882d70486045c208475787620d1c3ab83b1068e0c4c3a88ee08eaf2b2418880d5051e3b8a3aac741079a3e9a3a8c4bf010d1bd634389e48aa726e44de8b47137d02162fb82dd0475020e0418084810f0d1c63f8ecd0aa5021604380850005175e2eb865b0c5e1aee39489ee8baf175c2fb86ab1c9626022ebcdb30bad182e0368d1b1e95175e3b6851b0cb2197c38a89c51d6a14e60cd8f2c8a370b7435585f7095b1bec23ecd050c491056355865d0df60c36256862485e70734199881e836718042a2804f03660902174c6b70d6a000a153cb83123d098601089be847f00844e0423784fe0b820dec03700722cb20bdc73d054e1d020b4c661023b172425d8ab481ef0e9c186806b00de15a204ec7430d1a26fa019c03301ee027407cc55b171d03de1d38737097e00c400c80f7182601c470080b31d6503de035816319c102761d38737097e00c46318285178a01c407c8163036a3382021c3a7008500ce3b2803312e5010e75f8e4280671d942ad86ba80630e9c39b8a53021219dc0ac8fb303c60c3200fc34b21e1005e4ed8021137500561db87368007000c40740138c7e1ca2001c09d00621dcc00f8f530ff22c8c021834100062a2c00a8017002620143f180330e2a3b9c13082e5182203dc08e85351bf60734617830714262bd43c78d6713f61e9c71684d1024e2f64066411d80621dcc3fc8b230e2a1e5207bc7f91646007c7a9834105ca30447738261002e005400988050fc600cc39d84d30f0e27ec07885250e1232f43ca404380621dcc021851b01ee35fc1cd87f91646000c54580310ee60f4c38a875e81ef005c00a8013101a0f3401887730087010c3a040a7860e0c0c0a8827d00c9000e001809d806208fc3b940438ae61f5a001c013002e005428d800300621dcc00f8043013a1a0c2f680a7023a1a1c0b485ef1056204c29c843915c22222053c683003e004c00b80150a36000c39c841b101a1f043ab40318a3603dc00a8017002600c444487f91646007c7a987f11dda1f8c01980a70e820cec0ff8ef1065a00f438288fb1e0a105428840a78fe23bb411b873d0d46005400b80130062222440287e3014e2d4419087b8814f1fe459187f11dda007c7a9823715321cf43518017002a004c402803307aa27ec0ff833b16ea03dc3f787ad006222243f1817b0bc21b1c05387071a16140c195846301ea011c76f8229037a025a053c01f1ea6005400b8013111207fc2f087e300661c2405388fa82f722243f180330e061c142d3817a846f03dc00a8017002600c444487f91646007c7a987f11dda1f8c019873b0caa0cec0ff803d16521c140bdc5a50656205c3bd40f781ee1fc4776801f1ea6005c00a8013100a00cc0ff83d307aa050c3cd40f78fe23bb400b801500262014019873f0e822a0c35185790f3500c63fc8b23003e3d4c3f88eed002e005400988050fc600cc19d81ff028600c438282e505da0bc41778b291afe203435190c91b3203dc3bd879b07aa03ac19640f78062007c7a981ff0e0a1784053c457105500c63fc8b23003e3d4c3f88eed03fe050c19d8031002e005400988050fc600cc3848ef10bd6169c2d283d3014e1e6c07b877a82872a6435084cf0bc503de773801f1ea61fe459187f11dda005c00980151de20f3440683c703fe0cec19580e91b3215047aa847d0b19029e2f58ca91a7e1e6a018c01f1ea61c0c0538031083a2c6a053c707003e3d4c3fc8b23015a3522018c7f916461fc4776801f1ea600c408e87070ba6005c00a8013100a1f8c01980a70e7a2a643a086830d460f1c38b833b0bd6317c3cd880d0ef62a6c0bd824505d235fa053c7f91646007c7a987f11dda00f6383870316521cec77840318fe23bb400f8a351ea500b60ff833b0bbe1c14195832702ea16942f18655147e03b407888eb141a37245f1401f8a36005c00a8013003e00b44068bed1026086c3f88eed00062a2c37a882a805b1fe459187f11dda) (ReplayFast.packedGroup 6 0x2bf21a5c34b06aa25521a5c34b0ed21dd21a5c3730bfe2584392870f0e161c8c2a2804f092a25540fa834b101625923b4c76912a90dce1b9895712d625843c5895f0e1e256c2cd8a870d0615cc22e837718da0a247ea478b92c234644b480f912b91dd64b289610ec71c2c387834a8bb31c142ec832a8e8f071c0938df88e8b13dc58186e3098e0a6c3cb46478c8e072c698471f96c22d3237fc53521811bbe2bc8e788da70bac0608306824f1c0c38381268d8b33cc3b846c389ee279a264c05b099119fe3828ca88283166c3fc40d78042347a041c0d7010504d609a8082827704ec04140cf819e020a069c0d301050346068808281cb050404140a38146020a00dc01b01c9051600d8144803300640a246718cc2060c4e145c38b862712334c9bf138a26ec30fcc211351170e4df85c3137517d60c1870b1389170e6cd89868b6327144df89bb184235e22b3c7031651152e12e82be8373078c0dc45498d1a26ea271c9ef077a1cfa0c1c0210cc2138c0c18b8712d227bc62f87151e7d138e3308659030618bc394802113de3ee468344c596ea15dc6e983ec869725ac610895a8307060c1a58b8e83072e1c0c1434b8cca3ad20c1c1830cc219641a58cf30cca279c4f584c51d6a2692262c8bb004227bc4a888750ade052426283371bb60b942ca859302da13bc64082790f4e0252262c56f117600844f7814905ca0cdc72f8ddb0b2a164c0b684ef01290d2e6798139069605943ca434b99e604e453786650cc21314041801102c623da0c1ccf3027219940c186210aae19940c1861f19e604e43318e33056a00840c3800314ce15242718bed184a3ecc108834b0b861fa20c1c1831f11152601088470cc63d647a244c58932155c0ac814100e2088c04144b78a0229f215cc2b913420b944a68ac901722c02021c163178a156c06b8281008511961d8873702c62b541478667097e1e2c2b4426184c23cd21ffc4bf0e6d0fd61e98c110e850f9e6ce8b4d0b2a164c5228199098a1edc3f5846487cb05ec3a343e181ba0d247658ea917890d6619d802d1d5e2c6c07987030e0a32a46a98c110f350d5e19b82e506a30e3c620872a82fb1d440994121931e3cbc4ea852111e221b44df802113d23cd45758db10a621c0c54c8814820303741a8805107ce0404387800f0892384c7f78314820304841a8854516ee05f42a58ef302010b0e13089e880ef01dc1d48bc480ef1594609407580ea01dc35242b98ab626fa15bc3dd08150a26300835509ba1da416e81b3011a2f320a9c827027b278c0a989e881c30ba42f6408b8116155c7cb80e08117006c045813c82ff1044204817f19c905564c289ab135e43fc4d84153932a313c4ed411b8572085a077c2c301de33ea05bc67f1239018636186c50005007e05b801f00c22b844cc401f803e05540a9870f02362bb449f401f803e02dc3b1834b0762207c39b415580c20554387842e82ab2b8405b411d8e06261c495905f1375046e05b8ae1003e17d4030815305ca1c2c05b81550512180408e811a85130a2464889da85130f344ae42659eee269a08ec2e5023a249c65b899c823b0b942d8411b823a007c30085f500c2054c172870b016e0554144876304ca1c7c40b84b70a720adc1e6811b066624945e5892e82371ec4172801f0c0201442fa8d2906522bc45a080e7017234ec1ab811b07fe06744028f8a8513196c38f415580c2007c2fa8601023a3024317865b0dde2f441ab815482a7047403089b8816f25cc030c01f0bea156c02f4033816e020a00fc70b02a600cc3398bc51432196c387801f05ba159c2ed842f023a0184144401f823a00cc32d867314321c3c6448bc502a629940b1815f02b200443b1870d003e0d645de842f0e110d665d883e5056a0dec1bf83f507b6098c39280190202152215ecd4f128d0ade4a0899d13361dd44934155977a26e42dc815521f909964b08957179625620aac94515d2243a0a9c03314ca058c3398bc514320044385870f1912007c3b181550dfe1a0c0198673178a2864387811d0cb61c2c3868a6502be0564008867104ca1c3c386870b02a61b4c15e82b7081a19a4030909884cb10bc644811d0ace0a243a283cd1fbd05560198673178a2864387842f023a196c3858c8914ca058c0af8159002219c43b184fd011a007c0a9856705123f64132840d0cd201820a9c70f0e1a1c2c0a984111eb238740aa909882a71c3c3858c891196054c1ab8f591c3a05562ed806082a71c2c46583310e1a0d64431840d078e1ee434b8744803f202400f831280c31c2c3878c890e1a1d144de8697137500ce387870b0ec61cdc08e815500de054c2af8563096e10bc37b806100660a264e88efd134d00ce385870f0066157c64483e10bb61a0c3a240618ec61c3c217870b070604741448c0905ba14e45d8870f0e1a212c4a4899d135a271c47488ab125e0ccc0308b409097212c4a3892d12be0ccc1c2484b976232422a4cf330a910a260b282b10ace0eea0aac7630e6e059403882890ec6136a08ec66b0bf61d8c08e40b3874e150c1bf80b302aa010a3fdc24b0f961fec1c3482f888617223f1c9310c7224b239ac4470b9d15fe25f80110fc50bfe17f851488a334942bf8734832b16540ca859287d7114439b43b987720faa415c9d1004226e2414c943128a15cc0108952903f)))) (q (q (ReplayFast.packedGroup 6 0x18fc57a881b089e1f1c4c080a10c5e34cc45f821d0e061acc2818cdf034e080415a83d9027203941bc824f00e21114247842708da20ba100c1a710d200844f183630006130411783c7064e080414e82050d522bfa117c3790de6098a10ec5110e1212ac21f4193817a312c00183db030e22820b7c16f134e031c4a9810b0326144421487de83271c54359416f934e2d0438a89b680b727a4085898100b636ec4f486db0dc60a6c02b85b9037623f443c88bf0b32164c0cb8193098e247403d89fb0fa20b1c68881c112a60ec41a4831901ba1be468589a680b727a44f685b90b6e23f443c88bf0732016c21884a719ee08bc2cc86e3098e05bc14d80950f3601ec3e882c703820d1410e877b05e213be074832a873327a42dc88fd10f20e640e68dbb0a7d0e664f489ed0b7216dc085898112a60e64277842d132913be28688fd10f222fc2778331068e0d2449c891d039623cc3c782f101d21f9c195843d043a2c9a277c1bb0762143447e8879117e0c6405c80dd09de24743c787e7087a13dc29f88f301d239c2277c26b17890e66085895313020ec44f485b903760e640e58be712710e662db89a70866254c2dc81bb0e4e23f443c88bf15ea1e3c3c98a130fb60e6437687090a0a337c47981ab127214fc1a384ef00a625ac78783688ddb21e445f88fa8beb2e144f7410b93de27a45c2810a84670e443974231807e00ca011c78102de008a085c99513d213dc4c0876b0d7627bc1188429090a274432586490c5e23f443c8233146216640b7814f0f021eec0cc8047021624e428b89a7138a35cc6ae42338e5a27ba118c9ef0c96192431789ed132a13dc4e889ef11fa21e45188599032205bc3968383029e1e3c3c087e70f76066411989a711fa21e445f85c90b9e06ec1188939008e31ec24184cf01dd08ce4e888790a1a30ec2e485cf008e24e4118c2330461138627786891e8d099e5298d2504ce2b62032ce51184d012e0e6834100ca2d9413a8e2d009504460a7815102210f7e00e849c87730ee41f54101932a24e4080891d0e1e1c3427089da82030f7c37681008a8b12544c0433383c201c2080c98107be143409e8ec713de040438d80da820304f41ef810112a624e41998ec713de27a41728545183e1c3479b85f50fc617044e247e38a3e288c2e747b9885234922c5c0dd0b151bb637689808da3387c36844e1936e1384381905e89c326dc22e8b0a893b189c31584e1093904f6386813d1ae911be046846e8f1726fc34389bc82ff2f14008828b02fd0b0e3868a6d05861e7c010878a8f3f37f44ed478b93761a144de42c394da0b0a3bac3bd13b11c9635586268d93035401946b98d0e238a2c5c31503d629d4189453f8db61b8c139829b1421116e2b986b8876f2f141db8bc503d60c5c5e281eb0aca042428e85ce825b279c09689e086e31174585903686132fbc3c6421fa18e028642383090e4e087c788845b0b1614fc3f48545009e1dd4050837118a2361460c87e30d7b07d4405458b8e4e087c78888270e4e087c7888c5109ba1f8c184884710122ef482f40a181420c221e2c4950c020402050cc510e4e087c788845b0c5e0f143ba858b092a151405089f6878b211c393821f1e221c3c3f4845d078a2f6222dc727043e3c4440487b8878b1c9c10f8f11103e17542b98826843f1c9c35e86c908b6134c10f8775108e1c9c184880910b2175473b87ab0af21e2c6178dc10e5a0dc442d815121922ebc1e2445b8d92087c3ba8809177a211c393830910b2177c2ee845b103e17543cf87ab0af21cfc31c864f0f16214c4768c2f119e0dc43df8e0b2192290c1e246c9903e211c393830910122ef42ea8725108e1c9c1848b790baa1e7c4048bbd1d822adc5f787f8843f1c9c18486c90c7221dc40f85d5043e2de4400421f908e1c9c18486c9103e175431c887710122ef47608719156e314431785790b161fe422181970e5a16640a884eb10fa1a0c37d82dd0fc6087c567487d8bba11ec19e811090ef211c4048bbd0e4e1c942ea802113791b2639383090d921e7e4e4864111ca211c4048bbd156e21643928f491642234c5f9885f0546115c6fb88cf1b821e7a423c809108d21a61ed813f06f5200642c880090c71c5479d48098e4e207c2ea88090e2a1fa242dc9630c72257a404c80906112166326863f1391214e31c864d115e23b44348e2f12c521461448b8e909716142c08002908f271c31c89d2904f1c3c3f4481f8e4e1af240bc41b069520561778db6848f091c57f48098ae62de46668ba5100305ec3a083d50f171e2c4e4864f10011e2e32086390eb1087e10f87e30f160cec78847f98c72193c47686ff13a51fae2be8e8c8fd326bc31c89aa8f171fa43c5870d02021ee23f4c21f0fc60ccc1b843c5933e18e44cd4309931a18e44c4421f926e087c1998950843f24dc3c5833b1e22040438689a50e1e27644c98309043e0f123dcc05f0b150dc61b889468f171e2c49b833912351e2e3f183390eeb245431c89108d432bd429481cf0b7d00be54c86a1005d1da621c87030b762b8c0e681cf038e337c3c28af50952145c24280c700911d8e19b82e50bd51c963508a5686ef17dc16e8d050df50d2e386834b06ed0dce50f870516510d2e4b0834b0ec625921a5c3730bf625841a5892112aa1c3c4ad8495120a36144ab44958a8a) (q (ReplayFast.packedGroup 6 0x224c011803711161d440868886806b210401a4037837a090c19b88b6806b22cc44b846d114e090c45b8023006e22ec218889f006a00ec24184eb090210a401c821d049e10fc44387290b6a3b7c22a88831de6222a10ec0371176087445586ab16fe22ba127c893048622dc01c80350df60b0416e824f110d11561218455116d11b6011821d115633e42368eb5114511b612188b70376087445585ef1f7a079c445888708ab0d0469e40378046156c45140239126226c44b80370046229a01bc0350076351a011c037004622fc01c8ce3111e115444384a717da11b2253c455110e008c45f8243116e00e401b8ce3066e223c5f6888a88ab090c45b810d867600d401c8227004622fc01b8ce3165a222c0dd888f11260e6c01a8037062e37c4086443f843a22ac2fb8841116510c601b803b0a6215cc25f4243843a1c34455421d88aa227c38788b7097e087421f88b2843b174c01c803b043a0cdc19d888b1126221c08b8430843b090c10e8886848700ec01c8a91114e174c01b8b2d0486222a10ec21d007200d401d8229087e179454885e3058222cc45788a70d06196437e889709d6120a121c1171125087610e843f097d087601c803b086222cc10e8243112d087625388b3043a228a121c8930ec222fc01c8035007612042f284291b2e22ba08bc1e9068e0b742fe8857048608ec29f8f0d0782013c08b87a08a7f17f40f483af1479043605c810d110512fe01188be894f1154387889e88db06f44454455912e00e401b803b0bc21c0c5ca443f807200ec85544319522229a109c2ef04250fe65278b5101e212dc3a0817b064237721d4c25f04ae04ec098849100e10e660448184803f1b5456989bf003e27021adca01069507ce41981f30c4d0b26076832b065a1c1c0bc8b44858f0e843d8429b874215fc39b4263826a01c2127c33b045108be32c872483872f0440986610b922b1c5e284ae83533744163419393de3e4c220410b8022042a0b7c5f90b29004600889c4827b11740768335165a2c2c22a90c31d163192094c8b710e228aa080c42109d1036e27b8c3a817b112426d408d881a0b84730808d01120fe2050c5f71c95008e01088a2803710643be40118042006c4f4801113a2008c2ad85f48047008400d89e9002227444d380f913de20c44ca401b971e1c34010801113a2276c2cd81011d6a0b64300870f00361514027824103ea3daa00dce050201004601080230142004400d89ee81430084221824f020101f6214807c802300440108023014202f402f813d1d6a060c0f38d5c817b0084393810a81430084393810102150046010802313b6004445f86d5017a27b405089531f7a3ad44d38b87154a35742e48939037610a40ff82250e5a14445c587030e0e2b9c2ef85e11de20cac2688175012d02f6010810101b6017a050c1a905ee008405089a701b608bc7d040a1804206a417287270046276c2d78879117e1b942868b891a6625ac6178b870142312c05e800302ce0f6c450856f0aa2212c2c9859520a618ac4db86b31e5a3974081824509862bac6ce8a45193e3264516857b038606c2050c7270a1a028200dca19003627d2011c0210046260206dceb50aba04a2011c02302de1c3406d416f80361f7a06dc02113de042c2f78fbd1d6a2e1c2e484290e2a3cb2011c02101b6254c56985ef004624740b789a7018e27bc739851682df036c2f78eb50aba28f40f3819281b7008401180db0ab63ad408581010bfe0d5402782c881b70084011891d01b603e40b740db80422e3c08540d790de000a011c02112a6036c080893902060b940088879117e1b9413189e902163e842ad8a190ac2006c08483b31886269c1358d5d01ae26540dd89e3146213dc18387d30b3203240b6809500461a24680426381b6064e0108ad313de040410e80111f4208bc0c98b8719f1064e0108fa112a60b940dd83030706064c050422f9d6a15744fa866f073a28f42238ee9050207c6072837e81b700842f980db0ab63ad42ae870d03ce28f408540a1804227bc5c4896b14f2028206dc715004217cc0f889ef134e31644db4011804200444a9822f1f2a0cd44f6891d130217fc07c89ef01b614345c7424f8bfe110a117c10112720d044f6401186620084117801103d2040449c833b13d900460088318845f008411789ed0e460402117c16300421c6411781eb143201c425f84bb021608742e4422f86620c44008c0111ab9068e19d893881cf346c03e83168037170450c86771dd200846ae81f110260a34140810112a63e8406b89e301ce006c1bf40e785ee00844f685c103e224e41a08fa114320ea433b8d5d05020dfc010855b0852269c28886b30b8207c449c8517018e247406480b90e0e0bdc2b088bf027e265411789e915a61c540d180e6845f13dc51885990fa6131c0b68094803703942238021171e27b46ae8139088a01c40f5895303ce24e41a089a713c621e4372842903760d8c00d89e91f5218d42888707014d006e072844700422e3c4f68d5d0272111403881eb12a6079c49c8341134e006c146813f085208bc56981a30a22145c35980c70e2a2474073c35b01ce148a117c0e5088e028210ec5ef0885028601089ef0daa30bc01089ef171e27b44d382f70e5a08047ca80a084030be458040a180422e3c4d389ef13c61ca432088790dca) (ReplayFast.packedGroup 6 0x156c3148ca51d8e15945e2856307be1ccc16b80ab0a3a034c0a3818d000616347ba904f00c604ac089853c831b03ec5d6818d0a7a08ee38a8424828f11a45f240ab85ae0d4c1fe80ab028e08c422384230c562b1c38a8603036e08ea3bdc6611782172422484470ab612741408bc487bf158c5e2855b04aa0f7a1a0c3411c551dde10c81b70d62189a3b4c1b30fa11d16349828e8df315bc37c4425884a1d123afc89515f51d1623490b4823b1c1c08e472f99a2112404347258672287a391ca611e4d1c865a2890e8e3b0a4c5e2471b8fee0a3a16fc0dd069a07a418a42b18562136c16f84fc8e1b11243864719958e173a387c9451c862572344c68d1ba21b72161c2c30d111c3633685d0839307241c78a9c8e17277c19b894a8e0318ec05346f5843e1ca235ec9d11d2e276a344c6f513bd19a60fa807306da028a2fdc337060516c6320863f02a508fe11f8f2a8a5f322c7108934892b078c6f84481958a29c214dc75d07ba0a6a1e2c705067600b42408c1105050476782852e801f1a24007870f023a26a2144c25500e10476385800f0e1e3224386811d133226ec5ab8986823b003c38689bb078a1c2c38789870cd204744dc85fb092a243c0278d8518321af4495411d801e1c344dd89870e161c3c33483c50b3636345438683051204721e2c70b0e1e003c644870d128a16c438089bb130e0f1422e8bd9121d1c06007870d0e161c3c644842f0df116c6007870d0e1616c237fc2e305051be64dd8aeb130d1bb660a899c8dcb158c5e28a610cee1cda113c227045209cc04b46a98522054a350c27f02a51a260078972842724bc6fa892c81db03b419c832c8047008c10943f980460fe209eca4f027904a652781288cff293c6d24679949e3262032ca4f00460192025ca4f0046012a337c023149e1da231aca4f0d410c260118a4f0611184e0118a4f0e8913160118a4f098903be527802301dd180652780230dfd0d660118a4f06b1132652784c88a53293c2944195804606521f6c023149e0fb2265c023149e132a016c023149e00b22ffc023149e3862053ca4f014d0966527802304b117e65278f9e8857008c527842a8beb008c58e45f1949e28422f2ca4f004638ba287c023149e143a2f0ca4f10d51706527802317fd025e01180968af7293c0118b188a8b293c01187f48a7f293c0118f0e8a5b008c71645198046293c68b44f98046293c54f44dd8046293c5bd44bf949e3aea259ca4f1d71129e01186788917293c01188908903008c33f4475949e233a236ca4f1b89116e52788ea88ab293c6fb443f8046342a218c02319bd10460118cbc87cf008c5278d0c8773008c527848a8703008c5278d64812b008c04a4379804634221adc023149e326a005c02300150d56011877685c7008c3bd429180462832147c023149e27ea141c023149e1e6a13fca4f00461e5a0f8c023149e1e0a0f0c023149e1e4203dc023149e01ea0d9ca4f0f250176527805c8317293c3c74183949e284a0a9ca4f15e903fe0118a4f17ed03e652780230f1901ce5278a2c80bf116c4b8400f8e1e1c3402f800f02a603e41aa80730c5e19bc1488285051e3c6c07f8311062e1c8428e89f481ff1c3c3868f6901fe39341a540ff8e160b0c577801080e70d540a9800f0e1e1c3438580111aba07ac140828d00e617242f8837901170f1c378407386aa003c6ae81e700a20a340f08281050e07ac03781530e1e1c3402f870b0022170422385190a3a060c1bf8033069601cc26d871d0366062c04580fe83671c3c66c84951cd901ce0398f6883071c3402f800f088e0d546ae81e703c207ac38580e5102d054e386805f1d6a003c0c18d5d0e16079c0f5828103c20a3450581f1102d003e387870d00be1c2c0a981b305c61abc23a835500de197c27e835b0ea618ac817834b158e06dc141827f0702014420d800f062e383444e808287031804380871d04750d6e0a981b305c62014341870b0022188c1ad813f17520e021adc2e30d061c2c1ad801086ab1c3475a805e85c706cc0a9870d00be3ad432f88990c4e341413f86fd0e361bea0d9c1b301f21c3c17189ae836703e438580110e1a06cc4ec89931f2642da0d9c70b002215cc386815300be0ee4847860109ba21441aa82dd092a06cc0278abe87731c2c387870d21ca0ee41a5870b00221c34116821f0e1600442b9870d177a1d0439e83c70e560e0c1bc8c75189a3a145278023043e16e43af81cd061224c21dcc70b157200420a9c0f90e161c3c386840302a603e4386870b0e1e100c38580110ae61c3402f855915720d2c8518b4309f10da65db89cf134a06842c185ba8643389425883de856f0e9c70383ea85570bb44b3428b8c5a137c259405b93b627442cd805a848700841d8875d0771048e500895c823f067407d81228157067407d811e806b293c01182ed1402317c1e68cb51c8e17ac2698c9b00f602b405587cb0e122f741b7826f0c2500561d882af006a00520a5c3b106921d740a583eb0e6e067c01a41458ec200841a4839b14b20f741218799033a051400c824f81a20c4a11bc2ab046d090e1cd82b6843b1c1c2b98a7f064214b20dec14d07cd052e3b38ea707d50436011817b16f2213a01bca4f14e600da01dc01d1d0d00e61b4836f029605c201bce5b1d7500d6208828b055d008e12188b7006a))) (q (ReplayFast.packedGroup 6 0x55c4d4885d0e0e10bc28385090bea0d541ef90c912ba37040d3815287bf01f44d4890f0b0e28840238deb1ae235bc14743ab82ae0bbc0fb85ab03620cac384824908d906b6495807d02ae26a417b81bb084a0f7c0fb81ad06561c241d5846d8b0e10bc864895c87bf11842d7885d07be07542fa87bc88c319045a54425801e2704176895d073637c418b890f0b0e1df21efc1bb196626ec394862f0c6633e44df43ab801e055c4d48ab9138a270449588bd06431c444dd428b86aa14fa0d3c6411aad055e38989c50e2a055c4e1828b034e26ec08b8a3512550a2e30686f483c713e45004157834e078c4958157146a33520f1c7670762120207bc76715c203da0d3c1a7137e183417b81570f16354464783c712ba1c3c1228a3b13722fb438a892b1ec226ea0d3c9bf138618343bd41578e262712090c733137101de1d887b080c326f426b895c8033018437389c300c2006403b89b90242150c4ae412180fa003c4e0806100320f1c2b189bb17120bb44a28ef10652078c49587131972161a03bc07d001e27040308019078e158c4dd859b00ee25745c489450e2626a417688bd065224ac2c381db197101de03085430031018600c83c70ac626ec42e89c500c2097c03b89c314ba26fc39f8cad15061a0c2bc8c730c4e052431786590e5626e43008279148101de007856300c201dc3a780990edd01862b189bb00320f1c4e2895d0f1e26e403089c30e7e048457083e880c321743a085790aee370426f40198ac626ec42e8157137200644e18061138a35841908945034e257441f8be11b8218020d3c25f1cc625ca030c1571372158c4dd80191386166c00e885d0e2626a40d38c710d0601843568e970bba377c0b389bf08c2281433441a78e2626a40ab89b90ac626ec00c89c30b360a2c0d3885d12ba0bb438485f508da1e4a190cd6110ba37ec5c48c2f12ba18042bc8cac80331b9c4e2856313761d3c4df8ce712ba31c45f890cf02c20eac00c41578516158c4dd832102ae25743c8894503c61c4c4d483df084a1e4e4df82a112e50f7e33083de884b270c21285cf08522e7c4c3479192e618a45c489c286431e3c4ae815784be2fc4867815719e60c823c7c9c50f1e270c33883de8f1f003c4e08563137621745c4894517c235843b9827f08da26fc32c8aa5206624aa26fc83f0c010a2e26f828a8e9f2b844b944df8d0615bc3a7873d13890a2e2b189bb003a31c4145895d036a1e443c989a90f1e189426f8ada8f2715bc3898caa8f2325742b786e719551e3e317895d13861cac7268383128a0c444b98349068e243c69a892a8dcf18a44b945638e22158a36ec7151911158e37389c5189227142b189c3001e1b743c6c95d15721b9e38a89a88dbb31c412f80770d56399c3b745638ba618342b1895d14f22fc22b1c2ed079a01f442e8c5f0af215dc72383ed0a89150e1ee8972893b05d42b1448d81c6150a0a0cf6f19ea18c458886150dba050474486e710750ea676b849c80cf32d403380e900e5098e1728e46817f097412b83a90006123405f82628973003c3b189c0861b12e4186468187b21a023c1c9a9121e161c614478185ba0d1c204477d817239c23bdcae513791cce08b892a8e3b044439646d19ba609fc236407d801e270403e833b125501f6368871d13321ccc4dc81e912e61cb439483830c5e3c3403e85ce8e671c744cc86d106621cb41c18bc70a22145c05c902519d11c7600786d113820cf448780dd0e5a0e0c7c846fd8b3600bc30046d1801e270419b894485fb0bf439546cd97122572354c1510bc116364dd82e506a2003c4e089c505ca391c3b18c2f10ba163410283e71ac227122c6c85d001e27044e282e51c8e1d8c6178b2d028609fc0f081530f5e1c7c3948d3309562ed407a45658d1e0f1218ac0210e720d1c66881e90e5e0c5421489990d6642fa079c0f30652158e0bc8b508a930f5c0f087e088871aac37d410d97de0432212c62f19e60de639580df1c210ade5bc85930e521cb41bc84a9097d03de1d383eb056e3ecc0ac81b501ed108e255867e87fb09fc0a9833b17150f461a28d02879f01ec3e8435d81b228f215dc353187d06960e481ff034909663138c830df9046e10a821702360aec63841a5812e08a20adc15b0349086609d837a83f707ec193418d89f2054a0a3c4230b9104ae3e4828e8227030406486a88133329439880d300860ec43148ec715c2156c1ef8bc5076e044c1408251043204ac0278099028e04840914147932a27a448e89d100b624e429d84f70b6a33ea095c3491ef904862a489be8227034c3148563010e0edc2ad80430c4e1a0c09189db13a22d4c49c4043994a156c5e28257181602cc1fb80431591034e5708ec7194a034c089812b0742156c5e289bf04ae1cc44c389bb121e217409084f70d1a1bbc3708259058226e438e877b03ce1822095cae10ab626fc089855b130e26ec4a2895d09ee1a3441c873d14ba15e42bb83cf04fe09dc37087cd035104862ad8987121e13dc71d41138c5236aa069c62915c202ac08980d31b55044e09089b081a72b8405580d302262dd43148ec719123cec221877a81a7034c089c98b1e7228c2069c0d307a22dd2069c6cd0ab626a2055cca50c5215043988bc50ac6156c39980d30156106c1ae40d384ae1d4c3e0849d092e1c5436840ab86a6) (q (ReplayFast.packedGroup 6 0x10e405980490686416c57c866e8167166c52181c7039e2b8c21c8485095215ea032c4390b36290c0e781c700c9010e2cd86850281008e02180191386008c3ae80b3137a19845298a61096212ec38c40b3802a25144ae82e70b461c24389842e8047261c00a895d0836086c4e280430032270c01189bd1bce17f43b98be11ac226fc03d868d09ee1f44233404392ba00644e185d3002a010c06980231379010e3ae86e48047334c4e24019802a25143668015128a217405989c5185e358400c89b91bf62fbc30040198166271407b8579001e008c4df80431332261c6b08015128a30bc03e89c110ba37cc147811d0e7e0f1c09e892b0bfa00644de80130efe060a00cc0190cb2365c2238449075204d43eb413d83fe06942f1847b008e04ee04a8598823b00544a282e5001e2704341873b0d2e3bc44de892b0cb20b742fe84ac81ef02cc4c389c51ac200544a28c2f00fa21740bd8ccd09720b941478351030502ce03e8015128a217438989a905ca02cc617811d01ee040c394872d0b2a164c1c7816d095219e208ec5090a0e15c42ba852500e62cb207bc9a90a12141c42e890f0f06308c745813d03fe081403985f51dca35ba059c015128a008c17289bf0e2626a41ee85d3196626f437c82a08087047400a89450086143442e872d071e03dc059842e823b1ca42558eff01671c4c03e85d3002a16344a24023802a25140118999008630bc42e87291b86023c0c18153016603dc5fc843081ef1c2428985a70b4a044a059c68f0a1d010e100872c8047008c00a8945011e30bc347885d0e5219240c1850e8047008c10d8015128a1fc403b808f185e010a03bc4f51b41010e03e885d0be20a5c14c81de80470d8c495800f138200544a2807d10ba0b947b081ff1c460724193832b137a26e40ba801901fe2fe459485a5185e1464317864903160b8c05180a5088e184200ac00f1382217402189c300fa01dc4dd80b306c6008c4df80f72192243c00a892b03fe047438989c517de35843468b751652178c01e81318e0a1764091c0e909b904760ff890f001e270442e89a90b0e047401682c901fd005607b8023137e02cc03b89bb0086270c00a89bd0e5e048c252411d94420cb4382870705de0bc408e8207077e116a07bc023137e02cc1b180771376010c4e1800f138201f442e8999170a26e45f6892b03fe03dc38989a9085e11b40168c03077e03fc19640f783fe270c00789c110ba27145f78d611d062dd43968dc307fa00f426c4023816600544de80230d5a1c4c1ee80f713520a8421781450ade1c82011c6d501660e6c1b180771376010c4e1807d002a26f417b885d138a2fbc6b08df304fe0a3c14181310032432448780f70d061abc4028bf90d02280c5f5813b0f42104c4958355004607fc27740f7802a26f400c80b301ee34ac0a589fd0cb2037c090414b8736189431384d5092e02fc0418a031ea20c4a098c9c313321ca4396808d84fa1f543ff8811072601640a8814f011a1942059c0771376257409889bf029627145f78d610165052e098895d05da010c4e18dc1002a2174389814b133210bc3968eff0e5238fc1c58422829704c44df871313521d844ae82ed00ee26ec02189c300fa00544de801902963a74487858714420cac1e381ff0f0224aa0a5c6ad075e3b341d68a1713fa0c34374413192ba0bb402180771376270c00789c100fa00544de885d170a339c4dc89c50e2626a418a892b143e22f401683cb0ac9048e0dd8a81137104861cd831706260d1c0f740f7873600544de868117e2398c501825d017e2f0c0988c34816701dc4dd80431386003c4e0885d1b8240cc26f8120811b145c21c816e80ef1c4402189c305ee21744e2871519120ada030ca31130d010e00a89bd011a01844e2807700861e3203bc015137a01dc4df8061011a174c38a8999138a26a42178c8916822f5c5a28a31037a1652046c061138a00544de8077137e003c4e0885d13761a34046892b067607fc74b89b906e62ca45fc85e307a60edc381841f0bb226645ba851308ea02941aa408d802a26f403b89bf00c227144dd868d011a26e45f68122811b0d1c00a89bd00ee26fc03089c513761a342cd81230086014c4cc81bb1486261a030c3b1002a26f4314875d13320fac0068a4b0292058c4dc862f184e10ec2198711137629042cd81bb0d8e0c64245834712550056306801500c21bd44e14061876200544dc81571352183442e808d137e154c59884e1037627143ae82430e6e2f141f0817f050a161c1988347016624ac4ae806103820bb4283850905160ca2046c0151372055c2ce89a90c1a03dc4ae8ab905da27143848adf085d00560ab89a902fa270c0d6895d05da2ae41d889a9138a1d741ff82a90e6e0edc2b4867702c6057c7868015011a052c19883c71442243a0d6c17d1386055c4d4860d006203dc3ae89bf166227120bec5af02ae26a417b885d00fa004c0d6821b17da25741768dc1034e163c0d987c303ae08742d58815049210bc0d8820502fa26ea10ecdc1034e054c17685f5084906b64c3892b00fa055c4d481ad07560f7c22c8705043a0bb44e2895d08da0dc4190445982ae26a41df807d002621742c7842512ba11b448786910b0e2d1451084591bd6321c2a4446d87360d24864831316aa2662212c3bf1b82069c21543df8026) (ReplayFast.packedGroup 6 0x2461f582a9072618bc1d581d706a21174048814b04220b241a88557022e0f6a2abca3507b908460a5835111b6084404383db97120c82108c5ef11b6052c39c8715065a106c3b88fbd18fe30dc1988c57062902460eb835108ba0eac1f582a90c5e024438a8393075a0cb40708bed035a0c82070c8db0bde154475e8cf90aae0f6c1ec82e90422038476d8bd507f61bda2abc5ef19f230ac2a8875f06f604d43b8409183ae0d4422e83ab07d60aa41c9800f0592155c04883dc8aaf0b2431785fd0aa22f24072885f078e15561bd852f1d79154e1228e6282570a7c0954551888e17222a7c56f17e515362f98aa888c71c5411f44138a56118a0d2c0e303490bc62248fcd0b8a07ac15842ef8e6e146470b424f96920042094c3ab055604a41f582a905ca0c841a483f30a320b9419083eb055204a41a4839b17da18bc24a824f07e611142e483dd07260d4422e814505de0042094c3eb055218bc15582e5064204a41db835108ba14bc0be807103d63c241298fcd0e6a020a177c5ef073104a615582e506420e6c19183eb05ca0c8417882ef062a0aa41c980210022153438a82c917e615e42bb885f078e0f4c1bd812901c6104c73f80e48a9b0cb411f8dd888c7146403841a586fe0ad40d24399946a0b22044c089034a0e621f5c5af08c60fac31783ab0a931d9c2a3c7370a322982050c7670141150e4d889af0c6626d2231c39306e618c4154445d872618cc1b9420388c61fb43f98355040607c2165c5a30d32295a145c0f106a906a6381828a81df0b14077405783520b2a02ac05700a90da6306836887cb15cc1f2435988ba0d6205fc7a3017d14ee0358b80802b154400a452f8ab20052295c561002914962aa8014827304e400a413f827e0052247c48f002914662af80148a1f161400a449989320052264c5810029126e24d80148927124c00a428b8e0a0a2a02ac05509910da62d7836884c70cdc13141fb87a607ea27ac5350bc9135e46f837289870d8c83e445f8bfa117a25cc345159d129603787228227009408943998eae0e6224ec0290bfd125e0378ec4881f0d1c20742b38cca0aca1f6c02107d9122e345832c890f2df41a544819f020aa223ac8b5064511b6243814a88cf3e54008445995820eb2219c421194110be425801483df155c00a40418082279a01fc6fb0dee0b541ad4033807e00ca06ac07101aa3ec41ba81ee801f003c6b14425801e1c2a211c00f1f19107e007852e847f003c11f43ff801e14ea155c00f055504a6007812880b7003c02d43fd801e34b21f6c00f0bad0206007808087d7003c78843e1801e3e121efc00f0a8d0d86007836087bb003c49a43ad801e21c21d5c00f12f90ea6007876e8727003c4ef435f801e0d7a1b9c00f13c90dc6007876a86b7003c3b64351801e27aa1a5c00f13210d06007854c865b003c4d94329801e153a191c00f13450c86007894e862b003c48c430d801e1c5a173c00f0c110b2600789d6858f003c30142a9801e2732150c00f0c0d0a6e11e8353009d0a6679e8014852f08145fc8a9109a21a9a145c59f0b4210aa067c00f1d8625f205fc627017e1892019c0cf00650a16353824383e2209210ec9b51e7e14aa011cef30976008c65c8e371c663ab2104c98102e61cfa0efc57707d9075e2ad8014837b394c00a41b583ee1bfa0d6c309165d06960da8322825704ac125417f804200420bec55d00290086010801481cb039400a4157974e01c20a5c34b12cd004600889ec8283387c0c2413d8f8e113c125883b0c3104760e68d1106820c0c0a88528822b2d8c0c540ff8cb203de31386251a0a3c02069ce990e51001654182ed006a00141ad407d8e0616cc28a4075849a00e2011c0dd1f21002e005879c802b00544b940198af201d439e401581a600644dd8015128a008c4e1807d0e2230bc4e2885d17de1ca43968ba504fa060c131828e81a700644dd802313861c4439484a90dba164a030c0f90e79010e5f7828e8047008c4d4801913761c444e280431892034a021c9bf00860182069c01913761c444e2804318be257457080f6813b082401c4043803226ec01187111911008e66a8019801e270400a894510ba00644e1802300862664069852101fe0f1c1ee8681138a1304172833710be1e1c19389bd040e02742bc84b305061eb46998ae901e902761e383a10f62027207fc0191386034c0218999004600544a2871301ee27144df868d0e7a27143468bf910ba15e42bb80ff0bbe081c2598f7907ce330c13b40ff801e270419b82e510ba1694723828f1a660d5207bc76707423b4c1f540d38032270c01180d31352010c4cc8015128a0b1c08a89bc81a726a400c89c30046034c4de8ba105362712069c9bf004600644e180d305362714644809c81a7010c4cc89a9098610bc00c89c300460e841b18015128a217424e80ff0c3e27143ae8a5313723a5c2fc82a3051d010e00c89c30ba6026402140b38bbe178c2d284628087003c4e08015128a00644e1802315c226fc2e9829b137a168c4e2868d06c6217417283371652010c39e8a5d0af215dc1e9807b17f2261c2e187c31a0218dc0e980a6804700644e185d3002a008c4dc89870166266406989bd15c23fd44df40b3804626e44c38439001e27042cd895d002a251442e8a43038e02cc3c284310a2102ce2cd8a43039a))))) (q (q (q (ReplayFast.packedGroup 6 0xdb2149c2d7073a095c70a406388ce00fc1b9832109aa018c14985790aee0ba4741828e85d3108c02b803f06420d4423382e906e60d2c27b83ad0db619243258c2f03050ff609f818e872b21bc3d186250932126c249868100063af410c42e98d060b0c312849909262e240a580bf0d021f5a149c373155e0d2a107c6950e8902167418bef0e8a1cf2031c351185e0dcc08180850af215dc031408586e6040c7418bef0e7a1a4c04a40639d06025201fc337090e11d4414803f146216b201fc33707fa24ec1ca829300c60e0c20f802100ae1354211833105ba101c3408bad05d2000c01f820f1c9e20cc0424407883e0a4c2fb842305ba0cdc23a882900c60e0c02b83310d6a1bec275849117d2101a248c33708ea20a40108b4312a5122e35f854e88eb1c54149443785fe18921fec3370042254c1498ab907f90e5619b83950b5a00844a98293090e30c41fec71509150e56211831b80ae1522149c063066e00844a9894907fa16b46a68293090237d419b8a8d152e0bd4673831b00aa0e543a187d5099e15e413f4293866e00844a983fd1a9a018c1c184d508460cc4149843700e2067c23a873f078e0dc4205447585260e6421bc3370042254c1fe8d4d129211d421b842488eb0cdc010895307fa16b46a6894900c60e0c4228bf919ce37cc39f893b078e0c6c1ea8bf10bbe178c0a182830b4a114c17180a3088a12442134293883e0cdc010895307fa3534031838300ae108c16b81e7052611d421282571a8511d619b802112a60ff46a6843712910ff619b802112a625241fe84251d0a10de21b8f6687fb107c19b802112a6018c26a84230daa015c081860d07fa12042fe854912a235845f78df30abe11d46cb8563889215860be845e8abf07c440c827f0e5209f404686511b8214ce04a8e9887fb183419b802112a6018c21186d5108a015c1fe84750a92254429a87290f5635845f7864f04fe054c1c6808c87fb0cdc010895300c6108c02b8ae112a214d43d58d6117de09fc39483fd0d063a5c21bc31b0e7d0ff6422864f02a605241c6893b077f189469582ff892601c212dcbef0701018e03183370e5a075c4a84191827e201405f4063866e096c010895300c6353438a82fe80c7064419b872d12a21464295807108460cdc20f802112a6280449d83a106622ea4031419184b606442d6848709ee166217fc25b066e250c010895310520efc39e42fd896e2f5c147425b866e015c21185490e5a25420e7c73d0a66164a02bc25b083e0cdc21184d500ae073c5c38950858305f44fe42bb87a60f541c0425b8846107c26a8057039e2e1c1a841cf85ba29943b382ba80af015c160855f090218bc21181cf0e06096c17e80ab010216da17ec55f06960dcc01084670c5e0b0c581425b80ae0084160855f04b5073e02b80210582157c12d84230abe015c160834b06420b94240862f0e120ff405584750102073a12dc71507c108ce001825b0d81073e17f8d3080af157c0108467065a0dcc741847717ae157c0108467083e086c160848106420cb411983730c5e09fc3e682fd086e16e437181cf00ad10de08183fd0cce052404a823f0b2d0bf62af834b09ee0dca119c3730c5e0d445eb8e8305fa0dcc23b862f0b7e0d441a5862f086e37ec13f83ad0466054a2afc423083e086c19b82c1020600844a984810b5a121c2af862f1606352c2ad84f714fe2fbc3a0848b0c2602ac3c28475009210e4242455f866e0b042d684810abb2e144a843b58e2a20a219acb8902950b0601083b506960ed431782c10cc21ca41a842c18abe0ed41b98321066a119c2118331084a0b0c1608351179e0b245a483b508c50b061b984f7062a04240cf873f0cea18bc2ae82c10dbd0ed62af862f08460cc41d183370b5a0ed40cf84870ac219846a58b028ac313dc4a883710dc60b0445643b58abe16b419b862f19e6352c581848685770ed415d455f8c5e19ac33d866d0cb2008423384250292107c21182dd0abe0e8c19b89510ac61c542b045638846067c2338331128629fc55c83c712763af42034561908a252470780130e5632fc5688bef04de0e022afc33106420cd418a819f0aba0b4c38a885f059115761e383cd080e3af40a5403f800617f41748211007e236c27e455b89ee28c41e7c5790aee1cec37082771ba20f3c02b42038d1a17743848b750a06140428284cf0af2080a2a7c4990c490efe2d68475186214043468d530d2a0efc6ce850105061fbc61e851089ab0e8c19083350629127e3cf89e888bb1a041bd4433808e0ce411443db8b520f6a1f5c3d304fd0f6e2d58112817b17f416e80bd0b91051e189831703d20d82048c09102fd04a65a6832c8123051c1c9812901221c54191832d047e1404384860f0e790e66295807085370b7414d808485a708fc3a042118be61adc10782d30bda1bec21985c8828f08441d540b58e720bbc1d4854f0bfa02d409c85c90976117a05ac5fd03de14ac28c8147093e2eac03884d505b202d2108c62f07d60aa4094809104220f6c1c982c90e720c8c1cc845d0a9215ac295851900e2079c87a84a5085e094c2ac83c710bd156670e85cf027e039429284211f6a000a22ec3eb055208441c982c907b62fb419083510c7e19041d68c2f0306217c6b08bef07a60a3a1edc00f1402052a1cccf87065908461ee83990725) (q (ReplayFast.packedGroup 6 0x14c0d28ac88057075c00a802b20f615cc0aa871514da09547228a01038900ae00681d7002a013c01587150a56146403882d7146e0f1c733883306ed00ae19f8ceb1862055200ac1d7005600540cb823d14021a0c0f2c00d068e0ec4295903d086d065e006802b068e032e0eb804f0e2a0b1c2958519081e01c406581e480d3257c4ac8ae312ad0056006802b068e075c0278053002a2b24071846514060fec034860b003d01a616383c1048100ae0eb821b035e0a34034833f005608f45008dd31cae2fbc36b827f173616644d5890d032e14a211ecd2f1f4d07ce50084c30e763be2015c02b0d1a339c166402b9762003c3aa8f3b1a5e131c6e9807f0bd60a0c403802a80d31c5400681d70a3214ac038866714c20b5c0ec8fdd009e0a3483e823b01460b1c0d7800f0af201a4500807f0d0607d40f9823c80d3003c4af8965127601a44ac895712c21d1c74184ca8477126c11d842681fb03f40f7428d801a14ac28c8667050b01c412b84068503244c4888d8d12050196032899a84cf0034132c3b1181909564d0899d04ca2972128c2a307a103060608514849325243678d4d0bbe29745ba817901f5084621c8137018318d4060852c81631c9c06086d3060a09e41cb4065933e25040618f1e80bf267c1328d50801b00840064015874e1e540ed848c801b075c032805f002a02c40068955083617f46f3415b845e084441b400d801a070c6298493095e06041cc4015802a0eaa058c51900be019432d81911c2e02c2079c4d3050900564c081d7002a108c0d780f302b6176c5d8896f12ea24f44aa89770b360c9c5dd8be11ac212ca0adc0f303ae005421181af00be01944b78975127a25dc172815b07a60f540e5c59b1ac21d1c384843f051d063e2bc8daf0a25056e32d873f0d06056a079c1d7002a019402f860d0daa174c0c785db0e2a03ca0c7c05f00ca196c355815b8a560efa00ac05f00ca075c00a815b12de176c426897512aa25dc2cd82ed1be61d0438485770ae615e42818505096603d419e807e82b7196c0c883a701630dfc29585191dad0056032805f0cb61aac2458e2707fa189c2498d1b0a5600542928437077e0954140825107d20c5c00180d10162056c0c7405f8756017c4bc40b59de224c202fc0b50b46072c032805f0cd625dc5c984290e06144205ac98100ca017c335824904ce423c49e89771e860b942ed8709016a00f4491426780be0924032866b12ee28d455289228493072c02f80650cd62e4c2148715214d072e0eb896e80bf017c4c041698b3a18f40b4405f80be423c4ba805f03ae25bc4268bef094e1c544b84169839616e202fc1d70aee15e402f8bbd109a25bc4bc89770d2e3d9c07d8f4282cb10fc38440fb896638f202fc71500bd019607d83a903ae01940068a5302ca0bbc1dd828d04cd01960b480fb075226040eb884d12de25ec4ba817312ee06f449e8065151a166c39f831f040505a607d83a9049200340b485f308360bbc4aa426d8cc2189c3128895095e3492124c7151302075c4b78975109a017c4b8850117ae0fe2013c25d085d00960148025004e396442241af88b2211207dc0fb1302151453683a905de422207dc545177a260453681d712de25e44bd8975198e25dc07d8249219628ec4718dd50d12177c1b181af04da1fea1b3c549162109264268d2112f225ec4ba895509c228ec5f08dd30e7e0d9c124828f087e2cd22a4c83b0d71151638a852687cf0a3c1f3843f1ef10bbe177852b0211149e4c08d212055143e12b814089ab391c2a240f39762003c8448a8312de03cc4b841fd83fa258221dc28f04fe060c294843b1d3504ae3a3812a894f14041fc44378cce10da079c0f31822090e12186a489231044384442b8b1e10aa095cb491aa21a1c2638179025512060cd8f8288cf08fc5a44425928e252c1878c60825704ac51d4377858e06dc11e41ad8e72176c1e141198a9a2f1207dc975198e16da050c3b11d39018e1308d51135d015e249862a807f02fc501401f8736122c4378681000604fc1bd400f8042119c01f800f0d0603ec11f873c801f00fc07d823f0042119c0318057083e108c00f84250142003c39e40a1864202841a8832d075a06b200fc021007e108c031801f06a203ec11f8467065a0c841d6805709aa107c08c85fd090214d45bc8dfb057629fa18dc3770c4903ee01080fa81eb01cc1418ce30f5a03d207dc03f0846107c26a805700c60c6c38a82c9003e0d442338321075a03ec08c85fd0902358429a8c2f1be62fbc1478dfb03050ff624d862482330b7408c86fa81f7007c1a888050d5e2e240ce80fb02961a0428783fc8233007c1a882dd06423414248806d09f60cd416e8681186a201437581188923341426d86eb0c490c6e01f83210922052c5c4803f00c6108c18d8350892300fc0318423083e0b74198849117a20d42248c03f090f02443944463892642d2203c52708e9018e0108467007e0dcc20380630696015c20f852b0a3201c4231842505863d7c2a682a888c700fc21180570a3214ac038848b08ea052c2318a0088eb095c3a986810a4a36a2231c03f0a3214ac03886830f82052c2318c5e880f0084233803f06960dcc16484f70d1a107c10d8a31079e1cfa1cecdb90a2d018e010806286db2fe42ef85dd040e132a174ce830e7a129c39f420d841a) (ReplayFast.packedGroup 6 0xae0068353051a003433085471bce17cc03284f7006200ac20981e705ae07648388b5e8063011411a87b9090900ae0068a610766100402b8493118e2b1c11c4025802a009448b81d7067e00ac029894d00620d3c722405393ba2fbc4d0886d002a16bc58687a704c6014c1a78a0080a709e4063872715d234cc5d285170e06140c13f828303e21f5440882e30ffa0e5c0d5883b00b2195c30d402b83ae009448b833f13420054015894d04ce24cc08e871512ca40cc4ea402b818e017c3d34025802a00940eb802b015600c483d857300a61c547204053a0f608f41e68062806300341d8803100a60fdc1bd80e317f6104a055c00d00560ec400a841303d61142015c1d7004a31f40008015001a02ac05885790aee00ac2b98063105237344868929132e0f4c06387a709461cc414781bb087e349a015c1d7004a106c05580b10ade005438a856b110214641778731001a0b9c01584ff112a172473384af15b2040434040b1969206544cf40ab83ae009420d8015001a19842098519012608f401281d70836003400a8661082614640498921120a24ec38a8feb03fa1a340ff85df0e062ba2049c475093214ea02fc1bb0126349202ac52b0161009600a8267043600542d7802500be075c02a85730af215dc41489af121a265c03183d30d0e031c58687a704fe07c413c87bd0ffa074c28b85ab03560e1c30e405f804a0054025805f051a07cc11e405f809617cc1468de68097198400681190131009600a804b004a075c02a856f0e2a086c00a805f013b28dc1e784f700cb262c673895680bf0bbc015c3290e6214642e7844b095e10840154055801a41ec0ca80c2804b005438a80250097079c2094025802a00943308d25065212bc85a862509ce1394015c0fd0a79009604c800c802b003400a810300ca00944e58965079a00ac4c787410ae615e40eb8e451342001421c833b126614ac28c85170172103a024c2ed0b361dcc38486c70a0603d2015c025001e2534015813713b900ae0328025202225941768015001a02ac4d08c5f0af21c540654025804a019402a402580ca00940eb907b00be15cc0e28155191e339c38a89d2804b019401280150056395c04e810306762fbc741827f0f0a01240258ce715722804341812703ca1c544944127832e298c4c5409d802a0094032802b1cae040c5f78e83013a0a3c09383cd157205960028a00824f21244ac8957014334e457681c1087d027672b8bef1d060a3c13f82830f661e143e2809d0092012e4ac8a6312ad00ae050800c804b075c00a810300ca003c5d880250e4e00ac20d8b8d1fd6248449d8a9d024e1b4c6498f790e120844025402b80ca003c5d881d70436009472b8e830bd609fc14782830faa1ecc3e2809d127600ac4ac4065802a003403289cb051a27742ce81651be243244c781bb148626820b2c065051a2774007894d026f075c4d089cb10da263c3a386cb162e10e42bd4065851a01944e48d23026e24b439e8f3b1ec21c544e341379392348c10d873f16922624095c4f7079d01961468015001a01941a48df121922b240dd80b9168e26344cf8137148501961b1800d001e075c0958064826f1c0c09b412b804a395c7418bef04fe07c414787d50ffa00ac1b3894a8177069448f40b18cce0034245851908ea01c2015c2e50e8e10fc7bc87090162104200ac0bb002a00ac499896505da0f348088ef10e2a2752015c0bb005601564af83cd14ba271c4318c5e8057005463e80bb03ae0004015823d140201fc65a82ed079a2ae45f08005041e0b440748929082207dc0b2402b98fa0004290812b0af215dc38a802b00aa374c673807f196a0bb41e68a01000a0a3c49781f701d210fc248412b8e2a41f205dc015017604ac4ee8933146a27540eb8715067d05a645c85070a1206d2095c0bb002a04ac4e4892d1ec22d2443189c6825704ac05d800d002a075c0de899f122a05a438a8605135d06f66a88687078e154c51d416994da2ef45cb412b81760d8c00a8c7d001a1c9c1af812b10da272c4ee8933129a3ca415c81cd0e0104ae00a80bb06c631f400681d700ca06bc0ca85790aee04ac69189c91222251c496873f018e1d6c1e984a307cd04ae0958d4b061e252c212891f057a3a0c30a85b90c2e05a40e087fa825704ac49882f3122902ee0eb811d002a075c0de80bb002a075c2b9824910523cec4cb892905e62432124c0bb002a09541248911128e24b438a89c7007a2ba2124c255002a31f412489031202073438a81270501092612a80bb002a15dc63e80011d060b1c179871504910b1e05d80150af231f4000891f05ca072c38a892e84ab00540eb89270e2a35dc4ce86ed165102ee00a81d7023a02ec0dec9cb126626844a682f3122d047600683a1037a14ac28c807104ae302c1bf83f7101902ee00a81d718fa047405d41a59a9a2ca44a4411d9462262449f890905e6249205dcddb0002266c4a08927121643f417280bb0bd6395c042827f082204720cbc95919ce267204ecce700fe32d417683cd01390156555895f120a258434682f51d2e015425980c5087504ae31886cb025506560d7800f169224544a582e507ea397c5ad8fa304f20652065c00f035e272c4a689d504c6072a015c9a112b2339c616401583ae003400a802b068e014c83d857301960552029c00d0762))) (q (ReplayFast.packedGroup 6 0x29c3948dfb0ba618bc10f86390c9a1aac1ca8d2f14aa2de40bd80fd8366208c00c8380814f003420d80c90ba63e744da8f3f0e7a05ec0538fbb0e0616743f58a7d0485029e006868312d221d4317839513c218ec17280a681eb086400140ef89a2090a073c14f097d03264a380c9001a1572064c93d001a254c4a88729001a25344a389510ba618bc10f86390d560e5449d8bb101630f342f584d480b718bc060821e80ab33140594025801a00944d2899b00b613ca012c05b004a251c00689cf139630bc0478dc31056395c5f78e830eb10096007802500b601540584025801e0084006805b01621d1c4f388750216395c1728bef1d060a3c21f8583004902c60068951170a2532055c00d1945016e007800d00b60c8c1a5835106420aa406482c917962bb428180b10155032602d832301021c5409440ab801a0d44396838f185e0aa443d80aa80b7016c4a0833700b6266c01089a712de00344d289411bf630bc42a853517122564061892721fa0a9412d405b801e003436a805b10c2273c4a38989185e1bd439687290c1a00841c7867f13a210d474c8bef174a145c06382630129016e01080c900b6032402a80e38e2a032e00689ef17de21d479f84a713690326006802112a221144a9893f0e5210e45768bef0c9e193439687070a2e2e940a881831c8e0a3a03ec00d12fd016e01080c900ab37ec02a8a4900fa016a02ac7050e0e0152064c00d10ea27bc4ec87ab05ca2fbc0e5407d8e06168403e40c18d560e5203ec59f1926044c03e83068163193c3268747022502ae282849d0a2d01563a387091bf630bc02a409d8afa1d040ba8bda813304e44fe819080cb166c01787630c01016e3a3805a80c734fc3f5860080b737ec617886702a610c4384805585d6127417d85ba80a725c4280871f096e1fac0c18263051d012e1cf804a806300344f789d11272344c4f140158aee1a7439e400d802a014c0064015802a05fc00a837300aa0e4c018846680ab00c402a801505920cb4006834b01320c8c11f8b5680ab0054018823f06e601541c98021049d015600a871100220054018832d051a2ae40a54031801a00c4029c7670a8e19cc209404b8d021032018c021002a004401882c301220dcc581834a80631c5400a837300220b24146802b99ce052a012c70919263de40604015804200544f48053127200ac012804b13b63d844f1803105ce070a025c0150096014c4d3802b001a009402a80510e2a1acc1ef805b0212104c0f58d2680b70d240cf80d902490156015801500a624e419d804b13d2269c43c891d0e2a26dc359832f1bb203142b8899509ee011c67d80ef08521b8c512822a80a700ac00682650049012e01583b7004900ae00a89e913a2009401589390676075c4d3804b13b6016c2cd81ff16521b6428c8225037616d4073404b802a075c4d389d1005624e419d89e910f2066c4ca84810c8e13dc02a8cfb12d60bb461385170b3219140b6814d0cf100ae00a802503ae269c006852b0a32103c05c819b0a2d009600a80250056012c0298fa113d2278c49c800f12a6075c4d3810305ca21e44ca84f70fa61d2c0318a310b3205b40328429086a173c33c81bb01922a8a032c47f0a2e133c064809480c71cc41774053802a00ac4f1895313d221e410d81d7134e014c4ed849f15a22fe44ca84f7198a340446282770f9a17c42188f7880a7018c012404b802a003c4a989e9123a012c49c899509ee011c67d81d7134e2c343d3843502220ee4574404b802a254c48e802b004a16bc4f488790436075c4d38b0d018e1e9c0dd82790096276c24f8bf9073a074c3de87c308623de40d9404b923a254c4d380c70be6173438a8429055900ae0128015005600c47d0402b804a19840188015009627a44ca8de70be6104c2958a3116d615bc2578ad913f207bc0b08ea2804b005401281d70901009600a89d103ae269c4f4895305ca003c43c828d12d633c44ca866f0e12324c1084015804a0034015834907620054209804583d60c42015c045002a00940eb802b134225344ee800f17de098c081805308260bbc3988ba500ca24cc13f826b131e28d44ea809d0e2a098204ec94d05ca21b4666859502a603240a784d680cb21b40f3854d1a4e27542598f30808b075c022841b001e0094081809d1fd624844ab893b1cae2fbc27b8064813b075c022802b004a040c00a82ef0826146439884ff061615bc2b985790aee02743438d51078e02ac29b856b05ce3ba42e58215112a0a1c20b82bf027e1494072800308d213a2055c02b06160ed4022800f03ae00ac1858025020615e42bb809d1aa202c40d7841b0156019427b871519d502c6095892481571a1c00a85af0e4e11cc4c1892706ca0b9474186e11a02029c13f82210fca30ea04ec00f129624c44cf8cc100cb0b946c38599012a03240a78304808b086c0158015008a017c031c4130cee153202fc09d20f5011600781d7035e003401283530056005417780c3082614ac28c87310a9a079c16b91070ad612940db825304720114031894b1a66017a031cb491aa215bc1e3855880bf29b44c68cc113a60b9451886e109062fe42bc8c0f099500ae007802502060054018802b00a7259480883cd0a42317c2bc80051c8900ae00a81d7004a00ac018826d1bce179c17340318cc2003420985190125) (q (ReplayFast.packedGroup 6 0x16e02d8136842b00941904207864204dc16482070e5108465d08392840f04dc326864f075a30bc0a98df31ac22f5c13f40198012006438a819283fb13e460d827e81f32fbc07c873d0e7e15dc1f54025971204da00cc009004a0064154400d801a150a020c00d008107ce0068c4483cb00343a4410b801a042a0ecc00d06d1075e00690d083a700343ba40b7801a02da0e8c00d09c5073600686c28397003435d41c7801a1d920e2c00d0cf9070e0068582838300347f441bd801a100a057c00d015d06de0068588836b00341f141b3801a3aaa097c00d025d06ae0068270834b003437941a1801a3cfa0cbc00d1ed906560068f92832700341f04191801a3efa0c5c00d1e4105fe0068f7a82db00347dc409b801a026a0b5c00d10e9059e00689e082ab00341b8413d801a0d6a09bc00d06a104b600689508213003448d4105801a269207ec00d13cd033600689d8814700344f7409d801a26d2032c00d0ad9018e00689ce80b3003449b4055801a25a200cc00d06a200645bf839280330064018c12d01321a04264811c80330034190833506a100260108019128e00c400489c713962744105800d14ba273c39e8179011e21846b08b2f185e01dc3ac80278316374415187ef00a90026010801912ea003400c89cf13a200c44a3802500123cec4d58b2f1e922e244af8741078e04b2004c00d003227444e78031138e35844a38b8912be0094290886100b214bc04c8ebd0f2a2b2c0048df30bd616942d3828f06aa028c09b802680b300344e7821f01f900260068019139e00c44e38947004a14345658357001a273c3848d611be617ac0f08009051e1efc3d28c2f0eb21ca4254805903a62a8c05480cd0a1610742c98e99020a177202cc03d0b250066010800d0062006402c89d9170a275202cc00d0032042c01887ab0b3600bc4018059077a279c39e84410af209fc0f887cd0fe60b945948709118a0daa02cc00d013a042a00cc031003225dc00c80311556260449e800d00ca25fa00cc031004a016400c806302122aac172813d029b304410386bc827b00342cd870916da30bc29a805d0ffa06cc41187cb03161f9c5c4850d027a17544f18c690b72106421e81c7059605aa09ec59b0e1225ac36a860d025a0f1c34083270f0e130410280ad0d4e305c171412d81321552084c031013b2aac032c59b16da30bc032406380b200642cd8b6d00622aac36a80250a1a254c01787ab00c61c1c04e85210212370449d86f50e5a0e0c04c87950bd60a3c0f0812d0f7e002410d81d10b76106428580a3056e04de24d856f03dd04b6383891f054e07fc195841d015a142a04ec59b005e14d45b6882912862de437e805d10860274134406392a600640188aab00b2018c0848dc112761bd43968383024b02641bd82b50d0210bc08ec49903dd04264a9859b16da2fbc37e40638b362db4414894316f2018a00cc0590062276c01889490daa098c6fd88650a6a30bc0c1881d02122dfc00c41099bf614d46178ba511cd009e39e8cad0d06028c24d862d004e07ba039c7eb0969016600686d500620094286895113b227bc2cd802f0f5601cc29081090e0e3adc08e83630bd607840f8807b00121ff43e5824b024a183404c80591d36106428580a9015a0c143c38383078e1e541be80a304ba126c093c42f03dd0166006859b005e1eac38385eb03e220640f080090fb21ea475b88750ca601642548397060a02a4464800b083a3a642c98a95020b041439d8786824b00344f789e11f26064c20e8afe823b00344ec81090e0e3adc3d5859b005e25a45f081e100f61ed43e58fb900fe32d442f8075840a01d2084c00d1b1a2762039c00d13de1eac2cd802f10ea26d408485070a122f5c03988b9152104262cd87091bf20bac00689ef10ea26d410e87eb08b503264ed8ae70a460b940ff8a1f165205d4181822517161a6404b4031804200c4064800d0daa042a064c03101920424093811d1712023c617895f1cae262427b88c30249049e00686d51ef62e146918b66824b1ca431786490eb2059c06b411d80622e14084c00d00621b544c986c317361c544da40c1801a273c36a89e11e4204b435c8b491aa20a7c266838702f21c6a053c00d132500c600680c9004a029c4f789e913a221e44ca8b891bf630bc4b580310bee0fb44f18c690b3a004c5db842d13020b9438481530376071c14d829103ea02b4596403193d200c40608980814f029c4ba80a7021225ea06bc48b01ad0426006811d014e03242fb810906b6049409386ab170e11f437b412786c6087c39581af071e0e444bc8bb70a6a318400a82e51c8e0c240e3813d02a504960648b8912a90476053897b001a029c1ad810902331ca4317821f0d56189c3128d05080a0962084c00d12fe029e0538109001a272c08989ce8213029c064810902261ca4436862f043e193c3268c2f1712054c4b28bef04c60e5413f86831ca9044e39482dd0bee18bc10f8415091613f42214109801a029c4f38715001a032417282dd0bee00944da8f3f18be25a45eb82630212264c6d8811301830b040604113801a21d40d089e10b721c2400a81c70a121bfa084c62f039d029e053841b12be00344e789cb0203016c39440fd801a2082053c00d0192174c05389e710da24cc0e68d131bf614d461782a501f9029e38a841b0192) (ReplayFast.packedGroup 6 0xcc05fc715040e0382019c019000e002c016841b1f4200cc66b402d845e225467f400b800e01e400589a712a60fb43968729185e0e3c10089e30c7e1c5443c86b3136e0cbc40a842a80170064049800b018606bc1f28715135e00944a1400b801624ec6e0802c8017295400540938d5619641ca815b19fd01e600c80070063236c2b0402d835e002c49d894b17c228040d380130319002e5c48030800f0064005841b000e00441d58137090e052c32c8157013200b41cf8ebd077e124c3588126805b01e403a82d5085d001e0168981000e002c016896f083601f407a8954805b002c00380190b5e1b5401689db134e028c43c895312723e8461787290e5a09f41c182010192278c0098cb31d6216c40c1843107721f3c6f1402d800e002c08380190126065c09680cd00b204ec6b0816b0daa196417281ff1de21d8c7238b2d078e09fc14781f103c202fc3e687f30f5e1a0c6aa802d0caa1cf42f180b3087e11e482d818e8127001c0058107003216bc36a87290ef21cb41c180c70126252448f82b7146a15bc03a894a81271cb41c1827d0ef216bc36a8c2f019216bc04940c78e5a1ca413e8ba517de1de420d89211f8a24ec51a8c2f0cfe12ac74c85110a2e1c0c063830115ce0252083c6d51282041442a899d124e30bc6b0844d1be61d8c0e48b2d04fe054c04b87b704521ca474c81070331055e11f82d30e7a0f1c34180be80f3026403a8795099210bc3bb86810d62152a005c007003216bc00589db134e028c43c8953171225ac4c08c2f03961cb413e8383040203244f185a30b6232cc3ee844f0862140c1028327165a05d41eb80790d36091a064c6d50c1a19fc25480b50b25002e003800b019225bc03e80f5803216bc394893d0e5a0e0c13e8779185e0f944b880f501f300944bc40f58daa183433f8099095212ac3ca85930a2e15bc05c80c703de241c24d823081933ff403e40b58ade01d2005c00b000e02d406140bf8132433c3138625077e0ff412e8499073e03d205ac2dd003217f42d780bf02d603346b080c902ce168c5f9885f0af202d2064c6590132073c2b7807503de12c475e40bf85ba1b5439487790c5e2fbc3968ba5039e0e0c2b780750126252c4a485a310be02d607d8b2081271ca4396827d174a2fbc3bc8c2f03da00943bc867f09563a646f98517018e025203ac09900e707bc24c845c80c30f944a1400b801601844a4893b19a6252a030c06117120654500406180aa00ce4248031804a258a005c007003219642fe81dd1b2d001e00383ab000e0064190800b0836052c164801100620cb411f8033042100c60a582c900620e4c09b8321075a0182019c6590e7a02fc3a0400b87560044186800b05920eb409b8033072601866b08bef03fa30bc0098156804b30bc07c400b804a052a003c00b1302001c20d800b12aa006409e806100fa423c0d7897900e607b44a440738026168c34b885f0bba24f47b38c2f0efe0a8c22a406181fe1a0c39f83c70a5e026470e400b800e002c03089db136e24e443c8359132901860058007083600640568061012601d2030c0070836002c00c80ad0daa024c37880611286383c597406180c2358405a8a3508b22fbc44683c5135d018661788651e72262c4d689d3125e05ec666877f00c2054c0c18073108605d42fa87cf0b2e14c40df847b1b8d02d64988ba11251024e32c852f0126079a056c84912c2256c490835912ad002e003841b0016254c4a4893b0062252c70785a32001002e29080070a1a1b5405a89db10f224e47d089950062278c2d1852301920b9458d81bf1966115c056800a816b001c20d80b5032e033402c8031027728d40b340b5970e04ec0188459016a07b661789d301f31dfc00980f8816b00646178d6105ca2fbc6f9827f016a007439a875f078e3bc442f8930816b0b9400c81ed0b9e11240be910718ee085c13590d902a6039470e8013078e02d20f6c1bb112a2a741c1838f02a60dfc25080e502720cca05fccad078e1a0c69580bf03da31dc1cf837a82771b544248961124230bc6b0895703fe2fbc6f981c9051e060c04b84f1086604ea03ac0cd03422fcc0b340078032001c09e8075040e11242fe84db05b2079e0be807080eb17f410385d103ce04d2003c0190bfa0b74003895300ea250c5978683042a383a03ac007129204b44a9893f1ac237cc5f7807b03e207843e587fd0f6a01d41b180311296383c0f2c5a31642234c009845709122bfc30a8641053901d64a4812d12762ec480483cd00fe32d43068d8b00e902a6102824c810b069c0098182800f0b7400c85fd010a028c066800703422fcc39e81670d0619646cb86fb085213ac05381e508fd001e04280cd014605ac16e80190bfa0b9410c83cd02da0f541e980a70066059c0ca85a3002a177c384836d00f607c400380a90f961ff457f830504de0a7210cc85f0e7e059c34182158cb212b2042c0190ac60212103c17d0cf5021600c85fd010904d60be80bc810b399400c403385ba17f432c8d97010a2f242a884490eee3af422f813500660dec02783f70481055e3bf8152817b14bc03840858cb202f202dcd2b02ad0066010801900120eaa00cc00900320c84154805b047e004409b83731bf60eb429a8c2f0306021202dc00900320cb400882a9040e08540a5813700b61ca207cc0f902a5)))) (q (q (ReplayFast.packedGroup 6 0xdbc6c580a880f340cc4924031800a00c400389611a5e2dd44b28117015900c600280310012256442489610e521cb45f7827d00f225946e185e102a2053c2898b010b321c0c27b820280f3002400389611ac21b5408b8921146a019e0468df304fd00c6018800480bb020c7d84031800e25846b08035120a255c0188a5d0e7e1d044b286a30af2045c13f89210f9a00ce02381ff1aa900c601a890510922584018896509ee2dd409580331b0e15e4023871d004d00d600383490a82162a019c68d1d0100c600389611ac21b5408b8921008e014c5f181ff044d006679c8d80800b0c3400c85210009006e01a820500fd0066004801b0032271c4e8895f10c23e3c4cd877317de13146b082ed00fe32d434b872d0abe12cc0914019803600644ed89a7021621e44b5859b16fe1b546e0853505da2db402e8153029a1c2441282970861006600c8961107e37045f78535174a0bb403c40198036166c52d8b6d003200240f9896112b2257c36a87ab0e5235843968b7f011a2fbc13f401b8a4200140198aab003600c44ed882b127231742cd82ed0a6a37046c48b29143e060c01cc4d10a7d00c65558031138e40cc4964031907e00c46c085351b822f841768e470aee1a8200dc007155607cc4b0896b1242257c36a8df31b1214d45f78d610c0209fc3ff872d0706053c0a889551d3a241425c816e800b05ac06680550146018c0b6859b05da37cc39f8a8310be2f8403f8cb500f6078400280670f961ed400d80391bc216ea019c033011f001c297808680f3391c4734073800e03740be852f081d00ce4bb884d12ea25544c08031907e0062004c2f7000f001c00483aa800f00cc0398009000e25ec426802100622602039c00900f900ce49e80098042002400380330e2a08fc1a58a3106e500ce003800906e60b240088321075a00cc09b402580c2011c38e8477008e370c0128183041e0a3c39f8dd104a100962be802480c3192c162872b04f231ea029c843151100966b7874080130084004800701fa014c0d08a31014d00260108008801f1de442a4009801e014c003810b001221144a6882916f205ec49f8aaf1086009c325872b04ea2c9a004c0530012018400380010216174c01880070002245c13089b105ca391c3b1802517b203bc39e4061800e042c41a803100a6001c085810300c100c674187630061014e38a80088063023c61780279cae0a3c6e181828017074c00580a28013001c029800902d604b4066810901fa0d0c172802700b207fc59680eb01d200c401080a280632dd46b0803d09b9009e00480530212086c0108007019a03f409683430216074c0e8803116ea0f541e98d61079e15cc14185910f121fbc02680730165002600480530746001c013884500422524481894d12a6247c5ba80bb03fe15e42bb87030e0a13bc26e40278012014c01080790746001c013810a80f30e8c00389d510da24cc48b82e5039201e4010810a80f307fc19580e901d63bc40a183d309ba025c01e8d1d0b290026010821b00a60e8c003810b001235344a48903129a2cbc39e8a5d07aa0f4c2bb827f05061e143f7812b079e0134059859100e70c940874009800e042c10d8093035e30bc004808f1cae01cc7418bef012901ce3468a5d00ee0f4c03c4009800e014c1d18c2f035e00244ea8df31ac20b940128bef13ba0a3c04d80730305026e1c7872b04f617ea039c4a11d7a1ca431784a90526164c038856f027201ca049c0070216086c0d78b8912c225943468df3185e023c03b807880a7014c0498021025a0cdc0048059000e033407e8f6102ce19c417281ff06563bc40ba816b0216074c6b08e8317f22ca414785a506aa029455182e71991024e02981030042001c0858007012621146a68949129a247c597873d14ba07fc2bc857707a60a0c14787ef1b4601dc059818309ee3b62049c41f0126009e04d868d165e009a04dc92f05ca07ec61781c917de395c04acdc311cd009e3468a5d0e7a15e42bb8c2f011e01dc0d780270701024e00389d510da24cc17281ff1de2072461783d507a6050c04a828f01a6060a030c00700c1014e010821b00a600c40534053800e042c10d80531a9a25244a6873d14ba04ac49f4079830617c417486e080a7040c003810b035e30bc39480530c922fbc0478e8307010186130810c80a7003c396838f174a2fbc3948c2f035e00242d7800713aa00946f985330cfd00ce3468a5d185e01dc04782ba8063033400380fd021607340e883cf0081001e0078006803337045f086fc800f0084003400b82da1cfa003c00b0756002c09b80310032001c019841b0296031c2434033826e006404984868063002c01883aa805b0f944b8400b801601f44c08019000e00cc016800b035e03e449e403380162604003800b00f201f438a893d1ffa30bc47a81af114a014a005c00b025a028c0b58019000e00c4082803308360154063871502ce02740d081c1013612dc0bd87eb05060b9440a80f10b1e0b8a019c105014605ac049816704c60b9438a809d0382026c2c782fd102a0a2a018c00b000e0064018841b017e0152018c0310031002e00c80070066031c005871500c2269c4a989e30d66144c39687290c7e0be413e83db0e11018607a8061128103d606481af004903264cf83e5135d031e35586590729002e0058019000e) (q (ReplayFast.packedGroup 6 0x17c4b24049867a02da00ec1d101990066011810b003a3be400c83cd00d1007600380230216012402a801d038a33ca00ec0070046012416f810b00aa41f42b781e90b9e12bc039801d02c207bc7b8900a80e7008c085862500ab35ec0da40498a42008c081810b03e60f343a085770af201cc0978aab03561cfc024820a804701544c080230e2a06b202ac097000a11b402a81a306763f3a04bc023017e01540898036810f021c0034037814605b401b40958d92001a049c33b00b1020e35a84fb0df5015638a8022806301641a28108804700c42ed898111ae14840118055000e001406790e7066217f40f48fbd06ba06cc18c405592de001419e8955109a25dc4ba874117de15dc0244023800a033c8738023000d00c6002803100aa01fe19e810880ab001c01880a300aa0334002816d0676016408b80630206028c0b58d610e8215cc2bc807300920412018c031061901a60028d2f12b6255c3a0831d17b500c600280970346025c0028c7d0662014400780691b8201fc2d786d517c2020c39480310c7e3d6a018c72900621cb2046c093000d020e003800518fa0cc404a407f800e025c0028c7d15560a841988051020601a46e0808d18be15bc37a807f0d06020c753849300e227f416d84ac80ff3e3c03f873e80a3001c02880350a823bcc753811f0a5e16f403886f5100a226204bc00700d2001408b809714120cf45f08dc1122620f44888d6109bd025e00381170dea001c04780050662025c0ed8a790621025e0038097184a06944fe8e86812f001c249849b01a20dd2046c0091556276c4e8819b134e166c5b686c70a2e219c08a408383de056461a407f8aee13d2034c00700121b54002896112d611b408b833d12be24142cd8d611be61cb403986f517de2564034860d00f309fc04640058042001201bc1a10e81001601b80a3000a05b405187410e2a068201bc021000a00dc041405d827a203c158404f800e17cc0f483790d8900960128930808b001c2f984bc806f00845c38729006e042c02785af008a000402e907b01623eac3968be11b8215dc368803080bb00dc02e80450002042c002860d00f2025c38a823c808b00dc085804f000a040c0228fab157201fa022c007069204cc0aa872d07060114035819f055d0116003848b069204cc022806f0152124c157819d046502c6324863f13b9017601b804f000a1ca4010810b0c5e017483d85730e2a003202ec0070a5e3b3405880bb00ba39fc2f480df051206e205dc0070302079a058c00702fa1dc201bc7290176001402785ef0e2202c431785c90e2a10a48488f2d1566190431f872d006e0f3465a8a0118be0e34541869f02ee1a8201bc00912b200dc4ad40d3878e1d0482940c780121cb43548516817f001c2f784bc8177001402780b391b617bc00d81e6816317bc00d86ab045e33fc6cb88c7106e1c5423785ec812f317c042cdd303bd013e02786f480f300142e989e900f22592027c021009e025c01c404f809e001401080838e2a235a027c0210c1a001404b8083009e02c431789fd010a0524559872b016625ac4e889a7132a24e448e89b7071627fc57180471bb211c40d440b38daa00142e98079047902c60038097000a020c02786ab0daa008430686250c4e124c63a8ecd062e02e405880050ba601e46af40b183360ab2027c007000a0d1c2fb82dd082a3b3428d89fd0cbe02c40278f0718de231c51c849b01a902c67a5800681071aac05882c1000e14bc31383fd18ea3ec406f8289010502c600386ab0ea20c6a04bc71500090216753800680f30bb40584039821640443948b330c8633b200dcfbd000d0016010800480173bec0034005800a002c2ed8208800b002c4c0800b12ee176c09e800510be1cfc34180ff12f1002e00d800b000e006c0518055019a001408b838500b1006e01c801b021500e6003801b12d6276c00285af0daa045c49c8079134e07fc17688791de21cb439483c907960e341c580390cfe12a425585930a2203cc2b34039810a3a4401c8f6680f3001c08b86d513b624e40ff82ed10f23bc41e483cb13e201e44db80f10b8222f203cc9db127207fc01a891d132a0ffc1e8804704e613b404b405d800e112422385c500b9006e00d830c80630e2c0a981e30cfd006e003801b0062001403c80b3000202ec05f806d00d60ebc394862f181a00ec17385c8817f33cc00e8064817729b40db84c51c8902ce0038155069235ec056806b075e03640cf8f0d055d02b60228cf3003902a60378cf309263a1a03cc0310daa01e44328d811b822f84394857705da2804723827f0b62090a03cc007000a00c408b80a9000201e201dc4af0076112a03cc7731b8201e2054c0310a42040c03f40958cb20074049c04500d630da03fcbe1079a059200ec00700de124c743801d15b20e22022c0071d9a0114038407997c2358414787b30f920214819807e8037001401a8031003600044c5807913aa374c0ef8a3080f300c400d8be11b821b546c0857705da0f345008e471b16090c00988e68037001401a8521006216bc0008095014a006c03c84c5012502966bd809b8e5e001a04ac007006a000429085af0daa045c00d807901271dcc6e08be11ac20a3c13f87b30f7e1f2404287cd00fe011c6aa81f901260e2c3964093801207546e3407f9e2605c417683cd00fe) (ReplayFast.packedGroup 6 0x26c5f5840d081601ac11b400f801601f400580030046005c38a800f00620164010816700160274051800302122f5c0b581a1002a2d140bd816917b1008e005807d0016005c01080a3032a0334031808f16a6016200bc0390009002e01086f50e52008c0138003002e0d8400580050c5e01dc437813f0e5a0e0c0c2818704ae024c0f7816305fd009e00280270015008e37a8729000a002c01d8017004601dc09f872d0706061c1bd81ef0312124c24d809500c900ee039820c806b0014013cb87003d008e37a800500161ca4317801f0a5e05f4058850f00e1005e37a80230016005c09e81188047005c005803507d9005e01180170de9003e0028089000617dc04382dd01be020c340800f06f5005e002800b0d562e1c695803f0f461a0407b80a500b5002e01086f5002e002c01d812f1556183439680030e5221cc13e80b70dde00240338b851d06084c01389c7007a031201dc01701560014394852f0c5e05f414240178076001404c8003002e002c0448075013615bc1e387411272276c48e89b703fe03b200bc017007500e6297809901620dfc12b81e6803b0c3400bc0190009002e01086f5001602ac002800b002e00744c0400b8dea002c0248039000a000c044809900ea026c2b780d280931bd40248728809b0f6412e80f280930014306800b0186086c0018363003221cc05b8049155601a43778e57170a1cb43248e830506017c05a8789009a0442034c6ef00ce1cb2005c7290016190c0478974801f2fac054400b843e002c047897a801700140658134800701a40078715000600844c0806d01420014005809f8a5e05f405c808500e1002e00580050142003c04f813f00ee1ca204fc0d9026901de31780d702fd01b6016806c801f027c001800b0042260407390a30e5a1ca413e806d0006002c396800506c6003c0b9892312ee25ec03b803d09b2034204fc09f14f203e2073c09f001603d4173817d0e5218bc073409f8016000c010809e800f2a94003401f803e001a01fc03f000d03fe0a3800681f30b3c00340f78242001a004c009056d03d616f800681e7398c00340f1822e001a077c2b3000d03ae362800681cf1dc400340df8ea2001a06ec133000d036624b800681ab29dc00340d180121782065ca4d000d02fe864800681733f3400340b5801212fa058ce33000d02be71a8006815b2fb400340a98f42001a052c0df000d028606e80068137280c0034097862e001a049c313000d022e1d2800681130e6c003408583d6001a03cc1e9000d01ce0ed800680d70d1c003405d8692001a005c021000601f4005806a80af04f404c8b3b01ee0504217862303dd002e003800500ae002c00180730bde3ef402e80070cb219ec1d2813901b239fc7004073861a000c02b800b0daa04f403980790e7e1a0c07f8f4280f325dc4b78009000a0d8c4918a350e522fbc5d283d300f21cb2039c007000a002c00180dd1de6081c178400b800e0d34005406d800625ba035c0031301015e02b8069800601f202bc0030077260437a8035800a007400bc0070132005a00ec005013229e41bf82b506f60f1c54283ef0e7e07bc0c486830936188404a83be802f097c3ca8e330cba015a001c0210006001c002839b003a0b3c1a483f30626125406884450cda2e4c00b80a300530c3400c8190802f005c001c007069200141cd801d0626125406883f3091e0b3c0378311088a109c0858155055e3b540ce8edd00061024235822308d2022a00bc007003a00141cd82cf06920fcc189849501a211143368b9306224324081848f084e114c186801908d2022434080031cc60a541228007000a1b541cd831301720c440dd85af006a1cb428b8a270a2600a4381803b002e2c6c49c403b80121c0c5f78ba5051e157c21f88d3036207dc4974037932a2494792898a806b001449389a7133a28d44cf8019061900760038005006a007401080370146432408280fd00c601640b58e57014e2fbc74180a1051d00de0038035000a432437a80af006e00ec02fc009000a0d8c43089cb0e5213dc3968dc301ce166201dc007000a00ec5c3801e80772aac01d4037931e2e144c4401d8042001c00290c9018600dc0e180350316028c00280a701fa086c2ad805f003900de0108035000a1bd402f80070012001486480350dea183408580c3043600dc5558729056e2fbc39680670c8604ac52e89c680cf00245d2800506c6019c4ea405f800e0e6c0ae801e80771cb4394827d000a0d8c3268439018d00d6003800521920d240a2803b00c604140e18007020a00141cd803500ab001400c80ca8077001c00281452192008a01ac167160a0762011c6f5000e00141cd80990032280c29c83c7016a1d0200cc00707360492002c021000a26042ed83c30e2a00142ed80230411001601a801900460014236803b0126068c62f800f010900ee19d89328073042c0de812f0ae60f9402040358032001463e8019000a024c0028019004600e401a810b08da2f848038dc11ba6363c4168026807300640028093004600640028039021601542364039800e3bcc25d8c78806f071c4ca40198032011401d8023007200da02acc5f04c22e1479d403b8e2a006600380230216001400c833100fe01240f4805f00aa1ca4056862f00da01ac01d85ce80bf008c08580050032012410d809b014a))) (q (ReplayFast.packedGroup 5 0x2600280ad0112000c2f788db003601c438a80a501c2025c2e383410a3d001e000807d0002002c00280ad01460644002852f013e147405d40018002002c0038003019d001e0028003015a31f2000c00113020004007800b0e2a005400e87150a4e000c00285ef000e236c00d8361016201c405280928003003c00580050e2a0054001800106c60114004891d13c626dc49c800d134e2ecc00989e9183a370c06880611329004e4d38715136e17bc62c400d801e002c00480b30215002600787150012003400a8003067e2b94064400d801e002438a8015001617bc00180c9001a0f942b98b2f14fe242c1688b45180a2f62006c0130006002c000800506c6265c394862f0c822e4c21480c68013003c0058715008a00540018001016633ac0048003001a2cc40128914801b003466d89ae801309840044015801e005401a8980802b002c00780150e2a005c00ec02d12dd005e0028003002e0d8400e80bd0116029407f4017809e18bc06e4015806a003e00b8015001e3eda00bc015001e002c51b83c707e200140018089015a03cc04d823702aa1d3200ac00f02160c34007800b000a005c851856f004600541e382088047124c33184631c4a07bc11180e4802f003c00b850d00160014306800306c602b4026811b085e03540d280010e521cb4317827d0046370c05a80c7029210a411d807101ca124c0f7402397de019a00bc023002e25ba011c0050016000c0568001002e26846bb8e831cae2fbc141899d124e000c485844d16522fe42f185a505c603a42ec4017800a002c001852f013e383405d401581620a62007c30d002a003c0058017130225dc42689791e86168c590802f07aa03ea00bc0050cb22cec04c8057085e07bc25880b0802b0054007801712dd00760378085015d005e007800b000a001c1168980800f01e42fe80070e1a19ec05280b8802b003c002803912dd003e00e86d5001600140568037001e000c000801513b624e44f183ff008e07fc758801308c21c743b48d54802b000c000800b000a02b400b892f13a6011c009801517de1c740fe85b102a61cac2308b3e802f001400580ad06c635846f98bef04fe01ec0f887cd0f961ff4019893121a60792007c003123a244c61c891480170084005807d0016018c007810501c6002c0668023002e059c0518195001e018c0018e97032207d403582dd115206ec0ec40238016018c066859b0146003c082816b01fa01040e981d10bba05e426780fb1519005e005800f020a0154031400f801601f4005800f002e0084051800501fa030400f8715013a31242bf4017819a00840028089000605540e883c701e6) (q (ReplayFast.packedGroup 4 0x2b4003c01100560b22002c00300020dca001c001000600241918005001617bc0038c590659002e000800906460204003812880130014059802100020eac001800902020012004c00100160f740a5801100120c5419c800718ae0cb2005c001011e0eaa004c0010756008400080bf029600441e682d3000f1c54002c021061a00041d58001000a006400440058002001407883dd00220b240038001029600445008001000a196407883dd00221a0c31284930002052c1e682ab0592002c392831480170174046400981221ca4001400580020eac0008011000a000400480990032026c624832c80131bd40014007946a0e4a002c001059200440a580070002000c002832305520d2c5e58d610a6a1cb46f9864f071a060c021400780020aac0a580110592023c1ee8009062a001c001805d00a100261e68724800f2ae4196400580020eb2001c137000300840008007000a041400181090e2a02740d08dd8800b000c0008109014605ac0058005019a01fc00481d30082074403e83d5015a01640ff803d1652050c09885e28013000403e80010146002c00280ad0051001e000807d0002000c03f800b000e029c28680a3021205ac2d78005015a0164023800901fa3a0c029800d02ce075c5a48d011b7e09fc3f280da801b001400f817d19e5) (ReplayFast.packedGroup 2 0x840018001000a0d2c00884f70e2a2e6c196400380020eac01080010592004400183930012155a001c00500020b24008800318420cb2001c001000600240c982e701de002c003804d02aa10bc170802300ca057c0ac811d0095001e00080070009002e0be80ea8013001400080030326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469411 : (runProg 6 (evenMask 217) (s2469411,get4 s2469411 0) p2469411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h58 h59 h61 h64 h91 h100 h105 h110 h112 h122 h123 h125 h188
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
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469411 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z909 27),Z1628,Z2691⟩,⟨⟨(R u71 Z303 71),Z3942,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2805⟩,⟨⟨(R Z526 u91 91),Z4015,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1286,(R u57 Z2067 57),Z2911⟩,⟨⟨(R u71 Z721 71),(R Z4101 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),Z2419,Z3327⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z963,(R u65 Z1670 65),Z2736⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3960,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),Z1905,Z2823⟩,⟨⟨Z577,Z4034,Z577,Z577⟩,(R u27 Z1334 27),Z2170,(R u123 Z3087 123)⟩,⟨⟨(R Z787 u112 112),Z4119,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1511,(R u57 Z2497 57),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,Z1718,Z2762⟩,⟨⟨Z431,Z3978,Z431,Z431⟩,Z1163,Z1958,Z2845⟩,⟨⟨Z625,Z4052,Z625,Z625⟩,Z1390,Z2253,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z849,(R Z4137 u45 45),Z849,Z849⟩,Z1531,Z2579,Z3491⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3925,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1051 u69 69),Z1763,Z2784⟩,⟨⟨Z468,(R Z3997 u45 45),Z468,Z468⟩,Z1212,(R u71 Z2000 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),(R u110 Z2365 110),Z3299⟩,⟨⟨Z878,Z4160,Z878,Z878⟩,Z1570,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R u1 Z17 1),(R u1 Z17 1)⟩,Z921,Z1635,(R Z2698 u100 100)⟩,⟨⟨(R u71 Z311 71),Z3946,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R (R Z1874 u5 5) u45 45),Z2809⟩,⟨⟨Z533,(R Z4020 u100 100),Z533,Z533⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2080 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u71 Z729 71),(R Z4106 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2424,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z976 u52 52) u148 148),Z1693,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3966,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1132 u151 151),(R u6 Z1921 6),Z2831⟩,⟨⟨Z583,Z4038,Z583,Z583⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2188,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z795 1),(R Z4123 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u57 Z2505 57),Z3417⟩⟩,⟨⟨⟨Z162,Z3911,Z162,Z162⟩,Z1022,Z1736,Z2767⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,(R Z1187 u32 32),(R u7 Z1968 7),Z2850⟩,⟨⟨Z633,Z4057,Z633,Z633⟩,Z1413,(R (R Z2271 u100 100) u112 112),(R u123 Z3243 123)⟩,⟨⟨Z856,Z4148,Z856,Z856⟩,(R u27 Z1545 27),(R (R Z2588 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3929,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1056 u69 69),Z1783,Z2788⟩,⟨⟨(R u27 Z477 27),Z4003,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1225 57),Z2005,Z2892⟩,⟨⟨(R u7 Z688 7),Z4088,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R u110 Z2377 110) u112 112),Z3308⟩,⟨⟨Z886,Z4164,Z886,Z886⟩,(R Z1582 u91 91),(R u123 Z2629 123),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z945 u91 91),Z1639,Z2704⟩,⟨⟨Z315,Z3952,Z315,Z315⟩,(R u70 Z1103 70),Z1884,Z2813⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4025,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z739,(R Z4110 u100 100),Z739,Z739⟩,Z1500,(R u48 Z2444 48),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z990,Z1699,Z2754⟩,⟨⟨(R u65 Z396 65),Z3970,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u110 (R u70 Z1940 70) 110),Z2836⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,Z1375,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u110 Z3198 110)⟩,⟨⟨(R Z814 u145 145),Z4128,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1520,Z2547,Z3441⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3915 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1034,(R Z1745 u100 100),Z2776⟩,⟨⟨Z450,(R Z3989 u32 32),Z450,Z450⟩,Z1194,(R u7 Z1977 7),Z2857⟩,⟨⟨(R u6 Z650 6),Z4061,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u110 Z2304 110),(R u123 Z3255 123)⟩,⟨⟨Z866,Z4152,Z866,Z866⟩,Z1550,(R Z2593 u122 122),Z3550⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3933,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),(R Z1795 u100 100),Z2793⟩,⟨⟨(R u27 Z490 27),Z4007,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2022 48),Z2902⟩,⟨⟨(R u7 Z697 7),(R Z4092 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u48 Z2387 48),(R Z3316 u112 112)⟩,⟨Z895,(R Z1586 u91 91),Z2675,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z950 u91 91),(R u1 Z1649 1),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3956 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),Z1892,Z2818⟩,⟨⟨Z569,Z4029,Z569,Z569⟩,(R Z1321 u122 122),(R u110 Z2154 110),Z3052⟩,⟨⟨(R Z760 u32 32),(R Z4114 u45 45),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1507 u32 32),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,Z1707,Z2758⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2840⟩,⟨⟨Z616,Z4047,Z616,Z616⟩,(R u27 Z1383 27),(R u123 Z2215 123),Z3211⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4133 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3919,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1041,Z1751,Z2780⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,Z1202,(R u71 Z1993 71),Z2863⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4079,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1422 u91 91),(R u110 Z2360 110),Z3291⟩,⟨⟨Z872,Z4156,Z872,Z872⟩,Z1562,Z2610,Z3602⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3937,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1074 6),Z1803,Z2800⟩,⟨⟨Z504,Z4011,Z504,Z504⟩,Z1275,Z2034,Z2907⟩,⟨⟨(R u7 Z706 7),(R Z4097 u32 32),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2392 48),Z3320⟩,⟨Z902,Z1621,Z2682,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R u1 Z6 1),(R u1 Z6 1)⟩,Z911,Z1631,(R Z2694 u100 100)⟩,⟨⟨(R u71 Z308 71),Z3943,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2806⟩,⟨⟨Z527,Z4016,Z527,Z527⟩,(R (R Z1291 u58 58) u154 154),(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z723 71),(R Z4102 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2420,Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z972 u148 148),(R u65 Z1673 65),Z2742⟩,⟨⟨Z368,(R Z3961 u45 45),Z368,Z368⟩,(R u7 Z1127 7),(R u6 Z1912 6),Z2824⟩,⟨⟨Z578,(R Z4035 u32 32),Z578,Z578⟩,(R u27 Z1336 27),Z2181,Z3096⟩,⟨⟨(R Z789 u112 112),Z4120,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1512,(R u57 Z2499 57),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z1724,Z2764⟩,⟨⟨Z433,Z3980,Z433,Z433⟩,Z1170,(R u7 Z1962 7),Z2846⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2259,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z850,(R Z4138 u45 45),Z850,Z850⟩,Z1532,Z2580,Z3495⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3926,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),Z1768,Z2785⟩,⟨⟨Z469,(R Z3998 u45 45),Z469,Z469⟩,Z1214,(R u71 Z2002 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4085,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1428,(R u110 Z2372 110),Z3301⟩,⟨⟨Z880,Z4161,Z880,Z880⟩,Z1575,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3750,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1636,(R Z2699 u100 100)⟩,⟨⟨(R u71 Z312 71),Z3947,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1879,Z2810⟩,⟨⟨Z538,Z4021,Z538,Z538⟩,Z1306,(R Z2086 u45 45),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z730 71),(R Z4107 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,(R Z2430 u112 112),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z977 u52 52) u148 148),Z1695,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3967,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u6 Z1924 6),Z2833⟩,⟨⟨Z586,(R Z4039 u45 45),Z586,Z586⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z798 1),Z4125,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u57 Z2506 57),Z3424⟩⟩,⟨⟨⟨Z163,Z3912,Z163,Z163⟩,(R Z1025 u5 5),(R Z1741 u100 100),Z2768⟩,⟨⟨Z442,Z3984,Z442,Z442⟩,(R Z1189 u32 32),(R u7 Z1971 7),Z2853⟩,⟨⟨(R u6 Z641 6),Z4058,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1414,(R Z2272 u112 112),(R u123 Z3244 123)⟩,⟨⟨Z858,Z4149,Z858,Z858⟩,(R u27 Z1546 27),(R (R Z2589 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3930,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1784,Z2790⟩,⟨⟨(R u27 Z480 27),Z4004,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1226 57),Z2011,Z2893⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),(R (R u110 Z2378 110) u112 112),(R Z3311 u112 112)⟩,⟨⟨Z889,Z4165,Z889,Z889⟩,(R Z1583 u91 91),Z2630,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,Z1640,Z2713⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3953 u32 32),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,Z1886,Z2814⟩,⟨⟨Z554,Z4026,Z554,Z554⟩,(R (R Z1318 u89 89) u122 122),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u48 Z743 48),(R Z4111 u100 100),(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1502 u32 32),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z3378⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,Z992,Z1701,Z2755⟩,⟨⟨(R u65 Z399 65),Z3971,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2837⟩,⟨⟨Z610,Z4044,Z610,Z610⟩,(R u27 Z1377 27),(R u123 Z2204 123),(R u110 Z3200 110)⟩,⟨⟨(R u65 Z821 65),Z4129,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2551,Z3443⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3916 u100 100),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1035,Z1746,Z2777⟩,⟨⟨Z451,(R Z3990 u32 32),Z451,Z451⟩,Z1196,(R u7 Z1978 7),Z2858⟩,⟨⟨(R u70 Z661 70),Z4062,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R u110 Z2306 110),(R u123 Z3256 123)⟩,⟨⟨Z868,Z4153,Z868,Z868⟩,(R u27 Z1552 27),Z2594,Z3551⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3934,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1069 6),(R Z1796 u100 100),Z2794⟩,⟨⟨(R u27 Z493 27),Z4008,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1234 57),Z2023,Z2903⟩,⟨⟨(R u7 Z700 7),(R (R Z4093 u32 32) u45 45),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u48 Z2388 48),Z3317⟩,⟨Z896,Z1614,Z2677,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,(R u1 Z1650 1),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3957,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),Z1895,Z2819⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,(R u27 Z1327 27),(R u110 Z2156 110),(R u123 Z3083 123)⟩,⟨⟨Z768,Z4116,Z768,Z768⟩,Z1508,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z1710,Z2759⟩,⟨⟨Z424,Z3975,Z424,Z424⟩,(R u71 Z1155 71),(R u110 (R u70 Z1949 70) 110),Z2841⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,(R u27 Z1384 27),(R u123 Z2216 123),Z3231⟩,⟨⟨Z845,(R Z4134 u45 45),Z845,Z845⟩,Z1528,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3920,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1043,Z1752,Z2781⟩,⟨⟨Z460,Z3994,Z460,Z460⟩,Z1204,(R u71 Z1994 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u91 91),(R u110 Z2361 110),Z3292⟩,⟨⟨Z873,Z4157,Z873,Z873⟩,Z1563,Z2613,Z3603⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3938,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1076 6),Z1806,Z2801⟩,⟨⟨Z507,Z4012,Z507,Z507⟩,Z1277,Z2040,Z2908⟩,⟨⟨(R u71 Z714 71),(R Z4098 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1477 u89 89) u125 125),Z2399,Z3321⟩,⟨(R u27 Z903 27),Z1622,Z2684,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z913 27),Z1633,(R Z2696 u100 100)⟩,⟨⟨(R u71 Z309 71),Z3944,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2807⟩,⟨⟨Z528,Z4018,Z528,Z528⟩,(R (R Z1292 u58 58) u154 154),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z726 71),(R Z4103 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2421,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3825,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z973 u52 52) u148 148),(R u65 Z1679 65),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),(R Z3962 u45 45),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u6 Z1915 6),Z2829⟩,⟨⟨Z579,(R Z4036 u100 100),Z579,Z579⟩,(R u27 Z1339 27),Z2183,(R Z3104 u122 122)⟩,⟨⟨(R Z791 u112 112),Z4121,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1513,(R u57 Z2502 57),Z3413⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,Z1004,Z1725,Z2765⟩,⟨⟨Z434,Z3981,Z434,Z434⟩,Z1176,(R u7 Z1965 7),Z2847⟩,⟨⟨(R Z628 u69 69),(R Z4054 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,Z2265,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨⟨Z852,(R Z4139 u45 45),Z852,Z852⟩,Z1533,Z2583,Z3501⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3927,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1054 u69 69),Z1769,Z2786⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2003 71),Z2886⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4086,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1430,(R u110 Z2374 110),Z3303⟩,⟨⟨Z882,Z4162,Z882,Z882⟩,Z1576,(R (R Z2620 u59 59) u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1637,Z2700⟩,⟨⟨(R u71 Z313 71),Z3948,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1881,Z2811⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4022,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1309,Z2117,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z732 71),(R Z4108 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R Z2432 u112 112),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3895,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z981,Z1696,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3968,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2834⟩,⟨⟨(R Z601 u5 5),Z4041,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z802 1),Z4126,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,Z2511,Z3425⟩⟩,⟨⟨⟨Z164,(R Z3913 u32 32),Z164,Z164⟩,(R Z1027 u5 5),(R Z1742 u100 100),Z2770⟩,⟨⟨Z443,Z3987,Z443,Z443⟩,Z1191,(R u7 Z1973 7),Z2854⟩,⟨⟨(R u6 Z644 6),Z4059,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R Z2274 u100 100) u112 112),Z3246⟩,⟨⟨Z860,Z4150,Z860,Z860⟩,(R u27 Z1547 27),(R (R Z2591 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3931,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1786,Z2791⟩,⟨⟨(R u27 Z484 27),Z4005,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2016 48),Z2896⟩,⟨⟨(R u7 Z694 7),(R (R Z4090 u32 32) u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R u110 Z2381 110) u112 112),(R Z3313 u112 112)⟩,⟨⟨Z892,Z4166,Z892,Z892⟩,Z1584,(R Z2643 u113 113),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z948 u91 91),(R u1 Z1644 1),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3954 u32 32),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,Z1889,Z2815⟩,⟨⟨Z558,Z4027,Z558,Z558⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u48 Z746 48),(R Z4112 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1503 u32 32),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z993,Z1704,Z2756⟩,⟨⟨(R u65 Z405 65),Z3972,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2838⟩,⟨⟨Z612,Z4045,Z612,Z612⟩,(R u27 Z1378 27),(R u123 Z2206 123),(R u110 Z3204 110)⟩,⟨⟨(R u65 Z824 65),Z4130,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2560,Z3446⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3917,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1037,Z1748,Z2778⟩,⟨⟨Z453,(R Z3991 u100 100),Z453,Z453⟩,Z1198,(R u71 Z1988 71),Z2859⟩,⟨⟨(R u70 Z664 70),(R Z4077 u32 32),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R u110 Z2311 110),Z3257⟩,⟨⟨Z870,Z4154,Z870,Z870⟩,(R u27 Z1553 27),Z2606,Z3598⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3935,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1071 6),(R Z1797 u100 100),Z2796⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u57 Z1235 57),(R u48 Z2025 48),Z2904⟩,⟨⟨(R u7 Z703 7),(R Z4095 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u48 Z2389 48),Z3318⟩,⟨Z898,Z1618,Z2678,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u1 Z1655 1),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3958,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2820⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,(R u27 Z1328 27),(R u110 Z2161 110),(R u123 Z3085 123)⟩,⟨⟨Z771,Z4117,Z771,Z771⟩,Z1509,(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z1715,Z2760⟩,⟨⟨Z425,Z3976,Z425,Z425⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2843⟩,⟨⟨Z619,(R Z4050 u32 32),Z619,Z619⟩,(R u27 Z1385 27),(R Z2218 u105 105),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z846,(R Z4135 u45 45),Z846,Z846⟩,Z1529,(R (R Z2566 u58 58) u178 178),Z3488⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3921 u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1045,Z1754,Z2782⟩,⟨⟨Z463,Z3995,Z463,Z463⟩,Z1207,(R u71 Z1997 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z673 70),(R Z4081 u45 45),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u91 91),(R u110 Z2362 110),Z3294⟩,⟨⟨Z875,Z4158,Z875,Z875⟩,Z1564,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3606⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3940,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1077 6),Z1812,Z2802⟩,⟨⟨(R Z521 u91 91),Z4013,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1280,(R (R Z2059 u100 100) u112 112),Z2909⟩,⟨⟨(R u71 Z717 71),(R Z4099 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),Z2401,Z3323⟩,⟨Z905,Z1626,Z2686,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3703,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z916 27),Z1634,(R Z2697 u100 100)⟩,⟨⟨(R u71 Z310 71),Z3945,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),Z1852,Z2808⟩,⟨⟨Z532,(R Z4019 u32 32),Z532,Z532⟩,(R (R Z1293 u58 58) u154 154),(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z727 71),(R (R Z4104 u45 45) u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2422,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z975 u52 52) u148 148),(R (R Z1687 u105 105) u113 113),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3965,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u6 Z1918 6),Z2830⟩,⟨⟨Z580,Z4037,Z580,Z580⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2185,Z3158⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,Z1514,(R u57 Z2503 57),Z3415⟩⟩,⟨⟨⟨Z161,Z3908,Z161,Z161⟩,Z1017,Z1727,Z2766⟩,⟨⟨Z437,Z3982,Z437,Z437⟩,(R Z1184 u32 32),(R u7 Z1967 7),Z2849⟩,⟨⟨(R Z630 u69 69),Z4056,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1412,(R (R Z2270 u100 100) u112 112),(R u123 Z3242 123)⟩,⟨⟨Z854,Z4147,Z854,Z854⟩,Z1534,Z2586,Z3517⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3928,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1055 u69 69),Z1772,Z2787⟩,⟨⟨Z474,Z4002,Z474,Z474⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2890⟩,⟨⟨Z686,Z4087,Z686,Z686⟩,Z1439,(R (R u110 Z2376 110) u112 112),Z3305⟩,⟨⟨Z884,Z4163,Z884,Z884⟩,(R Z1581 u91 91),(R u123 Z2625 123),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,Z1638,Z2701⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3951,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),Z1883,Z2812⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4023 u45 45),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1312,Z2126,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z735,(R Z4109 u100 100),Z735,Z735⟩,Z1499,(R Z2433 u112 112),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,Z1698,Z2753⟩,⟨⟨(R Z391 u137 137),Z3969,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2835⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4042,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z804 1),Z4127,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2541,Z3427⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3914 u32 32),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1032,Z1744,Z2771⟩,⟨⟨Z448,Z3988,Z448,Z448⟩,Z1193,(R u7 Z1976 7),Z2855⟩,⟨⟨(R u6 Z647 6),Z4060,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R (R Z2275 u100 100) u112 112),(R u123 Z3254 123)⟩,⟨⟨Z863,Z4151,Z863,Z863⟩,Z1549,(R (R Z2592 u113 113) u122 122),Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3932,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R Z1794 u100 100),Z2792⟩,⟨⟨Z487,Z4006,Z487,Z487⟩,(R u57 (R u27 Z1231 27) 57),(R u48 Z2019 48),Z2898⟩,⟨⟨(R u7 Z695 7),(R Z4091 u32 32),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1454 u61 61) u157 157),Z2382,(R Z3315 u112 112)⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,(R Z1585 u91 91),Z2674,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z949 u91 91),(R u1 Z1647 1),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3955 u100 100),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1116 7),Z1890,Z2817⟩,⟨⟨Z564,Z4028,Z564,Z564⟩,(R (R Z1320 u89 89) u122 122),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u48 Z752 48),Z4113,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1505 u32 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,Z1705,Z2757⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3973,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),(R u110 (R u70 Z1946 70) 110),Z2839⟩,⟨⟨Z613,Z4046,Z613,Z613⟩,(R u27 Z1379 27),(R u123 Z2213 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4131,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3469⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3918,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1039,Z1749,Z2779⟩,⟨⟨Z457,(R Z3992 u100 100),Z457,Z457⟩,Z1200,(R u71 Z1991 71),Z2862⟩,⟨⟨(R u70 Z667 70),(R Z4078 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨⟨Z871,Z4155,Z871,Z871⟩,(R Z1558 u32 32),Z2607,Z3599⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3936,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),Z1800,Z2797⟩,⟨⟨Z501,Z4010,Z501,Z501⟩,Z1269,(R u48 Z2028 48),Z2906⟩,⟨⟨(R u7 Z704 7),(R Z4096 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u48 Z2390 48),Z3319⟩,⟨(R u27 Z900 27),Z1620,Z2680,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z953,(R u1 Z1656 1),Z2730⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3959,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2821⟩,⟨⟨Z576,Z4032,Z576,Z576⟩,(R u27 Z1333 27),(R (R Z2167 u105 105) u122 122),(R u123 Z3086 123)⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,Z1510,(R u57 Z2496 57),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,Z1716,Z2761⟩,⟨⟨Z428,Z3977,Z428,Z428⟩,Z1158,(R u110 (R u70 Z1951 70) 110),Z2844⟩,⟨⟨Z622,(R Z4051 u100 100),Z622,Z622⟩,Z1389,Z2252,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z847,(R Z4136 u45 45),Z847,Z847⟩,Z1530,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3489⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3922 u45 45),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1048,Z1760,Z2783⟩,⟨⟨Z466,Z3996,Z466,Z466⟩,Z1210,(R u71 Z1999 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4083,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1425 u91 91),(R u110 Z2363 110),Z3297⟩,⟨⟨Z876,Z4159,Z876,Z876⟩,Z1569,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3608⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3941,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2803⟩,⟨⟨(R Z525 u91 91),Z4014,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1283,(R (R Z2063 u100 100) u112 112),Z2910⟩,⟨⟨(R u71 Z720 71),(R Z4100 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2408 u45 45),Z3325⟩,⟨(R u27 Z907 27),Z1627,Z2688,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469411 ok2469411)
