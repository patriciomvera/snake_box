import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9372022478413690945710) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3506535) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 139653681234026) (lf 139100906021045) (lf 139100906021045)) (lf 136903762026649)) (node (node (lf 1433745) (lf 1153060608667254972) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 15301910628) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 5838725143) (lf 3326221) (lf 5838725143) (lf 5838725143)) (node (lf 4228243499) (lf 15033573472) (lf 4228243499) (lf 4228243499)) (lf 113813212455107) (lf 1892455)) (node (node (lf 4093878293) (lf 3309881) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 128655343566906) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085573325) (lf 68726792478765))) (node (node (node (lf 873787397950718084) (lf 141303419347177) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 53332555767885)) (node (node (lf 1712273) (lf 1153061708313116862) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 11953940561512599404548) (lf 1585320401323032608)) (node (node (lf 10330428900450345598984) (lf 3375385) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 98966247473176) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3162439) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (lf 51132995625029) (lf 139104127639757))) (node (node (node (lf 1237127) (lf 679987) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 3539325) (lf 56627600613411) (lf 56627600613411)) (lf 864796144299262110) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 141303956250817) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 15033491552) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027736546106338197510) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3227941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 12886278184) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832738501) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3277139) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115755) (lf 16644751446) (lf 34638576115755) (lf 34638576115755)) (lf 120960574849172) (lf 62129856929895))) (node (node (node (lf 1679505) (lf 136904835801273) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 11275378728) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171361) (lf 69825498701911)) (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 10201735192) (lf 11611234469) (lf 11611234469)) (lf 15638077637) (lf 55531981545509)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 14631206964) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 123708011454621) (lf 3318163) (lf 123708011454621) (lf 123708011454621)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 14430036119) (lf 132507192090799)))) (node (node (node (node (lf 286739) (lf 1657386792662171696) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3441003) (lf 1351717) (lf 1351717)) (node (lf 106115557138589) (lf 16913465468) (lf 106115557138589) (lf 106115557138589)) (lf 16711884953)) (node (node (lf 1695879) (lf 210015244632126) (lf 1695879) (lf 1695879)) (node (lf 101716168319113) (lf 15704563818) (lf 101716168319113) (lf 101716168319113)) (lf 6644359235) (lf 8265145767599913156766)) (node (node (lf 118208171548823) (lf 3260687) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 15436226662) (lf 7449600047) (lf 7449600047)) (lf 129206375243971) (lf 1612349146651181094)) (node (node (lf 10537361557) (lf 3522875) (lf 10537361557) (lf 10537361557)) (node (lf 1396149973103820838) (lf 139650460008506) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15101206733) (lf 68727060930637))) (node (node (node (lf 303109) (lf 132507057660081) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 3506547) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 68725987057693)) (node (node (lf 3422724115) (lf 141304359002305) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 12080021511) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 119307280507029) (lf 3162395) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914795126800) (lf 117657945423896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6241787981) (lf 16175145191)) (node (node (lf 4228112411) (lf 3162443) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 126458065109076) (lf 136901614280857) (lf 136901614280857)) (lf 1531274456545771588) (lf 132507057823917))) (node (node (node (lf 9739988966106397196292) (lf 2040023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6912532515) (lf 3441023) (lf 6912532515) (lf 6912532515)) (lf 1144019321196232862) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 9482770506747171700928) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (lf 14430101703) (lf 6913040483)) (node (node (lf 7969822190145161576584) (lf 3227943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827363070096) (lf 123156577386536) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1695823) (lf 1925227)) (node (node (lf 1318945) (lf 3424597) (lf 1318945) (lf 1318945)) (node (lf 11584825526706189451290) (lf 15302606948) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232641470487) (lf 62129856897071))) (node (node (node (lf 1679533) (lf 208915598770268) (lf 1679533) (lf 1679533)) (node (lf 31339370061861) (lf 12483338298) (lf 31339370061861) (lf 31339370061861)) (lf 141300197728417) (lf 69825364418639)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 12080783412) (lf 12685025453) (lf 12685025453)) (lf 15638143185) (lf 1603336999258325028)) (node (node (lf 120409073901723) (lf 3375413) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 128654940913716) (lf 31339638464533) (lf 31339638464533)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 8265006124671624773776) (lf 3490145) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860077) (lf 131956697071716) (lf 68723570860077) (lf 68723570860077)) (lf 119311441764505) (lf 140203907735759)))) (node (node (node (node (lf 1335429) (lf 132507192107241) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3342701) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 17249067247) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 2031749) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 9371950412022486253726)) (node (node (lf 963857191877664902) (lf 3391763) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16040468655) (lf 16107315312) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 16040927463)) (node (node (lf 12684894365) (lf 3277119) (lf 12684894365) (lf 12684894365)) (node (lf 1396149972701069334) (lf 15033958496) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 8855446076609906966672) (lf 110016382146554406048989228))) (node (node (node (lf 1351813) (lf 9445818464107210014928) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 12839492374438441746460)) (node (node (lf 5570256915) (lf 141304358772929) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 1572999) (lf 102815948431523) (lf 102815948431523)) (lf 15369609413) (lf 123710025113761)) (node (node (lf 119309428007063) (lf 3178785) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 126454038577176) (lf 132503030849709) (lf 132503030849709)) (lf 7315628109) (lf 15638257833)) (node (node (lf 6375858207) (lf 3293515) (lf 6375858207) (lf 6375858207)) (node (lf 136901614182553) (lf 138552693194836) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545656852) (lf 139104127590573))) (node (node (node (lf 237585) (lf 139654621610198) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 1105925) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3162371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 16107233392) (lf 7315234859) (lf 7315234859)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 32437539397651) (lf 3457321) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 61030076801067)) (node (node (lf 10625756950164884652048) (lf 3359063) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103916399583387) (lf 2031834) (lf 103916399583387) (lf 103916399583387)) (lf 1540282755446358038) (lf 69826438324303))) (node (node (node (lf 647185) (lf 1711436585126035516) (lf 647185) (lf 647185)) (node (lf 10920724715757726105608) (lf 14228168788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 1573009) (lf 15906349229) (lf 15906349229)) (lf 972891882010476680) (lf 130307766132901)) (node (node (lf 981886983952629915) (lf 3506485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464594523139899412) (lf 139650057355316) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 62129722712165)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (node (lf 11658617006051033448476) (lf 128658296356966) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 16711885015) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 141303419363561) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3408241) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697948) (lf 999920078253801626)) (node (node (lf 663569) (lf 17114718431) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 17046741118) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 12986944728738600452128)) (node (node (lf 13745439023113) (lf 3227925) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 16912621692) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3195205) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 16107700336) (lf 3825541145) (lf 3825541145)) (lf 5839151171) (lf 132507057873069))) (node (node (node (lf 188423) (lf 9445818464106941382832) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117039) (lf 123709890977949)) (node (node (lf 10403111059) (lf 141304224686305) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 14362402902) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 123709890896033)) (node (node (lf 101715094446217) (lf 3391779) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 138548666662936) (lf 106114751766697) (lf 106114751766697)) (lf 15906480331) (lf 16712016101)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (node (lf 1116994424494424216) (lf 125358687682646) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 120960776315076) (lf 9298240007368015970476))) (node (node (node (lf 630813) (lf 16712016057) (lf 630813) (lf 630813)) (node (lf 1035920284480454790) (lf 1187973) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691323553) (lf 9298154428528259072156)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 16912539772) (lf 4094009381) (lf 4094009381)) (lf 14564335815) (lf 7181459491)) (node (node (lf 87421711769747) (lf 3244331) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 123705863954585) (lf 3490135) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466222637210) (lf 126458870415456) (lf 104466222637210) (lf 104466222637210)) (lf 14967054551) (lf 110620845065368920025317422))) (node (node (node (lf 647199) (lf 140754468831452) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 1785989) (lf 92919941079177) (lf 92919941079177)) (lf 9445602263833815416992) (lf 140202833862871)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 14362484822) (lf 3288719399) (lf 3288719399)) (lf 1044953874766004360) (lf 129757943210148)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524836) (lf 14631256122) (lf 103366442524836) (lf 103366442524836)) (lf 62128917192781) (lf 68726792478821)) (node (node (lf 6644097059) (lf 3359079) (lf 6644097059) (lf 6644097059)) (node (lf 106115557187741) (lf 139653412798566) (lf 106115557187741) (lf 106115557187741)) (lf 136904298930389) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 155655) (lf 1974385) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 16644964464) (lf 139100906021037) (lf 139100906021037)) (lf 16711950553)) (node (node (lf 1695889) (lf 2089087) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 15435874309) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 140202699612367)) (node (node (lf 84023517438318590189256710) (lf 3162383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 15301640209) (lf 7449468971) (lf 7449468971)) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 6241361941) (lf 3359035) (lf 6241361941) (lf 6241361941)) (node (lf 3825623063) (lf 131953878499386) (lf 3825623063) (lf 3825623063)) (lf 15101206735) (lf 68727060930661))) (node (node (node (lf 1089541) (lf 132507057856689) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (lf 4228341807) (lf 68725987057749)) (node (node (lf 1204243) (lf 141304359002361) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 13758931139) (lf 123710025212121)) (node (node (lf 10330428900450345582600) (lf 3408153) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 102264782405656) (lf 62125695688745) (lf 62125695688745)) (lf 6241755211) (lf 15638257893)) (node (node (lf 4228128799) (lf 3211591) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 14631469140) (lf 136902151184565) (lf 136902151184565)) (lf 51132995624981) (lf 139104127639725))) (node (node (node (lf 1368199) (lf 203416228479026) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 3359103) (lf 3154452519) (lf 3154452519)) (lf 1144019871287689390) (lf 139103053766813)) (node (node (lf 46731190509587) (lf 141303956119745) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 15301640199) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13893165251) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3309861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 116559507521576) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480325) (lf 16175145129)) (node (node (lf 14966579351) (lf 3342675) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 138552827412566) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 990910679573102740) (lf 69826572574827))) (node (node (node (lf 1679493) (lf 1153058409375531192) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 12080021509) (lf 31338833174565) (lf 31338833174565)) (lf 141300197728441) (lf 53332690001951)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 11274616849) (lf 12684992683) (lf 12684992683)) (lf 14027366537) (lf 59930162274341)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 123708011454617) (lf 3375457) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064504365) (lf 139653010145376) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962077846) (lf 140203907735783)))) (node (node (node (node (lf 548899) (lf 13577312605488510795824) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3457387) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472885) (lf 17047683198) (lf 139101174472885) (lf 139101174472885)) (lf 9150593986187843240088)) (node (node (lf 1433759) (lf 210015244501054) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 16107044869) (lf 101716705222793) (lf 101716705222793)) (lf 5570650179) (lf 9371954918371161194654)) (node (node (lf 118208171532435) (lf 3293455) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 15704342545) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 1612345298024710182)) (node (node (lf 12684861595) (lf 3178813) (lf 12684861595) (lf 12684861595)) (node (lf 1396149973103820822) (lf 14228652116) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 16174948557) (lf 68727060930605))) (node (node (node (lf 565253) (lf 141303419314385) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 3539315) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 68725718556749)) (node (node (lf 5570207763) (lf 141304358969537) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 12080701492) (lf 96218878664867) (lf 96218878664867)) (lf 125907840311491) (lf 141302345490649)) (node (node (lf 101715631349911) (lf 3195163) (lf 101715631349911) (lf 101715631349911)) (node (lf 11216124826914660876304) (lf 14630977560) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7315529805) (lf 132506789404841)) (node (node (lf 6375596059) (lf 3195211) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 128657088397396) (lf 106115288604825) (lf 106115288604825)) (lf 1531274456545771540) (lf 139104396091597))) (node (node (node (lf 9740061023700435124228) (lf 2089191) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6912598055) (lf 3473791) (lf 6912598055) (lf 6912598055)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 9482770506747171569856) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 15704342535) (lf 3288703019) (lf 3288703019)) (lf 15503843527) (lf 7181475939)) (node (node (lf 7969822190145161560200) (lf 3309863) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 434227) (lf 125355600674856) (lf 434227) (lf 434227)) (lf 5436465227) (lf 61030211084387)) (node (node (lf 53328528793625) (lf 3473749) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834533905444192282) (lf 15436824678) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 47834326425623) (lf 69826572574799))) (node (node (node (lf 918828892453732484) (lf 208915598770236) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 1572869) (lf 26940786647049) (lf 26940786647049)) (lf 106115288670369) (lf 69825364418591)) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 12482723857) (lf 15906250925) (lf 15906250925)) (lf 14564335753) (lf 13134568224772871192612)) (node (node (lf 120409073868947) (lf 3391797) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 131953475846196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 129758144315562)) (node (node (lf 8265006124671624741008) (lf 3514795) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860061) (lf 16644866148) (lf 68723570860061) (lf 68723570860061)) (lf 15101272279) (lf 140203907735727)))) (node (node (node (node (lf 1597573) (lf 141303419363565) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3285391) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 122610245001371)) (node (node (lf 139273) (lf 17249067231) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 16912449541) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 1843297)) (node (node (lf 963857191810515078) (lf 3490067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11745452199) (lf 2031633) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 15638257831)) (node (node (lf 14832378013) (lf 3350935) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 15302393956) (lf 1515577) (lf 1515577)) (lf 5839167571) (lf 132507057873125))) (node (node (node (lf 1613957) (lf 9445818464107210014896) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 123709890978005)) (node (node (lf 82814444134824463330082835) (lf 141304224751857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204227498147) (lf 14227767303) (lf 129204227498147) (lf 129204227498147)) (lf 15369674949) (lf 141302345490593)) (node (node (lf 88520954912905) (lf 3211553) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 128653061865496) (lf 106114751783081) (lf 106114751783081)) (lf 14027432139) (lf 136905372803301)) (node (node (lf 10805829787) (lf 3342667) (lf 10805829787) (lf 10805829787)) (node (lf 864792845361676440) (lf 139652204838996) (lf 864792845361676440) (lf 864792845361676440)) (lf 121510599237829) (lf 9298240007368016167116))) (node (node (node (lf 368657) (lf 17249018089) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 1089543) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 9298167940976811344076)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 2031623) (lf 3288703013) (lf 3288703013)) (lf 14027382981) (lf 6913024067)) (node (node (lf 32437673615379) (lf 3522857) (lf 32437673615379) (lf 32437673615379)) (node (lf 483379) (lf 16644374568) (lf 483379) (lf 483379)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 106113677910173) (lf 3408215) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911211163) (lf 16913219708) (lf 105015911211163) (lf 105015911211163)) (lf 1540278906820018198) (lf 69826438324271))) (node (node (node (lf 253959) (lf 141304224653533) (lf 253959) (lf 253959)) (node (lf 10920724719606218129416) (lf 14362001413) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602264933595545760) (lf 140202833862875)) (node (node (lf 1677910035) (lf 3211529) (lf 1677910035) (lf 1677910035)) (node (lf 8707709976289488486564) (lf 14227767313) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476048404616) (lf 128108474179749)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 12886425658) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 68727060930667)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (node (lf 11658900734477227884572) (lf 131956831289446) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14564384921) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3441009) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401632412) (lf 120960977551514)) (node (node (lf 1187977) (lf 17114718399) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 1585320401457348640)) (node (node (lf 10330320810210796666888) (lf 3277077) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040452263) (lf 17046683665) (lf 16040452263) (lf 16040452263)) (lf 1053962173263995074) (lf 15503777959)) (node (node (lf 8117414157133615939732) (lf 3227973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 2031808) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 139104127639781))) (node (node (node (lf 319495) (lf 9445818463007429755056) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 3441021) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117023) (lf 121510733455565)) (node (node (lf 84672462880915) (lf 141304224686273) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167055019) (lf 1785863) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 141302345375905)) (node (node (lf 119309428007061) (lf 3457315) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030833321) (lf 139648178307096) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3162451) (lf 10671579287) (lf 10671579287)) (node (lf 1116998273120665752) (lf 126458199326806) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 990910679573102740) (lf 9298226494919463764140))) (node (node (node (lf 9887797121271134814212) (lf 16711884985) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583082487942) (lf 10200743941) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744817) (lf 9298167940976408625308)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234853) (lf 17046683655) (lf 7315234853) (lf 7315234853)) (lf 15638077639) (lf 1876069)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 12886376500) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 123708011454623) (lf 3539287) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844155546) (lf 128657893703776) (lf 855787295844155546) (lf 855787295844155546)) (lf 14564384919) (lf 132507192090855))) (node (node (node (lf 647215) (lf 140754468831420) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 15033171973) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 123710025162911)) (node (node (lf 5838675991) (lf 3244301) (lf 5838675991) (lf 5838675991)) (node (lf 4228259887) (lf 1785873) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 127558718357668)) (node (node (lf 6241361947) (lf 3473719) (lf 6241361947) (lf 6241361947)) (node (lf 103366442524820) (lf 123157785346106) (lf 103366442524820) (lf 103366442524820)) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 3422904355) (lf 3408231) (lf 3422904355) (lf 3422904355)) (node (lf 139101174472891) (lf 131957099724906) (lf 139101174472891) (lf 139101174472891)) (lf 123709622493337) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 286727) (lf 62129856946257) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 3359083) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (lf 15101272217)) (node (node (lf 1302663) (lf 69826438225983) (lf 1302663) (lf 1302663)) (node (lf 97318121808009) (lf 15436128358) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 15302008932) (lf 4228243495) (lf 4228243495)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 6241624093) (lf 3391803) (lf 6241624093) (lf 6241624093)) (node (lf 4228325399) (lf 16644522042) (lf 4228325399) (lf 4228325399)) (lf 16174948559) (lf 62129722662989))) (node (node (node (lf 73733) (lf 141303419347153) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 4228341791) (lf 53332555767837)) (node (node (lf 1543675923) (lf 141304359002353) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 11274616839) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295802051) (lf 123710025212113)) (node (node (lf 88520954929301) (lf 3424537) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 12886147096) (lf 62125695672361) (lf 62125695672361)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3227975) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 46734814781461) (lf 139104396091621))) (node (node (node (lf 1630343) (lf 2089209) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 3383707) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689374) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 141303419248833) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944578930204834) (lf 15301927012) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430036163) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3162407) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 117659019165736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906611405) (lf 16712016041)) (node (node (lf 14966841503) (lf 3375445) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051482) (lf 139652339056726) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 69826572574823))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 31339370061863) (lf 12080685108) (lf 31339370061863) (lf 31339370061863)) (lf 106115557105825) (lf 69825498701903)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 11275477032) (lf 15906218155) (lf 15906218155)) (lf 15638143173) (lf 1603340847750594628)) (node (node (lf 102815008776339) (lf 3244337) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (lf 16040730831) (lf 130857723322570)) (node (node (lf 7084274890716363292816) (lf 3408225) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504349) (lf 126459138850916) (lf 33539064504349) (lf 33539064504349)) (lf 14564384981) (lf 132507192058063)))) (node (node (node (node (lf 9518817198302440767492) (lf 1657386792661942320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3539307) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472877) (lf 139654889193596) (lf 139101174472877) (lf 139101174472877)) (lf 122610379350219)) (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 16107217008) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 9371954918371161129118)) (node (node (lf 711652314142883974) (lf 3326223) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702695) (lf 15704662122) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 1612349146650951718)) (node (node (lf 14832345243) (lf 3277117) (lf 14832345243) (lf 14832345243)) (node (lf 1396146674166186006) (lf 14362869846) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 132506252353741) (lf 68726792429645))) (node (node (node (lf 1122437) (lf 141303419314353) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 3252619) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 68725718556701)) (node (node (lf 1812127763) (lf 141304358904033) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 12482723847) (lf 102816082665643) (lf 102816082665643)) (lf 125908377182403) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3244315) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 123155503644696) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 16712016103)) (node (node (lf 4228112407) (lf 3244363) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 131955623329876) (lf 136902151184553) (lf 136902151184553)) (lf 1531270608053633044) (lf 139104396091565))) (node (node (node (lf 11342651529) (lf 2089175) (lf 11342651529) (lf 11342651529)) (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 9482770506746634698944) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 15704580202) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 1269787) (lf 3408169) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 126455112319016) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 53328528777241) (lf 3490133) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559979) (lf 15705260138) (lf 105016045559979) (lf 105016045559979)) (lf 52232641372183) (lf 69826572574767))) (node (node (node (lf 253969) (lf 208915598639164) (lf 253969) (lf 253969)) (node (lf 10920724719606218145828) (lf 1572997) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197630113) (lf 12913153249393488019486)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 12483436602) (lf 12684992677) (lf 12684992677)) (lf 15638143113) (lf 1603340847750348836)) (node (node (lf 837756402579759250) (lf 3424565) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 16644472884) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 130857655943338)) (node (node (lf 8265006124671490523280) (lf 3375461) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (lf 136904298930391) (lf 131407411994831)))) (node (node (node (node (lf 1204359) (lf 132507192107217) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3309935) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 122060556427466)) (node (node (lf 270353) (lf 17249067199) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 16912523388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 53332690051153)) (node (node (lf 1253401) (lf 3522835) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 2031761) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 16040911047)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 3825639465) (lf 15436611686) (lf 3825639465) (lf 3825639465)) (lf 5704933443) (lf 139104396091627))) (node (node (node (lf 1105927) (lf 8892402629997261095088) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 123709890977997)) (node (node (lf 10134659219) (lf 141304224751841) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 14228185172) (lf 129205167038635) (lf 129205167038635)) (lf 125908377247941) (lf 141302345474265)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 16175145189)) (node (node (lf 10805829783) (lf 3178833) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120764072) (lf 14631485526) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 121510599237781) (lf 9298240007368016167084))) (node (node (node (lf 630801) (lf 17249018073) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 1187845) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389089) (lf 8265136760400524181660)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 2031751) (lf 4094042157) (lf 4094042157)) (lf 14564253893) (lf 6913024035)) (node (node (lf 1270031589472165906) (lf 3162411) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 417827) (lf 138549740404776) (lf 417827) (lf 417827)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 123705863954589) (lf 3424599) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844155546) (lf 17047437438) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755446259734) (lf 69826438291535))) (node (node (node (lf 647175) (lf 141304224522429) (lf 647175) (lf 647175)) (node (lf 97318121824421) (lf 14362386518) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 3227913) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 14228267092) (lf 1433647) (lf 1433647)) (lf 1044953874094915720) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 116560715481146) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 62129722712141)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187765) (lf 16644882534) (lf 106115557187765) (lf 106115557187765)) (lf 136903762043033) (lf 140203773452463)))) (node (node (node (node (lf 1597587) (lf 141303419363537) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 3457393) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298010295745849426076) (lf 122060489179290)) (node (node (lf 1319057) (lf 17114587327) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 1105937) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 10330428900450345598996) (lf 3211543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 17046839422) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3293509) (lf 1302559) (lf 1302559)) (node (lf 1405154423310975000) (lf 16913006716) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 12470386349580669698066) (lf 130307900350669))) (node (node (node (lf 581639) (lf 811091) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 139103053766869)) (node (node (lf 1220629) (lf 141304224555201) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 1785991) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 9445746397716005191888)) (node (node (lf 101715631349897) (lf 3178789) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607917) (lf 98967321215016) (lf 132504104607917) (lf 132504104607917)) (lf 14832771277) (lf 15638241449)) (node (node (lf 12819095707) (lf 3195219) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 128657222615126) (lf 1531963) (lf 1531963)) (lf 120960776315028) (lf 9298240007367613317292))) (node (node (node (lf 1286289) (lf 141303956185305) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 10201636888) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744801) (lf 1826911)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315365933) (lf 17046757502) (lf 7315365933) (lf 7315365933)) (lf 15638143175) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 106113677893785) (lf 3277149) (lf 106113677893785) (lf 106113677893785)) (node (lf 103366643761306) (lf 131956428636256) (lf 103366643761306) (lf 103366643761306)) (lf 122609976533143) (lf 140203907735787))) (node (node (node (lf 9961593105864873607174) (lf 140754468700348) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 15033475168) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 1786001) (lf 7449485359) (lf 7449485359)) (lf 58829174300739) (lf 129757741613220)) (node (node (lf 2214830101) (lf 3506487) (lf 2214830101) (lf 2214830101)) (node (lf 101167217803412) (lf 125356808634426) (lf 101167217803412) (lf 101167217803412)) (lf 12396716465226540220432) (lf 59930565189677)) (node (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665325) (lf 16644915306) (lf 103916399665325) (lf 103916399665325)) (lf 16711885013) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 548871) (lf 1657386792662171728) (lf 548871) (lf 548871)) (node (lf 93469629776035) (lf 3391851) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557138605) (lf 139654083887216) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930329)) (node (node (lf 1433735) (lf 210015244632158) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 15704342533) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 9371954918371161194702)) (node (node (lf 118207768879251) (lf 3244303) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 15435874321) (lf 7449468967) (lf 7449468967)) (lf 120410282221763) (lf 1612349146651181126)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (node (lf 4228276263) (lf 138550948364346) (lf 4228276263) (lf 4228276263)) (lf 132506252353743) (lf 62129722662957))) (node (node (node (lf 172037) (lf 141303419347121) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (lf 8523341883) (lf 68725987057741)) (node (node (lf 1812111379) (lf 141304359002337) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 11275395112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369543875) (lf 141302345490653)) (node (node (lf 84122774184073) (lf 3490073) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215841098488869093392) (lf 116558433779736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 2080595991) (lf 3342663) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 125358553464916) (lf 136901614280873) (lf 136901614280873)) (lf 51132995510293) (lf 132507057823949))) (node (node (node (lf 1122313) (lf 2040039) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 3408255) (lf 6912548903) (lf 6912548903)) (lf 1144019871287591070) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 9482770506747171700960) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 15435874311) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503777987) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3211559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 14631108648) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8707854109071898132676) (lf 9150666052579048063144)) (node (node (lf 8191210140627843104918) (lf 3391829) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 15034171488) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52232641470535) (lf 62129856897103))) (node (node (node (lf 1679517) (lf 68726792364093) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 12482723845) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 12080021521) (lf 11879686309) (lf 11879686309)) (lf 15637979273) (lf 1603340847750594596)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286613) (lf 126455917625396) (lf 33538930286613) (lf 33538930286613)) (lf 13893198023) (lf 130857723322538)) (node (node (lf 8264866511433774596240) (lf 3440993) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860085) (lf 128658162139236) (lf 68723570860085) (lf 68723570860085)) (lf 136903762043093) (lf 132507192058031)))) (node (node (node (node (lf 1204357) (lf 1657386792527724592) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3309933) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 122610379350171)) (node (node (lf 1695919) (lf 1720444884026638398) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 2031621) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 9371954918370892693662)) (node (node (lf 963853893275631750) (lf 3358995) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819243183) (lf 16107044881) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 10805813397) (lf 3309885) (lf 10805813397) (lf 10805813397)) (node (lf 1396149973103722518) (lf 1786048) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16175079633) (lf 68726792429613))) (node (node (node (lf 1220741) (lf 141303419117745) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 3449251) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 12839366271999003951132)) (node (node (lf 3422740499) (lf 141304358904001) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 1572871) (lf 129204361732267) (lf 129204361732267)) (lf 14295867589) (lf 141302345490641)) (node (node (lf 101715094462601) (lf 3277083) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 125354526933016) (lf 106114751783085) (lf 106114751783085)) (lf 7315497029) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3260747) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184537) (lf 16644735060) (lf 136902151184537) (lf 136902151184537)) (lf 12544200348022960848916) (lf 139104127590605))) (node (node (node (lf 6198790635083801870468) (lf 1892567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 3539327) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 9482770504547611443392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009387) (lf 16107044871) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 32437673631771) (lf 3424553) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187619) (lf 128654135607336) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 59930565173291)) (node (node (lf 10625473221738958618640) (lf 3539285) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105016045559963) (lf 16107913328) (lf 105016045559963) (lf 105016045559963)) (lf 1540282755446358086) (lf 69826438324327))) (node (node (node (lf 385041) (lf 1711436585126035516) (lf 385041) (lf 385041)) (node (lf 10920688686960707141640) (lf 14227767301) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7121298999747529801888) (lf 123710025195735)) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218149) (lf 1572881) (lf 15906218149) (lf 15906218149)) (lf 1044953874766020804) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3473717) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 138550545711156) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 1941613)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 139653278580836) (lf 68723570810909) (lf 68723570810909)) (lf 123709622509721) (lf 131407411994799)))) (node (node (node (node (lf 1335431) (lf 132507192107185) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3375473) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 122060556427418)) (node (node (lf 401425) (lf 141304358756543) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 17046683653) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 1585320401457348688)) (node (node (lf 18143619768341) (lf 3178773) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 16912449553) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 16040911015)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (node (lf 3825639449) (lf 15705047146) (lf 3825639449) (lf 3825639449)) (lf 5704933395) (lf 132507057873101))) (node (node (node (lf 73735) (lf 9445818464107209818288) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 3391869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 139103322218715)) (node (node (lf 10403094675) (lf 141304224751809) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 14362001415) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 141302345474257)) (node (node (lf 119307817394325) (lf 3326241) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607919) (lf 16644243480) (lf 132504104607919) (lf 132504104607919)) (lf 14832738507) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3211601) (lf 12819112095) (lf 12819112095)) (node (lf 1116998273120764056) (lf 123159664394326) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 121510330671253) (lf 8855504637150434525356))) (node (node (node (lf 368669) (lf 17249018041) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 1089553) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744825) (lf 9298167940976811344028)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 16912449543) (lf 7315267629) (lf 7315267629)) (lf 15637995717) (lf 7181459523)) (node (node (lf 1270046982769180699) (lf 3195179) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 417811) (lf 139649252048936) (lf 417811) (lf 417811)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 106113677910169) (lf 3473751) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466222637226) (lf 125359358771296) (lf 104466222637226) (lf 104466222637226)) (lf 12617996332616565440534) (lf 69826438291503))) (node (node (node (lf 385055) (lf 139104127525053) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 1785861) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 2080579607) (lf 3178765) (lf 2080579607) (lf 2080579607)) (node (lf 3288719403) (lf 14362001425) (lf 3288719403) (lf 3288719403)) (lf 1044953874766020744) (lf 129757943210180)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 117660227125306) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 138553901154406) (lf 106115557187757) (lf 106115557187757)) (lf 15101272277) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597603) (lf 132507191877809) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3482023) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 1810525)) (node (node (lf 1450129) (lf 140203773386943) (lf 1450129) (lf 1450129)) (node (lf 58827026554915) (lf 1187975) (lf 58827026554915) (lf 58827026554915)) (lf 11953868503918561476612) (lf 1585320401457250336)) (node (node (lf 10330428896601853558792) (lf 3227927) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 92369177608216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3342661) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703145) (lf 17047224446) (lf 106115288703145) (lf 106115288703145)) (lf 1744981) (lf 130307900350637))) (node (node (node (lf 1122439) (lf 811059) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 3506557) (lf 2751782947) (lf 2751782947)) (lf 140200551866527) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 141303956250849) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 15033171975) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027664488512300269574) (lf 8302034753247350751392)) (node (node (lf 119309428072601) (lf 3195173) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607913) (lf 102265856147496) (lf 132504104607913) (lf 132504104607913)) (lf 15906513101) (lf 16712081641)) (node (node (lf 14966579355) (lf 3227987) (lf 14966579355) (lf 14966579355)) (node (lf 33539064487979) (lf 131955757547606) (lf 33539064487979) (lf 33539064487979)) (lf 118761551593620) (lf 1957999))) (node (node (node (lf 1417361) (lf 141303956185273) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 106115557171377) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3293443) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 10200743953) (lf 11879686315) (lf 11879686315)) (lf 14564335813) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3326251) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 117659824472116) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 123705863938201) (lf 3277151) (lf 123705863938201) (lf 123705863938201)) (node (lf 104466155389082) (lf 16644833376) (lf 104466155389082) (lf 104466155389082)) (lf 14967038103) (lf 132507192090831))) (node (node (node (lf 1302673) (lf 139104060407996) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 15301640197) (lf 101716168335497) (lf 101716168335497)) (lf 5033730115) (lf 140202699612375)) (node (node (lf 5838659603) (lf 3293453) (lf 5838659603) (lf 5838659603)) (node (lf 3154468903) (lf 15033171985) (lf 3154468903) (lf 3154468903)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 4093911069) (lf 3522871) (lf 4093911069) (lf 4093911069)) (node (lf 103366241058964) (lf 126456320278586) (lf 103366241058964) (lf 103366241058964)) (lf 14027448525) (lf 68726792478797)) (node (node (lf 87650737709102135901454371) (lf 3457383) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665309) (lf 138554169589866) (lf 103916399665309) (lf 103916399665309)) (lf 14564368537) (lf 9372026984762097385646))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec3288d209b2721b46c8ca3511de290c60f4d238b1a348a65fc40f197d363e29f853b0ded36266c48d8d8c961ebc43c4d8999be36226c5c1e10c9a1b026c4c87910f6193465f4d8798da14526c2c54500d619343dd4d838be2180c5db4d818a8212da6becd790f5e1ec46be4d7f9af21eb43d58d7d988e01ac6bdc40f10f935e643c887b081a311a6bbc1b5038211d2623c643188d35d62b5855f107135ce3f48585107135c61d581e3029135be30286c49adb102c1bd4d6b896630462ff8c109a0b064c2a28d049ad30cfc2384d6790760c444184d65849e0a526b0c76f0ded34e625985c299b7109c6884c8785da01aa4f9c4b30b7d271e47589f492d721f443d837b032e309a474ca8f12d6336c1c98d3911d2298c1ca874514bd23a64248a731a7e296c304802b004e321c53785930b5a272c47489f3138d35764f687c51aa323bc521888e9a730e4c69f8d5914b5336e4b58393151e34fc52d80f114a200a40138cdb1092211c422885310aa29cc54b834b070a0e5452f8a6b118622dc53d8a931a22290c477896906e20f841f38a67009a052422e846d07ae0a6414b82030626097269ac8691a2b32b451a4cdb951e34fc52d8a631092211442a8a73152e29ac46188c114f62a2c3308d50938f1ce43968d3892d72a3c66d89c714c634fc52d8029004e21245398d61108e2a0c1a5836f12d625bc4b888e511d223ac4a689f3139a34544318d2714fe1cec6ae8a5e9a2b180468a4cdb951e34d46b289c714c629ac45588c1152e2a2c3308029004e211c541834b0f8a336a69acd35151d359653d88c314d5358e52289ec9ac30ebc5354d5d805200946ae4d5f9936173a6adca2f13a9354e1178294938f34d469f8a5b075200a40128d531ab2356c4238c87150629bc67789c713962394474894d13e6349c53f873b14be357612382709ab734fc3048a5a9ab318244314d5798a2173a6aaca4513a1354e5358d351a7e296c46188ab118229ec54b8a8b0cc218246a8c3a9108e321c5418a6f0f8a33bc6248886990f295401180e3190e0dec6a7c2ed06f9353664489ec9323242450989909a9718f443f4d498f261be22a8c54f0aa1351e2db837e9a7f34fc5474d45873e33d2664c39f19913376015802719b9350e1fa83789a830e7c19f846e921b01f4471890c91bb242446e89df0cd934fe07d8d349a7b0f9c1e24d3b9a56221a69cca831a4e29fa69bc9c71472279269ac84914e534ce200887e9a6305ac1ef4d2f8f4e01aa4a9c40b10f923b647689529a5b1f54443494f945e253a695ccad13d934a668f886c9a4f00ac0148caa9a4b12cc37b4d238f4e20ea690c7ab1a09347e473896c9a3b239c4e44d1b8f8a346636487069a2f1b243854d1599de29ba689c6c90f8a1c22688c6611115343e4438d0d995a278a685c319012131266248a429a1312e438345518aa2221a4c5c98b07e5341e51c896a93df28e44f74d058f5a01aa493c9eb124d326664c88889a071f3c3874d01895e16e2494ca31125133fe445855d111124ae519892a99fb1e0c6414cfb8b9e156c4434cf98f96221a67bc8ef1486222a67ac33f08ed33ce20083d899e30ddc37e4cef8056009c6734ced845e33ae39e86f899d312d40354ce78b2616b24a8c8e912a133964218969148a2882671c67d0a221872670c4a90b71337e3d8806a99bb188c2d84cdb86de25a44778a43110d24764958a331239336632e888699af193c43c4cd5947228da669ccad12d1334632e888a999f30ac4b44ccd886e3082665c8e513f5332619f8478998f144c30e4cc58c66185a4b9c8ed12e5330e1d6833f052d33064778a43111132fe206806a997b23ac4e64cbb8b5a32e64f98a1f139532de1b78cb5939a32ce4f58970996328e44e34caf98b225ba656ca45148532ae36486e8929328b44a44ca98786260e4778982994f22a443c4ca58052009c1b74ca3896613e246bc07d11ae2412650c79b10f5327e25e85cf0aba1c1a46bc8d71256055264ec88f1937275464cca2f1491269651689a4992f102c23c4c959152324e205887a92b7284c4ad4c91869a0f9c1b54c8f8da616644214c8d86960e54123836f0e16322e4b48c89948a27e2643c5bd0b7e0dec0cc8c858a8201aa641c6c90dcd31b629b8c6c85ef0bdc1524c8188fe148427f84a118ff26a4518899698fb1bec37c85430f5201aa63dc2bd0ed931e636587710ea931de36587790ea531d651a8a05948a2812639c53905ca01aa638c7c117b131be29c861a98db14e443c4c6b855a0f6a634c10101fe3192633c3890e1225ec4ffca1f13fd3196124824b183330640064c63817a16aa630c3d918bf071430b4c5d82d6185a62dc43507b1316647489f298af03ec1c54c55848e0e22629c5d10b56314662489d0989f15143b24c4d912221ea625c8e512d60db2624c8ef138930b600682171859311e320806a988b10146134c438ece1db4178853900d5310618c8206987f241461ec05b1877235c47c4c398f821c2261bc8d3018a30d6468800c9867144c3b54c31819a30be0068c2d80b6234451888f6985729144ba4c29935228c44da4c278f461e840354c258a22308e341861498430fd41ec4c1f884e222260ec4c3183714342494c1980fa23545198904982f241403e4c1590d2239e4738a3a9827123c3b24c1181c616fa607c22f0df5) (ReplayFast.packedGroup 6 0x36ce36486cb17e1314e6d98c531be5240e51889029c2332bc1b54e07891e145a700c5fd17a135363838d4d0dc937fe01781951a41290e4218c530b9d273601780330b8127261a6836a938f16a465c86e880c338445888847161237fc58286c913923a4c57e80610c7a2bd42c9863716020204041861f138e2ba44228b1d0ffe19843e28e7b148612e46fb8e271619271e5828af51d461b242c980a1013619843e28e7b0972380427b84950e8a16a457289cd138e381a750ce790b9d37fe4e48e93108e1714050809b153e020c7504deb8292052c05a8112939321144e44db18c1237fa6cfc209190527260308deb108e2c247088b11163a1f1457e80610c6e2c0474986610c3e18f457a8af1192e221c5748a49145e27246cf4a438b26027404d8a49148628bc52289c913aa278c2d585d10d3636c405e811701e205045704e91822e37c2708c84500c222cc423873f1c21018603085fd1d222c44749884700c21714754c73f1c553a963bc88689d23211c5848ea51d26211c5848b1900c23a442e28ca31c562c1436487831d52380424a86e513da29144fc8e1c9d532c643c1884716121b2430f8ea791de1c1a700c0a101363802748c5fd00c31a8c050809d00ba0184748865a91d7032c4758a3e9d4b1f14751c84516393a8639c84f909ee129c26849d1948a27442e94ca38bfa328a748c6031d213a7e68e85a89d3b28bc4e44e9b982a16a274cca3b10d1239640388e514313a5e65c86e49d2b28bc4f84925945e2492743ce8714953a4e7118af89d231b14747c8c315e13a363c188ef1a3505fe0bf869a9d171b443e78dd09d13385c1c5497f932a25fa743c9ff0e0d3a16117828e9d071efc3b34e81875611ba73fc0b907b139f610a836e9cf7173c3838e7993fe275a715c0a101362a7c04184f709f212942684e118142027c04080831c56384441d4e298142027c3df88371c521e5458487cf1619373604f809d1b9939de68d8e15111539d670a888699471ce4050809b194539ce50f8a1c9ce314543b54e6f845e1c9437d4cb3939a32cc1b64e6d8ee237a2735ce0d0715325e04f809d0746325a734cc2b1389399e39a883a9ccb0e2c6348388920f241c03e4e638e3e1bda730cd0d0d3527a64f589e89cbf1dcc4344e5d803a05ac6f34e5b8b7e396624a86e49caf31d43aa4e5584121b9a694cd2906d51a8e70786a29ca71dbc37c4e518c3e21b2727c3e710d9393644c876491cb239451b88689c9735544f148ef93f223bc51a88688d47388c351808300fe1a3c31986909c931f144434dbf8d9236fa723c83f0e1139164038e43948639065228a169c7f1ffc3b24e3d9a2a21b271dc8691c7334544434e378d3621b471accd513c938ce3e086d10e0d38b605e8e2c9c6303741bf4e2f876a038c1dd4e2d892a16fa6b1c215190525d66b189749c57028404f883910e620d2714c0a1013e22cc39388388d47388c3514e278142026c0308a5909e213dc24a8e1d0e7227e458284b711de304c4f68e258ede1b92711c849162938861048e1f81960dba70ec7390e8a2c1457286c91ba1332e12388430e12332c5114e1b871238665248e17945e25e270aca491c2728bc4fe4e118f2a2002351c08300fe383c351868e9c1f211458a4e0d93b227ac4be4e039b660e245118a3912ed28864778a211085314e4e98a3914451a8e3518c529bff37cc5704c53962a2bd404d8c53013a380c0a48ae115f2164c32e861f010601fc422868f0d2237cc31b89d1163223bc4e28a351be237fc705c3e110d938261fa84489c072be457a865d0c3e38247018ae091d723ac4e68df09aaf355c6f84e099b6237d45744e078972028404d873909e22c1424a8e05842a32aa700c4b909e137d62c980cb1bea37c2629cb1515ea187c32e8e0115d203c457c85931c0a2b840658c529c0b027404d807f153e044c05a814b1c070ebc5784e01813a026c03f8a9f1c022c5408883a9029538060788af9017a164c6294dff817a032c1bd8ae89beb37d44e24df99bf20db26fec7bf1bb137ee2c985a8999f333c1c54df99aaa25a26fbc7c3110d34ee36587710f8634ec3734df591de27446f9c0fb0ba137c62c985aa9bdf072c34f4ded8c6e21f26f5c8b715e137a636586e69bcf145c30e4de5914a21ea6f1c8a510f1378652188ef1bbf27b43734ddd8f9e1c1a6edc7c31bb319844434dd791de28846d94dd591ce36d26e9c09f013a020403f8477108a1122134c2691011374612387089b9f098440448e791ce27c26e6c421084e11d41fd8aec9b971f3c3844dc98b32234a6e3c65d0c29371645c88789b87188c4344dc18ede21fa6dfc2470e1536f6079811e9b7716542cb8c2e8ef71b2c3bd849d0dc936e60908db792ea29144904db58ef221aa6d9c353108536c61d18af09b5f0e246d6cc9912f136ae3658c3f8ee21b9246aca3311a9257e61f807c91c7257c27f88e3136536a607d838c8a4b1d6c3aa852509fd369e3a1883a9b4b031c1b64ce78196339a6d1c5b506fd23de47b805a9b4319743614d9f8be2182457c8ae11b3b164c65dc0cb0b5530d665d86e491a7234c61a4d9b87c211d260acc1513913666065836c9b2f1b9450acc1513e11f6603e87d91216278450a4c29985213fa4d4ca31135110662478535096d105e20c8065082d335e45d8d95197e1eac66b4d9590fa)) (q (ReplayFast.packedGroup 6 0x25ac5d288c3108e2ea40da843717662eb43e2884917420eb455a8af5086610d4048854908422bcc5378ab31112292451789f112f228944ce8b5d0696323c73283971e022c9a4cec84717520eb47778d43174e08243648f170dcd25ae5d6896b133a2ec24b5cbad1bd606d421b8bb30842211c5d487c510922e84330888d149228bc4bc83ad15ea29c44b58b5d06963c047a7499d9bd606d421b8bb30842211c5d487c510922e84330888d1496287c50e8a47147228dc5248a2f13fa25e44f883ad04be2bcc537899d174e1cec7778f5110c537ae0da8437176610844238ba90f8a21245d08661111a292c50f8a1d148e28e451b8a49145e28944fe897913e20eb455a8af5086610d4048854904be2bcc5378ab310aa117445b8bb1133a2e9c7778b5d0696323c7328397164e01346f5496b87f63bbc4b5887b10fa350c7678545045601aa721ce43111134161fd8d0508f13d7e28887649ebb15c42b188389eb720cc2b2883a9eb3144430a4f578a221fb43b24f559be62c9a794c61f1e513d4e28885729ea32d741a588490c122e847a7cb271e9b0e5c62b499d8f8a344c36487831906346c12586e510d60b644ce4a0b943e282a7a5c42d11113d26026814a9e8f1d8430d496d945e25b279ac22d0df1281e51c8a06920b061c23948f99e6e1f4403e8905146623e479a87810efe016a7a2c4b10dfd3d0e3ce87650a6a1bda7a0c1bf07b1341643d8d0510f93cfe3cb879900d53cf6613887a9e770ad41eb4903920601f279cc2e505813cde31483ef10d93cd6435886907de0fb4313805a9e670c2418383889e6310bc797c66711153cb606383ef06d93cae0c1836c91bb237403e4f298c2a2e8a793c56f0ace1d9247fc05b13c223fa792c83d0dc93c8e3b9886a9e43185429c883a9e3f20cc29f88389e3b06e423b4f1b869603ec1cb838d1c1a175278cccd513a53b5e76b88069e2337dc77fcd151cbd06d60da83ad175d3bee3648ba6933b11f44ce48d591aa00324cec809100e0c9c2938967093e27844ce4eed8dee12c432d4c3b864e016c61d8962933728b44cd4ee985f60be41c441b59dda06d4774873d1dde2d7478c8f1b06420cfc19c8bad175e2c9c5798a6f15662bd45388863108e21143018ba917662e943e28efb07f201ac7888f0f0962082477f4f1b9dd23c6439e81b515ea29c4238847707f20fdc03584b1175e218c30186f70df63b8c0f3879d04460f7c04582c09dd33ba45d7499994662662774cf19174e06d47768ab515ea29c442388450e8a218c5d48bb30c062e947748321067e2eb478b87c51e1d3bee77d84729dd311c423b83f507f20fdc77181e707be022c7798ee905213c660da8f01175d3c5e3b7878317623c561fd887a9e031d146ac49d5945e27542e841b5836a2eba77ac0b7031203b2779c20304713b960268140836b06d4776825f15e629bc5598847108a214c46088c310aa2ea45d98bad174a1f146ec8a49148e28bc51c896d146e3b945d38eef16ba3bcc190846d1e1e3c2c3b78b270df208247884ef39dde2d741a588c315ea3bcc5938ef5072e3c02779ceef156a29c402681471e160a640c78469044603b400e8ef29dcb23047728bac9e2708141eb4f11872e03ec330834b0f8a37645248a2f12da25e44ea8a2506de0e341c585d5191e02fc21784bd18c93bce77980209e1f3764786ce4310113c2e026860902913c1e1c682091de308f41484e7f993637ca0daceed0b8a2ad47788e7f1dde2d741a5873d156a2bd45388f0b176206d41f083f907ee01ac2588d8f0dee1bec3b7820910d628ec517896d06d60e5c5d78b2710aa013427c4f059a2a21aa73fc4671cfe3c12778cef117663c1c5d48847175d3c2e1fd81b588de39fc0da81129e130b841eb4f079e0e2eb44608bae9e0f2e9c776825f175e3b963e28af314de22dc4618bb1174a1e0c6ec8a49148e292c7728a2f1472287c4cd89f113fa28dc50e8a2d1906344c435880912ca092c16c83269e0b044c0dd83d89e07092436a87089e032bd453883e107f60fe41fb836b176201ac10484b110d63bfe3b786fe9323162435f44318f8e1f2403e899108613bf610482989df73b8c1ec4ef98f9e221a77bc2bd07ad3bd61ec8ee308dd3bce05b83d89de322ac5d74eef845e350a776cee7175d3bae1f084709dd3081412e4ee790922e82720c4b91c813b963e286c91492292c5178a1f13e227f450e86e51a36201c293847d093d3b8e0d9818703cd3b7e76f87069c8315d427849f99c8227e2770c50f09253b7e41e85d29dbb23142c788389db729244434ed990123b5e4358cd514313b5625886f69a5f0f7c1eb818b18851ed63d48d2e8f671ecc03487b4934328c44d04ed38dce1bb4366849e9da30d4c21383c49d9f019c03287b69d9b18f443e84458c2e1854178818b18da01aa221c4450116110a0bfca3b13ce18a40bf886c9d9710bc335888a9d93391460f4e87907e3a1c4444c99993227f2763c31705813b16328864f00d53b0e325864d00d53b0632f869f0a9a173a75fc06700d2105275ec37d06f206540744ebb80661bea511ca2310853ae61238c678da2319a75bc2230df13ad61238c669a17010c6854eb3866a1fac41c4eb1805e00cc2df4eaf957a0242756c7330dfd179e2f385bc9d570e54708c2151c22358a749cad50121389e422884d1781) (ReplayFast.packedGroup 6 0x173c7e186969f9712847e4c00d133d3f0e244854d0b5616a406285271f853f1e1a689949f632f444228b7916c23ec45d14fc590f221f42078c269f633ec45e44fc38942265c4d088d30daa13027e0c91f120d3efe4ca8a469f7b31b424985430a8221e27dac6cf0d9a1b2401e8df1018a3ed27ddc1cf1f73238449a4fb7807a154c7dac4c11f6700344d34fb19f4a2f545e38b47176a0e542c9821515f62aec53b8fad1f5f291c7a84fad869a32c4683899506de272436686cf019a03141f188d311ee3eae3108fa9893a16a27d3c8d913593e965ea8bc71f4719845da4fa186a60e227cfc2af0ed13e762b1856d09ed3e6e15e8d2e9f3315e42bb895e9f2f174407d8b329f2b2ef45df8bbb0f821d527c9c4df09ca20d27c8c0e508120dea7c7c0fb0ba93e362db848f0c353e2e0dc81e69f131ed403584b50df93e1e18b831b040d3e165c28f5118153e0e15e8f3f0ecd3e0679f87649eff023c2b4876d152a0afa7bec56d0ad2124a7bdc1c302213de67a88b229eef15b42684dcb8da2372a7bacf5116e53dae7b58f7398021de45f74f719802301c5fc8f6f8f821d4a7b6c1bf02d93dae6008f6117dd3da6041807f0d1d3d9e6d98f658ef21b927b1ca2513d63d8636586e49de73bcc5fd877917d13aee0188eba9ea3109c4454dbf97de2d5c6df8bf89e9f15c43ff868b81161a3a343c68b011a1a1a794c089010a1a3a78bc81910421d92706ce0d071931c66388bda9e170d4c365823f041a0a8c1c681ff12f53bce3b9878317cd36260b6861a95bb03ec5954ad595aa2de256cc5bf032e16e2555c6a30c762aaa56ac86b07ce2d82568c34305d62b3616f8766954f006c5534ac99c9e21a43c18b64958b0f9c3c18ab11583347c4354abd80ce05b255cc5cb07192ad63b28a950f7929461018a50956308546484aab8c1a18fc54a806a954f0374551c37d06f60bb411a4a9f895a2a762898492952b1d94172876c94a30b841194a458426320a51cc8bd1b1100865468020946729d45194a3194e228c2517ca6d145d28b654a8a2c945729f45154a29952228a2513ca99144d28965448a24944729945114a1f94ba287a509ca85142527ae54089ea93c329844f049d994f227624e1ca591385270652b89c0807f00b401f403594a600d24c9c023132528760188ef281230c2c50e404f805a013a024c0930091012e049804a809300dc024404b806e012a00cc0190121005e00b8090802b0054048402195a20082519cab9004128c655a8020945f2ac40104a2d95b20082515cac1004128a656a8020944f2b740104a25959a0082511caab0041287e551802094272b2401049eb958a00824f0caa70041276655e802093872a7c01049c1953a0082043c087004102160428020808b011401040438086008201fc03f004100d601a802093272944010408981120082020c0410041016e4c9805a801b264c0064937932624da03ec9e100f9237e4f088de936327844d848fd942623f2470ca1311c1236e50988da935f284c4d74911945a244246cca2d11b125065168940923f28b448f4919945a246247aca2d11e924e65198938935728cc4d549579466255a49fca33127d2456518891492ab28c44aa4945946225124ddca2f1375265651c8a22921f28e448740b3947202ca4c2ca39130924065228900921726544854989932a2622484c9eb121126fe4f589d883ff287c0ff48439456210a4deca29108526ee51288429277289c421459d9382167249cc9bd0b3924564dd859c9227270c2ce4911937e16720ffc93b03fd243e49c81fe81672444059490b922a02ca484c9130165240648780b280fb242c03e48fd921201f202dc90100b523ee47d805a91c323f402d400d91c2003246fc8df0019236e46d800c91b3236400644318f8a10c26a6c6c91a9931a601c8c6898cb00ec6324d7f917635fa468c02911a13aa62fe8ea89a071b446814f0187623c0277ac3b11e15362e45e8d8a820700e40814329812e0ca2195c0970655073e04a81ce83a302540e840d1804e0342193c097064d0876014821c843300a410c421b8052086a126c03b049912fe01e84be898300f426044a180561282640c02b1901127e015849e8af702642bd4049804a01222bec0990af9012e012804a819f009c0674ef385c23bca777c8b71e293b8e1d18d42943b027c50e4e07873e3bba64bc8b7192d36060198d8089a30114268459181421642073c02f01cd03ae01780ea81d300bc07440ed805e03b21a1c09f06850d0604f8340868f027c1a34349813e0d220f2c09d03c907ae04e81ea809f00fc02741ed813a07b217bc2cb05ed079e04e81e6821b0104086411180820442087c041021d096e021825a84af010c12b41138082044a077c02f01dd0d1604f8344847700c411d41e9813a07a212cc04304b10976021825c896f00cc25b4239806208e211ac031046908de0188236846700c41194deb813a3b8a682c02f1de9323e29a8e06883300cc20c4a37844208ac16048d18d921b4c36a800d04362344518893c943b0b7c1a249fd8f3a1be24f8c069083d26760268148836b06d45d7496b8a221daa0dac1b5086e2ecc55a8af5086610d4048842114e20eb44248ba112d60cfc46087411aea3d6c431876f1eba34145d8899d0c062e924cecd11148e28e451b8f2910d125e61fd8dec92d7))) (q (q (ReplayFast.packedGroup 6 0x3a544b68e73194a3da47ff89c907c221f443d80610c86416482f906120b9417e524896d13920f8443d876f10fa018474a90590c860d347ff8f69194a292c7398a470dce1b2c8358a5314ae417a835c76f1afe309c5fd8acb1616416a834cc1f2096084410a802900e6198433286670cba0d345248a47149625b44c28e731ed23f7c820906120c64174030887d07c2185c0a68dcd0789418e3218d7aa0c31dbc5298a5715021e9482d8a8ca08321ec43c840d00c2419c6234fdf949225b47b48a47130a3a54108820b00520d347ef842914da2bc45778aaf120e305c222905910f60f841b680c52082415446c4fdf94923a547ef8a6d15e241642224fdf949225b47b48a47130a385c1a6887b07c20db41e280c501960554496891f02060e2a039d04b069a221c5248a471d2a25b46528fff20c201b40398fdf13920f8443e887b0c3e01843b7905920be3f348318d7d20cf212453a506390922ee282fc6e7107a3eb27efc42b110e01dc039806d149225b47ff8f69069a329452689e9148e2614105906520c6417c43e83e106da0f141e180c5033e1a6c31085a311ee3f7c4dd505f842a0d344438a4912da32945258e731c26187c03086431f9a1dbc8338d7d0f4a00b4019905ea0cf1dbc5408d7f184e2fa45f3880904c2372c4238be4a0c710ac831506584160854039806d149225b47ff8f69069a329452689e9148e261474a8af11726418c82c879b0f4a21f45cb8b9907c241541b683c5018a067c46c88fb0c4215e434e5063948e26145248e17069a21ec1f083c5034e0e2a830c4272096221c5248a47130a25b47b4834d194a41841f089c906da0f1410a820b018a032c0aa892d125e24a449881cf20ca103420790631536018458288d910f241543cd8b0ca0c70854524896d1ed20d346528a4b1ce6419c10a8209149225b47b4834d194a00cc52b8a8111c2188483186fca0cf41746238878a0cb29344f48aef11c2188434d5061a096221c524896d1ed20d346528e9510fa21ec30f80610c864164831836f01961dbc52689e914923a5483086ed093a3f4c7dd869aa0c729244b68f69069a329410a90618ede292c739905d005a00cc5298a811f9a1e9482fca75151a201c2ba87390be213e282ec76f1a4235f45618b0317d2416e404880706463e6282cc76f0c8629b46238c270f622e5c5c986cb042a1b9a82bc2611f4141562ca86d71375412e825866120a721245a2504f85661d9a825d04f168229845728d7f16a21f0c82550518b261742827c88714922984572834d168235f45a58847169a21243648b45209b164c4dd504b9f9e2d3a7b4c34d07ca03341b64d3b91b63da469d8c08a09306e423a504780320054021504586da05dc1e25043909e2fda820c92b12ae0a9c1e4903f814e055281dc793207540f63cf86fca0771c7c37c4d3b981634ec5d750398f0a15e44035009842a1b246b187d7201134ee31e89cd16a62c545cd8fd9088a35f46bf865d17d6300c10a8d3aa06f1e6c6475035842a1bb2814c40f197e31b42a1861b205217027b4c8db1ed2303481a866110922f0a81acb5520673fc4817c84717ed3da61de8f69163a3b345d94f699ed22d0c8178ee78cc23b9a818c30311ad111643e844510f140be5388af5205e2e9c6be8b8a9fcf029c7f3502f94e22bd410a8b8b1afe2eb469d8bab1f9f3f1432086431f9d3da61a683bd1d9a21247b4502d8ad2323a7b4c63d10fa21e417883e1077a017457c8f69082a185c6e6814d20573444527ca4f07893b3631e887d10f20bc44e68ecd204e06540358c6d0c3640a605b8f6ca04f18f4812c5fd0b79408e3e18c1e949f262452750218e421ccc5ec87c517b9407e10a8faca03b18943108c3c9fff0d347ff501b86de406641e85a50dd1405e3e28c1ea02b082c1088dbaa02712e468d4cb5996a16c2808c39b196f032c65b8cbaa01f16542cb88d2a01b3fc4805cb930e422e52804c6e9182e14bc61e5007960e2b1c4af4e2d842a27bc68386e91c5a0dba802c7cf183d400e12282411831236e46d8bd0a0031bec37b82ef04653ffe1f1821106d5236e42488da9ffb0ebc5cf4fe993fe292c60f4d878f36361c76288789b0f1ec443d82ed05c61bf43b3876b095a15ac6c34e01935223da46dc8db1c023fa45e94fcd8b2629245268e9d1ab63f344dd4fe997a22f545da873916c23fd47d2834d17462f342c98fe89ff716b41b78ff9892a082437d4ff7875e2e3a7fac79b10f221ec37b85411fe7066432a4e0191b62f447008bd29fe33d442138395048e3fba700cbd51c022d827f7ce191f413fb61d788629c033e947004feb872a3152700c34d1c022e3a7f3c15501a224644964e0195fa29e47e88bcd1ea229247098fe9107a38047f34fe1884e0e2a700c7cf0e721c1c57e84b91c023f827f4cfe51fcf211c5e54fe58da21f3c4ca8fe3948e221a7f0c4b310c613d41d7804e9fbf255446986d7054d3f7625684929f6332b47a848db97920ef446d8fb09fb710ac214895e9fb32a4458a8fd117f9236e7d28bb50b3e2f5453b8abb14f22d1c57e8b6117a608541a68b8f1fa22f343658f51149225b470b89bb0b32166c213839507120e2c4e4836f047e03ec1f280d111b6246a7ebc3531f7d3f5648c88fa9fa7026404a869e9fa33f14328864f1f9f309c65f887a9d5f2bf47574fcd93d2) (ReplayFast.packedGroup 6 0x424a855cf371a3e3cb2818c6650cce0d341f390a9147628d44b68983195a0db41e283c3111202fc81850a98cca199c1a683e71c9e21ac3138ca9187a23fc60b8a0f215222245248a4712da261484983c4a1530d341f387d306061f341e18791130e25b45584ca9869a32a27eacfd501a1429e51f89e90d35429605e83709f7730f47dd8c16a1470cf441d50a18f9e2fd27ddc665092e15443138fbb0d3d427e3a782a6a13b12cc37f509b8966170284cc4b30b71425e4e48fff041630ba84ac4ad0b71424e1a68fff06da2384053892f02a9423e004800b0b390846039821117c62d5c1ca908ea123068c34d4ec1839e3b02847c6231c9e28ec4b68e9d07ce27245588c0b04122fbc4248bc51bf6421e24a88db8e721bea108c34d00e60f9c21388db14f62bfc5ef821100ee21245db85930cd6423c445421197be2d24108839515fe29ec1a683e70e4e421c4444727869a0f9c3e687d706062f745ec83c30e4e261c4c4896d14822724558886b0412394c5eb421184222d22847ca49148e26ec66a89851c9e21ac1e1862b0c5a1d3c0fe82d111fe25741534211957e29ec57f83952119015e1a68a3b146a25b44dd8983078a0f0c0fe8751054e015c1088155018a0dc2846c34d07ce422c67f90879492291c4b68cd5130a3da47ff8e4f078a18ac843892911ed422e1a683e711fa240c497908b1c9e21ac315862d11ee32a67ff82d1195225a2845c34d147628d44b68983210e0f1246dc34d07ce188c7278a35130632b41e283c31112222c181907b0c46393c51a8cad11161994333888907ce0d344c183c306060f1451f89e9147625b474e8cdd20ae236c5718aa511fa305c4978155019a0dc42d581f320e5236e1ca88daa11303341b848db9d3a415c445866711120c0c688896d13923da47ff820b1092236a83dc6650cce41ec5a95087869a3da41b69085818a055283dc6231c9e28ec4b68e9d069a0f9c66e8ad31626305c495905702aa03341b885ab041641ca82bc597018a16aa714c9ff127533ee3348cfa9abf19a46af8d2c91b72adc57b8269092f199471442699206125c60b407391b601cc1348b70a05318f443c887d20521112134cb6f16c62cf45b6842720ae2d6c5748a651af235fc7e7876f16d62da43e188891492292c74a8e7304d241ea82bd081111629245258e951c2e39cc5ad8ae914ca35e46bf8fcf20f61dbc5b58b690f86415c404508396d61f145b350818cc221245af507f90fa21ec3d88c46892f23dc24b88d4a0fb1b3c36688d4a0f72ba45328d7d16ca35e47e7876f1bd22da283bc66120a101ce46d83bd00e62f845809077174a3b345ef5077969241dc5c850798e6a20ca83bcb0114fa0d346be8bd7042a2f7c6bc8fcf0ede2f6c36586e713da28842c98849176d41ae0d7838a80e701cc8358c0ca0eb407465d90738b2a165c46a4fef8f8a091c7f78888a0e3081415f506b96aa30244248bc30cc240ca834cd11203e291a69dc0ff11a501ce69d807311b5377e024827080e701cc6ef50598b262f126efcc0b10922f142c9834d1bbe2e7a825ccb31be1377e5ab8b1d153235f48318d7917de1dbc613821518021b2c2d2ca211bbd01ce0398b53072a16927e0c7c317f916960398fc10b4a2d4a756c093012e09ca2d2c4272096416444588891a22199433390410b4a25bc62c8bc11d5a1dbc6b19065909e2fd2756cb15152235e22d2cb1315a60d341b780c5019616944bb8eaca0bb0bf4183826c8b4b41045898ad3162a2a4454789ef0b4a407a82cd04116262b4c58a8a91151e0d345248a471d2a25b480f85a506dd412e10a904195222c546be8bea8b4b20f42d286eb0ede35e27e0c0731735125e2ca84970b513ab61c58f331f82040a714c5510d2d2c3682a82a680e7412c1ca904b00e638a47568b0d0cc2410482c884915f1416683390631afe309c83487c31f5b21245de4b0da0b22c347d680611b9a21f444583e1149225b44e44fada0b23d443b79063069a29245238a4d1d2a25b44f48ca50dce20f43658fd31f5a294c6138acaa0b321ec1f089c91f6225a2756d04b00e638a41a683bd20d63ab432e888520ca41644c3905d10fa0f841e2906f829a185a82ec64320b941961de87bf10f621e4321841505d20b8c83287bf17321f0c3b38b96a0cb1cfc4194ead877a41ac8258e291d5a4164524905d0c8641bc8328b92a0df21f41f0904b0ede0d347089061908e2e5282eca6d1a42309c82e50599d2a25b44e483e120b221f2756c3bd10f60f844e48969195a3dd2714c209042a38a4586887b10f210340308c4700662a0437f8ead0e422a343e28a849c5338a410a83bd1ea21974835906120dd41ae02e805f00c2105443e5061a0d641843d88c470889418683584450c863484830506f842a08245c98fdf0df141b63e28b94a0d321245df50658f361e94806cb971bee2e627efcb9320161ccc3e28b989c530854014834d1c523f7c215866720c938a658690410cc24032586d06b20d22c14714879b16221f0c586506b95021e6c3d28a890f862a32834d0631afa35fc830cc2717d21f0c5f3500d9492356c43c90410c3e164c2e7803d1f993f7e806865d0cca19847ef500d842a2e4c806879b0f4a41765cb87c31731403610a8b930412403437c4073a09601cc333906920ba307a82fc6cb177941761a68a491496)) (q (ReplayFast.packedGroup 6 0x30144608b9ca06f1f148214dc1884e39f41a68007116e22cc31e90df11122924525896d1c2e39cc5cc9037164a18042de80bd072a0e241b7836d04c20f846e08808a06f0d341de85fd0736045431e85bd0b72431405e90d306de0db430d821507c215a45c9903710fd437e0038e7d116622dc5cc87c520c143763b7905aa1b717f484c50d78ace145a83dd0d70c2939f673e8b53072a41ea856c7930ded41ee5ef83e7069a42b42138baf0c46393c51a8983195a0f141e1888920f6222a856cbdf215a2d4a83dc30320f542b621390450b3e109c8564e7d97be2d4c1ca8e7ca1a31bf4528876aa03f294437c4e7da1a239f45a98baf1492407c5898ad3151e09a6332866712da3da47ff8e171d3a0d342138389047e090c60b901d20ae09a280fcb53203e3fc45fa50cfa02a16842bc8696a03f2d4c5d78a4912da3da41a690cf175e407c5a950d983420e2a80fc701149225b47b48fff16262b4c5478a47069a213c5e08593203e3b065248d5b148e164c2e78fcd132a4074244893313463b0426050cf96262b4c5478a4912da3a74065836f041208545f590c9092a1c8c37d50c98b6216b431090149cfb4344524896d069a0ef473e865d0cc22d4c6048bd11782109c867839b219139f673e8bd0a0cb2ff43658bea9d8329344f48a491ab601e47604fb98d361a5c0d081cf0af23ee273ecc0921a229244b6834d0c7a2d4c8328b37072a17fc2de9099017a39f45f5506596a643647f89064a1b343445a9839b1492385c1a68bc1084e315a868cbdf21a23d4286bc1bf0c3543560e788fd1269434e0c480b701cd4346003866118122f042138889173622ec60187c520c9433e5e886611782197459b83950bd243144b48c2b0712213c1238bf4a193179486242d7900e203416b8326a18b18f44e685b90b7a185c30a80bd031202dc0b6848f0a6a0db4046807f07c2145c613887e9e570d3479550c18f3621fa795c3e51e55369601c803b072113f63cd86fc84230d341f28da480e7026404a80930d42048c49289e6800f001c0398b7115ce2aa45318b63167a43041088a49148e292c5268e171c2633544c28a071ce627a486286270c5242041a98427219a30f447b892912aa43241cc838b1f4203dc07980ad047e090c1e283cb11a6305c43382a70dae1f4427e8752a1930d4c21390cd109243245af50cd87d221ac16883c2a193109c1a9884716ce091c1c881010c4e298c573862911ee25544948c3d136e24cc21383531552211c5b382470722372c05681cf078a0f2c34f8867219a01ec864857ca19b305c15390cb8faa3c0a864c7cd20b5431e2158429182d431666a886d10d20fa41f59081218a21245af842706a60e6462b50c595ce298c4248b5f108e0d4c2138b67048e0e44080869b0d2e073c2958fb88423001c5b882112181430e3c78a449fc30d4c7f0421184223d42860c00716d942fe4458429085621b44348697092e0fa4295895ea17b17fc84c4ae995d2005400c8017144508468408b62800f001c5ea8007168e0e5410850b38c462e8a108c007168e001c5e3800700e6109c5e8819f146a32b468888491769069e68a888a800f001c5ab8395042102b60d380ad02a90846108800716ae0d3403983e7181642cc51d896d06da2ac45f780bd176642de2fe89f2a1672ecc5ab8c0b07ce393c859896f18b22ecc2fe90b6a17706c432f8c16a16f187c2dc84952132211c5f78e0517f142ce30f834d06da235e05e9024800f084403980071692109c1ca872795fe29ec55f834d07ce2f7c7c68a3b146a25b44c18cad06da0f14444888b19fe05dc05387270356235a7c6c34d07ce393c4358531195218bc0bd8183078a0db44b689868c5f18bc47089dc800f08441a6807307ce109c0038b43216e42cc4458a49148e25b466a89851c9e0f141e1861f029a0a6c5a98f8d21630e5c58f4f8d8c0216f42dc884710923e3405e80d70c2e186c4f090b106e142e600b89e0a16f297c571834d07ce4114859888b1492291c4b68cd5130a27241b68e4f078a0f0c16681f3014e189c47d88ff11c225044ae892f043605546da90b580ee0a9a859c661168a21245a94007872a001a858c56904121a3c103808b04b542be1b880a701a1244600b8a28800f0d341f39045215a067c51d8a3512da260c6568ca513923ffc1b683c507863444444888b0416029c181866702aa24b4497891912b6034415387511376244400390a92061067e822834d07ce393c43586271952000c4458a49148e29344b6898513d232944e483c50786082c7e98c3d11fe067a001c34d0cc2333c00190a990922bda667c8e9199e3292001c66707ce21ac6548e4f0c4e41141a690a911c2000c01c892f071605544bb8985078941161a683e7208942b61a683e7215a28ec51a896d130632b465289c91ffe0db41e283c31a222224445820b014e0c0c3338155125a24bc48c895b01a20a9c3a889bb1222001c5899030a15b0d341f38e4f10d6189c6548b13215a42ba0cfd093136e25740cf50ad951e42b2857c88b1492291c526896d130a27a465289c9078a0f0c61e88f70416424c4db8955033f01dc03c819f054e1dcc2be869ea15b2b4c8544ee7872a0d341f38ee7208b3cdc51d8a3512da260c8224ee795e629bc1a683e71dce222c5248a4712da385c66a89850716393c1e281a70c4e) (ReplayFast.packedGroup 6 0x2f047ec8baf01960dbc10a9041a0822f427ecc647216e1c9c7ec8beb092a36aa874cb1315a62a3c1cd90e7175e032c6ce859320a20dbc2d6899501ea082c241852d185d439e58a8a9120522f42872c1db08e943265468b110b262eb48148bcea0d741ac46e4da59b4a001a85bc5eb2153191c84c50818bee18cc84c4da59812087645e8b9a800f001c6d290a9043a23045ad421da15236945b88b6321020872855c489129e23dc313878910d1253e31488df87d621b210ed0ab1b4a2dac8548b71043a2cf2244c3e904df1e2c435421d95ce2aa45318427111629245258e95129e385c7098e73216e438c1a9884716ce427c1238dcf0e1a1c247d0839109120e644248b5f020203fc25e88df11aa250c4798c17043a0124191826e9d23356c74e8e9120a1373e68987831b9e320a85bc7c5108e2d9a71ace3510d142d61f4886aa15f1e0443550ab9b4a001c5b790a9116e2d6a854cda516d9429e1238fa0a13f1b541208708a10f185c86985c0a0631c8c6924da5800e000c5ab9031072a369273ece350d3936965ab8c0b1b4a2fbc5628e7c9b4b302c6d289731482393c30f8be30c46436c5d94e7d980e23045cf4da598162f8c84f8bb30c46393c51f89e914760d341f38b571b323da4648820916362b6c54b8da5210e2e7c73e88c1180d421e74e90870b5136965ab86231c9e28ec7b48fff07ce0d3451f89e91c2e36645cf88c11b4a301a852d0a71c9d427e60583e7069a0db405e90b6a063000c0038c0d2062422e45b8b9ea08b23d447d50318006302a810c697034a1a8280fc5790a5e201a73ec20b202a403c2bc89311cf93f9e39186f69cfb1a840d281ce9b4b2c6c54b8fb90d361a5c2bc88e1126a073c0d1838a8e4f17942dc40578c7a16f2001c0071cfa000c02b88c1172101ce5238cd51f19015e00180071cfa01cc5f083e716922bfc55f834d17ba109c3938ba51b4a222c67f88891fce28d44c183c50356015a7f3c7c317b61efc1f3886b0ede1e0c5eb87672042407a773c1ab211536965d283e715fe29ec1a68a49148e25b466a89851c9e21ac1e283c3219a18ac316876f0f06238447f8bd7154b24bc4ae8f9904120dc406285a302aa26ec03b81fd83fa427a393c3950b3e1c9a2f3ccd5130a393c43590cd078a1e240bd862e84d315ec4054073916e2e42001c34d04d221941f3800315c62a940398b430c46393c51d8a351d3a260c6568427078a0f0c4458cff111206ac181865d182e24ac5a3814d1686185c30e85370cb605cc82b815480e7000c1348e7d000e109c0398b5111822d020cfc5350c3501ce0398d1120a501ce5a38a5f15c60f9c1a68a49148e25b466a89851c9e3cdc43583c50786433430f86270ede1dcc3c1814d053623ec47088ff169e2504497895d0ece185c30d856b00e6055400480a704360dc2039c19d00ee1a3c15385e703e64292001c26907ce39f41a680070006109c03988c11716188c7278a3b146a385c4c18cad078a222c67f888903563694577805680e70f9c1a68073033e199c33286611dce188c7278a3b146a385c65688891b4a42a402bc34d146a260c1e18303078a28ec4b690e100fa23f460b895d125e015c2cb907302aa082c844419f87ce0d344458a49148e29344b68cd5130a27a48708e4f1e6e21ac1e290cd033e189c311876f11f62eb448c8783174e3e6410490ae9f331ce437c407387ce0d347cc888b00e6188c6cc8d1f9a3e393a039c39b00e60d348558a6f156640c27ccc39b00e60d3485583e71492291c4b68cd5130a43846cc8c911ffe393c43583c507862eb410586270ee63b0647f909312ba42d26ccc39b1b31256e68f836c80e72bcc31180cb00e5067e57986232191000e13483e71cfa0d342cf80031d82199c213895b072a41140cf8a3b146a25b44c1836d1fce0f124adc39b033e0d341cd90ab07ce28ec4b690e115de2abc818491d8b32173a001ce7d04d2001c7cc86610cce0f9c1a6895b084e0e540019045147628d44b68e1713060db41c583c5014e040c48e80aca1c70c943c58808a1c3009c0148370a19f1e24403495b8cce23041f3834d073642ac8678427000628ec51a896d13060db46488fff078a0f0c05f820b02aa24bc4ad8cad11121f343e182a6a1bb025c40650cf869a0e6c8558acf15162c3c2139030a193026404a869ca017393c71a86969f3339f41348ec19ea2291c66a8427072a067a6e0c0991f3109a673e800704d22d5445b8b4084d339f40038dc11d822ec45ce8a93162e2b5c8058a4920660e5413450378b26173a805cf510cc22f0c4608c05084e40dc4444ec1916e22cc80590cf1716432421383951d8141a64d184be9d8329244b68f691ffe2abc5778a6b069a3fc45ca884f171a164c8348ec08983122426050cf9ea2432633090c590922e32805c34d07362e648628a491496293474e896d1ce627a47ff8211194a2e2c5778aaf01960dbc104820b042a432483a8b93092a402c3338665182e1f345578aef0e72437437f500b81960e6c4b68ca5155e2bbc74e836f2192125410a8b9304120db41f090cf1976187c37d90c120163f945cb50c5884e344444487c5108e21245dd4dc19b8243145e950df8d9226ea862c0071cfa410e45b8b8ea05f15842c84dc19cfa0d3400384271b82410c5248e17072a0e24123902ea08734445e18889206e)))) (q (q (q (ReplayFast.packedGroup 6 0xb341534303859a086a0fac371210a0f2203cc1f50435001611f80071d5a3b041818427000901d66608a34800b0e54002407387ce0d342f34005961a01cc61b83e7069a01d45078073186e00144b48078800b393c31684890c5623fc4ae83e710d61dcc1a68983195a3b9c1e190f7000a0a9a03cc0731c9e18b42448c370c5623844ef83e700ea0d34349836d0b4643248498a4f0cda0f1401e8039130e356c2e9407580f201d403d908c80e730dc5868072986f0d346674b0d961a211c5834b0d8f8a390c86e407387ce0d3434980731f1a283e51d8a3512da385c4c18cad19223ffc1e183c521ee222410581ab0f860a9c4ae807d00720e2a039c07319fd0c0e7608acf15162c3c2138a0f0c0e17e459a8bad07360c0a507cb0f15162b3c61b839506070f9c1a68a0f147628d44b68983195a32441b68fff07860f144448cff041603140d58303120e01f446c895d1619283e1f3834d1c9e21ac315862d195223fc61e8a0f1fe21e445588969130632b41e183c5111233fc0d58303182d3fc61a68ff112da41541b680c5212d3fc64c38a4920cd30de1ca8bad07ce0d343498ff1147625b461b4ff1961e2a2c7c64ec187ce0d34829842711162924523896d19aa26148708e4f10d612241e183c50f121dcc0bd8ff1072a3b02880c6930c5d3fc6036806f00e23fc442390069d8325b41a683e71922082c0bd90e11d8143ee0fb826ca0a70f9c1a68693159e2a2c5878427111629245238cd5130a393c43590cd078a0e540bd853111fe283c47d896d07ce0d345588c9106da1e4410580a711b241543174ead847e001c8298c0321f644147568b1315a62a3c8878a351dce4402887cead16262b4c54783e7069a1a4c7278f8d0c5a18ac77389691b32293c59b866b0bde2f02882c39b22093ab61f3834d1d5a28ec4b685f7175e3664882c605166d3ab65898ad3151e440475686690bd62f02880c5f7175d43ee1ca842718062c4c5698a8f07ce0d345e890fb147628d44b68ee706da2ebc05e8d8aa1f7300c5898ad3151e0f9c1a686931c9e21ac7c687890c5a3b9c4b48a4f219306ac0d783c51d12261a527c3e7069a42348498a4f21ed3b9e1f3834d130632b41e290f719fe3b9a835c783100d419e1e1874d1111414e11f83e7069a300c213888b1492291c4b68cd5130a393c435848907860f143c48773072a05ec1a683e721c232441058b131d8140ce30f8e4e9d5b393c244862d0c563f6a6d2c989148130de1b680bd1b162f3a11fc007186e08fc5aa8b511d5a180c6d24fef997a26f26d2c65d116a0ef47f78da5168d3fbe32e88b514c22b941a690f9169e1f0c21388891492385c819838b072e3fba819c8b520a6197407d8fef968e2c7c31b8fad83c61b02756cb41069a0ef482988b514c22b9487c8b4f108e2d348828fe50b262d0a11fcc37000e40cc11f8b9d0c0622d432e83bd171e369631b86c110f221f40c8895185e2105211fc23f12a230126c5c6330b7925464238bf7084e0e547f7423f9b4a180c1ca88c31b1608fc4a88a491d2a3ab473688c30d46197454090fa92a3230c6c58427047e1a8c87b8c1f19fe1f0c4a84ead91861a8c7d6906721f125468648215069a1a4c887896f12d225446158ead220241aa11fc6a3069a19ac3348427199e445c524896d1c2e0e2c7d080390b9203fc121823f1376443c36586d716063062887d0c9221e08541f089c8a22f109c334866b069a43dc60f87c32192085488783e1139225bc4b4895118563ab4880838b182e172407f907d1441443e8878ded1799443e87c90fd90fa18dc53c50c9950243e45f34d8b872a230c423865d1b161a8c8648a491c2e109c7d08247150a28e2864c8c30d4643f26d2c8c3151a2c4487c8bfb069a0ef42138da517d21b2c423884917e62efc3e790c920c33efc4444da591863692819cc3720664182886c64d10f941867f89060a06730dc003910d221e40ca88ac5931be5444e36c88d89cdb08547365111918642dc3cd806110f1443e4618603108e1a8c6bd910f042a444487c8ebb1b66292474a86e70ee23fc45f851119fe22a12887cff117c93aee4438df70f8a2fc26bdc8c30c061a8c39c8ebb147219346bd510d908e3fc45f94c37986e2d4a87ccfc50c9a43e2885cdab221334ac6fb5107817a16b2882c8bd14c22b948148b46a207316449d5101806e00ec56190ff842a09c287ed0231511437604c90dca1ef10a487ac7cd1111337e3d78cde951342dc5e68a891af942de85b879b006200cc37e46a38d4643d22e1c02f006629c432385c28d47027405086a30d8d36965468b111afa2f3a61bcb9b1b4a001c61b865d15222c5460490f717a143ee87b8bc8a1f33f1479e840d1d8543de31b8444a1eb027405086c4a1e7362c0078a790c6e410430b81db02d943c6323887ca1df00f401c85d2a1cf1f0c4444fd9920623c4024427384e609c417c83289f0b1b444ca4c379b4a300c6048007077a3f6459b81e30c0a3e145238c3717822f44820c6370cde1b0261bc3bd069a439c5d7859313de341c4ca8c370db64102876c57b21d7016c4dc4c3796262b4c5478beb042a1b3436790e9072a30da844c34d07ca422261bc34d1ffe3da41b78c3711ed43a624e8785206942de650840f14713f661a68007077a0e6c213888b1492291c74a8e9d12da356c7ff821121d2) (ReplayFast.packedGroup 6 0x22dc008800f002645dc511842706a629941b683e110fa187c53a8cbb138a30ac1c580fb212721245194a758026004400785930bd92996008800f0026109c1a9896918560e2c07d85ed8be228ca2e1c011001e004c8bb8a23116e29a421383532312170c53290930bda181c53a8a1f13b203ec0658ded07160f8462550938022003c00991771446170c8c488b714be287c0659093144225a41b683e121f9424e008800f0026424c512911115021b2454250938da22a164238a8494bf0ebc52f4a658b8622dc0098011001e164c51989d90bda19bc87945c3802600440078a310bf2170a4e6ca6922e62734849917514c9451e3158868a127004c008800f145246241f38a99084e0d4c0098011001e451c2f685f90c0e29d45388a1f01f6032c849514791860d7454c8427002600440079147075a278400280130022003c1d683af143e1cfc0098011001e27848c4835d06a600cc4248a7501f640041c58a8112ee341c558514790c61cfc1ae8a990026004400791470041297e017802d14bd4626017802d07260e5c52e8a910c0e297a4e6d173153229a421380130022003c53e9175144627347278a35195a34445198849152145d60098011001e45d4514518786fa112c1bf45578aae461623f84fea30725fc1c6518188aa1b02848c663212145fe08085d087e323844c683f0a2fb1a1430a5175805e00c48ba517b886e45e61fd83d6a2ef00bc018840b06fd45d61d1837ca2e72114548517187ea0f5a8b7c7c10da2332a8b6c31106853cbe2158f2ea2d722f46f645298a4e14a46fd5169830a06046f851678f7e22328b2ce630ba5458e1298333063d45860f191578c0a1b0252bc8bd10f9294e3b083da8047295c5298023110a0c240bf91570d35457e15d8766939b004c008800f0c3e188c4e68a30a2bb33fc46e46dd99aa1b74434515b907a295c52980230c5618b42d086e50dd21e3c1068dba8b4f169c1b746dd9962265436e85a8a2b30dbc37185b0a2af068c4af513f946200cc017913ea2a700b40189152a2ab07140df83daa27f44fc2e05153867e0a628a1d14310f9454636686cf11a5453e65985b0a29b1f1476c514b8d86217435f4ac195820db28a3d14700e545263968a84a28f1cec3978a81070e284a8a2c617029a3b426fcc593019637e46f951438c6e2762031c033005a018c817c4f5205e13e28a0c9d31be544fe31e89d89d6317f4758513d8f06008289dc49d2273126c6175137944228d289ac5690c3544ce52c80130022003c07d838b12fa26fc8288a311d9a27626f4c2171bd144c63cf879d00d544be12386d3071a03fc46c512d875244ae071837aa253019c03287ba9cf3174c73c870aa24f1cfc27c5125897612f460c51238822104c0354c8590f621e420884131909321e43d88790df20664643512188061014762806b0a8621e2842cecd0c7a21f443c8403080a150c0354ffd82c6186a734d08517de3ff424a834b108e2fe44248bc5072612cc5d98593173e0ebc1d68b3b16ae03ec0658247071a39a42d6511f947621aa870c593019632cc2d650859ffa12544238849178a0e4c8709084a23b163c27b511b891a134288cc58f0d8d445e51d8e950dc9443e32f8f8ea10b2fe436486db06962c6c56d8b57048e085465589ed13ee322461588ed1b7e1c241c68271097a3ccc08080fb1fb13ff67fe9084a20b06341ee510385ca0f72849c38b1897312c4bb508590b62cec8428849178a03ec1a5884717f20e4c849896918560e341238b5721c30eb45cf50c987b20f7c171841ea1270d2c42c839306de082437d8b9f17de0eb410a8b56a11b0f6417183dea10b02f406585bf176510c61a586c91ac6091c4f68c8918561c241c68389035a10c2833c1b30d7d414e17f81f705493ce61ec83dd062a3ce27f8c22f0df13e3636591031cd93b9e74a896d0dce20fc1b54ec183720792756c521093d3a3688186e49b9f08bc3cf879d06f20df40ca806a9a4f2c0400b8015145530b6367834f137527e61078c2c93330fb43c7886a931f1b3c1a78994870f1e0c36487c51b9e22244fc83870e0e353474689fb1c2600ac29689ef19aa286c641886b21ba20240c282d911fe259c4c783271ac6109c1f843878f8a373c44488870d921e0c01e85591d5a286c50c8e951c26335464186e51a4e344c434847d1332268c25f85c7070d266629681f11332235424f8597070f0e1c4dd4e63807a398a756c7c51b9e221c2ac803d111227e40d886c90f0643744038903121a26d44d38ead0dca316451e88690a521a542bd4ead8ab211f429384bf0cc215ea6e7c7c50d921e0c5248a4714963a547098cd51ce6320c3728d271a26373c434886b21ba202416c852d05f2061461d4e63987a33a24fcc7c50f060c1417d8d1313f22022721c3a11a8504360dd810c99d31564667c1b1182d33061c58305071932a605f835106d930e62de85bf033233a261bc73d009a13d2586c6d118712bf637886f30a8d2a96257872694f3005c00c804094bf078c0a54a4f896a398a507c63715fa29e476149df8b1a1b1a336c33d08e908fe19e883680e7001c11f800516a2109c0398b530cda297c57183e7069a2924523896d19aa2614727886b09120f0c1e2862b0c5a1dbc3c188e111fe2a945a5407394be2b8c3498b5300e6291c336c8890f8a211c5a645e783e6)) (q (ReplayFast.packedGroup 6 0x144c30a46a38c061a8a908c1cb0d35483e0b583dca41b1de4373520b8f1a21a2904c25d051d43ae875857c9b2f1e0c6cb52078c463a6e3b98e9aa40b28ec7098706a407188c72f520182d6186a8ffce131ba147f61a6839b1c2147ee4ca897718ad47e604f809b047a091c57283ad0e820a5a8fbc09d013601fc8f751f5885a1f3444651f3892a1bda8f8c4951ac221a28f7c149029602d408951ed81c616f28f5c4f7223613e28f4c79d09561d942b78492a3cf0cfc41951b38e4a46ca8f2c40f184d478e20083d6a3c31dc43a94ab990822ae28efcb891d162e028eec01d01d1476e15e876aa3a70df41bc819523a547661bc91d787fa0ffc03551d586fa0de437c86fb032a150c8e9c2f100d531063ae82ef188234ba87ac2bb07ae0c743b342fb85f643d28e8c86910da1e241f588f6a39f0f641ef819905c601aa8e6c3a70752013a8e5c3f902c6066a8e4c04f09e5471e18e8449011a1ff28e2c545033201aa8e1c18702dd47060c3816c9d8746f43268ec31a4246fe201887aa37b21f443c84051a4146ee613841310f946e62c785f70d79074e46091b908e6074c03551b991820cf423851b7891230ea8dac8bb067e20ea506c989141946ce39587bca363163c46286c6a35f00ac01486ec94232a041aa88d88f23016c5088790a35b0374072816ea26b44d430b51ab95c2005c00c8015143d46a62bc862122e9469e0ca80e6a34b32141c4838b048e03ec5984c859776429c5bb491d88fa2472007c00f190942160079084a243003c8905123801e448a53cc00f14f1337e0078cdea263003c8984f3d801e3cf27e8c00f1fa1373e0078dce990f003c6434c39801e30e2222c00f088941fe007907e9f9f003c7e74d79801e35e2823c00f208d40a600790289f13003c7c44fc5801e3f126c3c00f1b0d3e0e0078f829f37003c7cd4087801e021a794c00f1e513e060078f809557003c5554085801e0212020c00f0081022600780888087003c0214045801e0112762c00f1d891ed600787b49d87003c7614d2f801e34ba79fc00f1e7d3af60078ebc9b2b003c6ca4d85801e3612690c00f1a41335e0078cd69afb003c6be4a39801e28e265fc00f197d35fe0078d7e988f003c6234c73801e31ca63ec00f18f901ae007806a9887003c6214c27801e309a622c00f188910c61ca8430a34717fc07351a18bfe050a8cfc5350a2946761748344a337062c0b64dc58c8e37128ccc1970caa16dc2da84f0a32f0b8415f49c3938622dc514518f85c20dfa4e1c40b10fa003c20591991386465c79e918f10f6337c2a287b705de0de28ccc3a31451465e83189d8a32b063c23a51938326079a8c8c18d02dd463e00789c31afe2762742c39f1d09333e2a78ccea317003c4e1918b184d46361bd837f074e08d28c5ca2f082628a41d188b710fa46260cb837aa1f3003c87c517783ee09328bac6610d2d45ce24e849b13f1004e1828012a2bb174c2ac85d0948b320c522915ca0bb091482e870894eb174453a811ca1f322f487c515d841a30ba8adc20f069e0dba8a9c603151945263a088629a3f347c64851438fde457a40ac8150d8544fe3348d2ca2670e1c0105111947643ce6ad9076a12711cc237882d118d3ac63e788889b6f13242794da18b0e20c26c1c56f114132ce3118dfa9533164c2e94a918c2a2a162b88764834b068c0d2888a95030d5c2cb899494fb1a842a7857c94eb07246d04a71949203ec70b838e94db10041bf4a5f8c3e1af2007c00f14d9277621e83d691b7031448546318bd216fa2f6c5dd09e1170e2ac870680c725241264033863a111a018c2bb087a0f7a017c8e113ba18c2016c49b11b1008e8ae888a802723546744011819632cc6ce400f8026004400785c31522008c51683fb116e450c2e1800f0022004c0118a2d07f62a4445b887d00623b8c5119173153200cc017802d21e6287c2df8a7d0c3e004c008800f00c629c2016ca7d0022003c00985ed07f622dc43e861f0022003c00980311dc6288c53a80130022003c016913e8047004400780131522008c7588a3080472a4401188db1501297608f8db70719236e019803111b5018e849802d8cc237d2011c011001e004c01885c315223b8c511917315320d2c01189f712e600b44f08395042a0dbc0658062805b004c008800f075a00b401083871509008e54891731532008c031ca5d075e004c008800f0c12297c546802100c60e1c8a44a8d91821cfc43140238022003c00980310b862a447718a2322e62a640118a8494c3230c4b8c60310c5008e1c38a8d004629841d6802d8e82454a011c387151a1b240658397069600cc0168215048e358c646836f0f1e1e3425c896f12d225c44b6873f13fe30ac51089e909ea1c241c4915b0b26360c3ea8022a1fb1f444814d69917621ea0d7c42f071606bc4454a698f1a40d4296886884df0fb413740f7885e03dc1c54a658096048a52cc3f311c226324e6c8bb1ad1170e2e1800f0022004c51445c3801e004400989cd145a45dc51188b70b860e5c1ca8a5d1e0229822e1c00f0022004c4e68a2d116e45cc52c89d91d9a29c48bb8a2314d2170c53280cb14e9170e008800f0026273451688b722e62a642e18a7d21e6287c8498a69084e0d4c3309132a1e700bc016800f075e21240a5814703ae044a532ca9914ca29d63048a5c94cb) (ReplayFast.packedGroup 6 0x33544f48dfb1be2173c434886d22ea12740c084bd0f1e43aa71ac839106615d43b78e350d2d48d691a805d0516013a943c3b11e914a165238c1e9cd7109c1a98e6aa507109c1a98390a38306ec05c91c0a503001c5ac527f870e2daa93ec2df068149ee02e86b103c23cfc41b527985361d5293bc251052949d62139273932a49c6523888ea4df38e4752526d85da0f5a620c05d0a26142c0b1816b00d63104043526b8ce22ba27b2c6cb1ec949a602e873f0b1e180c54686bd075e0eb4027912709ee499e2468d80a4cb1cfc30184eea4c70d4c5ac52618a6e145a918c6230f0648ae2c991f7a26e21a28f4cb8316fa2cfc5bf8aeb155a10c28f0cb7d042a2cfa8cbc1c1088145ce30e8615031a05b2892c0650cb5435605c816c94f3017400a8a78a1671b243725071a1662f1a823c10701da052a80ac209047a0c8414850079f86187430a818d200714f432d4fc38abe14cc2c84fb98832187430a818d0a82196a7dbc49b1cc938a67148e329eff07a40f5818f009a051a7b3c5931486210c25e84bb12fe399253ac34b0b2603ec065839718ae25dc4be8cb1124e26fc2d5861f14e9312e6258c569d5b017400b8019002a28b2751c4d11cd313d427b853b096d388e10a8cb69bf3013414c4de9809a0a5a6eec31b00ff017403f4dd3907a3f0a002c25f000901ce441807280070d740014b1586962c523fcc7491ecd1df63be8de88fef01740c4806a8caf1fdc04787f88ca7194c03386569a173f4c7dc4a11907e2842002c883000933a60149172999f00f4892407386ba01ca65ac0292029000e4418002994700ec8014b198a0247a258ac3971bf12c1604a90d496032a0c8034af98d964782527c7a7149d2bd62428fb695e315c47bf4aed8da23772572c099199d2b8601e8ce894ab11fc75646a3908a39a20fec2d103f9043618990708143080c8cb409f8172043204ec4f50ac213e204dc05d002e005400c8a128107017400b8015003228ba040c05d1a1501fe00b904680c32ec4606907717850176041808100fe0284574805d00c20e5c570406180ba0e4c58a860923ed0176041808100fe02845748ae5160a2c546518af50e722bc43518b0100ba0ebc570834b0196018458c8a550c461dbc37c86f70412125465a8e1e80c32c54578809b00c222dc02f8aed108a0284918405f87f621f202ec09b162a2bc404f809d00ba2c6445b8dd280bb020c040807f01422ba41a58ae5160a212457c8ca315ea1ce402f8a551c461dbc4e786f912e608241198e1f00360174570409b962a2bc41d68847013536c610484950dfd026e5728b050e7a027c04d80812455325e32f85ce81432c544238ae5160a2c54578884915f2325c58c87391c4627146aa8ca315ea3a8c52a876f0dee164c050809b0106446c6d884f69d472c544248af90d462c043308ea2a3e7109c7d04e2394aa1dbc5728b050dee388c2598af49c472b9458286a316022954311876f23e637ea707c01b04523af2704c6230b26485a6b4c40b1ad12c7664786149623006c0734b098be613e252acb1515e229541d18b09162223044228e089613388c57c8e0f15ea1a8c58085930c462b945828847108a2c2458e87c524bf1ce474cd2171bb12a6e3118c1494ab383c57a86a31602188c74c8b150106020403f8ae91c1e2bd43518b010c462b9454d8a551c462be42c98847108a2c2458e834b0cc23c644dd8fcd0e06376292ec3e7158117d6065839706d9017602e80ed013a026c03f85f49d1f0e5c70f45f59d1e17d40a0522b852e48ac12e525b8cca34b292cc3e710d5495e1cf83789c1f383c58a5255957237ca929c20104ad460e8c18a02a4a323047f64e0f95ca328c58245f58bea044a572cae51c1e2c72657c395042a40d465789c8a49f080c11a4d099a1213c2926c5ff0b79492e15e8766991732c44f78c8aa493006c0765247874a17fc0718f4888631e0c2185245897a443a921c8a912a549063c18868a47f0d2c1c6523d869628ec70b838ca477188c6cb523792d230ac7d051f992c20c9a7d8c6cf03e21b9a7a6c3fb10fd3aa63eb8889060a48ca572cae5162938ae7d88a349c13027c04e808100fe11dc70484789c3b0d2c7a64dcd803a039a572cae515ea2bc44238b091d522c441c387c5163222dc6e68849161217f43518b0115f238ac3308e1d1e4b38544464ea990923aa2645cf250b512b96572884716112b96578808100fe020c91b91f91632325c574923b07260eb41d78ae515c2091c1a58215191548ee57891f9163222dc04f809d1ba711e41fd8dd2a3f348dc57886a31602020403f8083070e188c58888c124760e4c1d183ad075e2ba45728ae1069608548fc8c8b9c3e322c919523b813e027423b847908420f8491cce3d111148de57880a1013e1efc3e28b1111821cfc41c4f198cc2164c31185cf1e3221a291ad127223613da919c6c90e1148c63518006a45f1e1c47b522d9492356c828522b813e026c14c8201052d48a614c8297040208e2913c79510f10c1e1838c16a44b222c911c1ad0ba14886137895ea43f18b443651f7909247da747c09d013601740a58149016a03b2351cb151d1e1a8a90ec7cd1e95486e07c866b0ba133ee6aa8cad19f54866114837e9d1f3a3c58a52179492291c74e8cd523e216a26b0c4951ac14856074837e8a9f153c2ae8806a427))) (q (q (ReplayFast.packedGroup 6 0x12dc20c8069270d4e5e43f887907f6233a9cacf6b0dda4e463308bd6a70f476c30a861b0cfa19c41e9938710a14e363118bd6a7130de41bf83a501d14e1e32e84210e624e3411d8d3318064e249c3938527224e4e2c98bc0a72316a49c7c62317bd4e363898206a71730149c4cc0d17fe442c5f65387974e2ecc5d5910b17594e164e289cb195a31644458f6a9d373a6c5fe538397722efc6d58bbca70321149bb537f883218529bec619079e21fa9bdc34b22dd4de64bb8b371c3a2f029bbc43717354dd630b83cf10fe214c464537382c606541ee529d8c6646e42fb858f118a362c94e86bea6e3091c6d4536f886e020a9b6c015122144ce89989ea9f0301ac2858f80a6d71d9c3cb8f3f26d3475c94c53678632111a9b2c1bb0172044a9b1c8c5251d4d8639a8d24a6bf108c2128c16a21b08bc1cf8380947322f48868a38a6bb19ec33b9331802e4cc24efc8c513bd4d6e29d85410d8d38a63688e28a6b30cfc3958296a6af10443d6887aa4ab274c4bb9254a6ab44d4647861aa6a744d430d8c8f0b8114ce25184f30a66124a9a8c06b26124c329a7c22124ed4d362a093089adf163c6b7534b8bee4d0a9a4c22b07014d1e071863084af0c6412b5345883213ca9a1c72325454d061f392591b4a0f1299fcca7267b21f42078cdea6770f9c79153398b7e2b64073533786660a3a99acf8b08e94cce1878836a663005400c8a26a65f20e441882eb06814cb64a088faa6571f8c45788a0a653144c9565327a4f20f5a992c01500894c8e0c881e4a643006400a8017146523c6478804aa0df187c837531f809e13da1a2c297052a0b9c1a2531d80d612d42dc4ebd9d7a03a40328234a6370b9c1a153198bf64adc2de4afd86fa0dec5518afd26114c5e11891d30df9387e26485e282a319d40a84d0f9a1e1a7252ccdf51c3e2c5431186250c42085c52c5315861a0d0a988c545116e4c4423a819300d64c4e17283d6a6231514175806b031a0f62987c3ad08e211cc19c819300d543f63e990fca61b037c1bd530b905a208417953098812101c03553078c2e18540b1850b00d5399670b89bb0da63992982c4031e753b063638ec10d790b0e17182c2a607102c1bc887b12a60bbc2a287b6a603088c37d4e758f9e39d46e552ff916e3f4297ec22106f14bee43e88790f56448a1dfca49148e281c4dd83bf0ea94be602784f0a5ef0ae400b52f599be21fa979c82b0d814bc61ee81bd02dd4bbe1fc83f700d54bb643f92eb880a100c03552e990fa21e42028cdea5cf22948de4ec391723b0a972c6cb1b6a1de472b52e385620f5a970c3d325514b7e3ef87e10029479606b924c80bb01748f241d380ba074a8e2c05d2389473602e91cca39f01748e751d380ba474a8ecc05d23b1472602e91c89d87017476151bd80ba46f28eac05d23a943e602e90f8801f0174007508580ba4212890c05d2241448e02e912299bf017466f4a8980ba2a22898c05d22613cf602e8f3c9fa301747e850b780ba42da6e7c05d1b9d321e02e8c869873017461c444580ba111283fc05d20fd3b3602e8ecc9f9f01747e74d7980ba35e2814c05d20513e2602e8f889f8b01747e24d8780ba361a7c1c05d1f053e6e02e8f9a9f0301747c0401780ba005a00ac05d0029006602e80189d8b017476247b580ba1ed2697c05d1a5d3cfe02e8f3e9bff01746ff4d9580ba36526c2c05d1b09348602e8d2099af017466b4d7d80ba35f251cc05d147132fe02e8cbe9aff01746bf4c4780ba311a639c05d18e531f602e8c7c809f0174027406b80ba01aa621c05d1885309e02e8c26988b017462242dd85ba0fc28c8c3dd07ae06f48c852dd8b2a165c63252db8e521f94265871ca5b3017403f80150032005c022871ca5af017431f863b00d54b560c985bc829f23ec0a78906a41b1b2c90652d385da08e2968c05d224621ec967c2ef06fd244602e801912213a4e02e86830d0a3a4a966c05d1d8a1ee2965c05d045e3fc437d854323a54b261238bd8a3af01748eb52c785e20bbc1c052c581be4b0e1d0837aa583188c75252bf80ba309c3b352bd80ba01ac62385070c2920564098814a173017400c90b89e8307147a0498b872a091c36482150dd227b44fb8c89185623b44b992330e160e241c6905d04da0dac1b7855b035a0b540c0890313154aee00e801b096e01a411c52b98bee16f295bc05d0c8a192403552b58cba1a0c7928c0ca5672234958ce1524653c963e28f251a254abe31d861aa55b1dac3b28317057d4aae44d8764a5530c5415f52a780ba190432191231e7946ee02e91bb10f14a9602e88b71f9d14a652489e70cc237643118f31227e1f5c34b817f10da21a460b852905ba30f28a4c3ad121621145b58b71108e2d9c3e2884916be1d1443188c3116e45245b18b6f070e2d949518e0916b94a8e02e84b321321bdc37d8ad90a8a0bbc0355149918637645b1490b875a23048a4450f803e143c160415180ba142c035863902ba185a061cc3d11aa030c0a8890aa54303c40858b5f20ee326c60f529f8bd61b0286ac1bb21a94a760c781e4a5370714948529982c60f7294bc2b50ecd4a563e78b68a5271d0c6f45291837a185a935c1c524d53e9e1518fa6a51f078c362528d809a182a508ca1113294a2e21d843915d14a260e080baa1d7188c33085931492291c5268e9d1ab6) (ReplayFast.packedGroup 6 0x4ea6779886aa7370e1c6014d899ed6303220dc06700d2106a653cca72536005c9e7939b280636229cdc6f3283136269e78ca71b124a6c00b843d26aa0f3c43f8c8f0c2a19740b183bd08660c3c18a8421092a4ea4423941b270a4f443a0941f17da30345ff8c0511161dc49cd541f9de62e7c4458a49283b3a543728b92a7a3262c5cf888b281e292474a93d0a83712bc03593f1844a0bca9d4d3cf26aa0f3c43f8ca7191e185494d8017087a10cc21093f1173a125432e93a9173d4fc69e78ca72536005c21e9355079e21fc2198c8f0c2a19742108495283208243948b9f27e22fac6058bfd111634ac90653cf994e4a6c9e78016a8273bcca098beca7e32fb45ff910b18094f3ea01808b1b12006c9f893549b13329c6c493cf0de65024a0c801702d2071430c8c8f057a1d9c39187350ffd506618c9411856e081aa04c43d087e005a9e7cd89194e108424a841923b618540e28017086610f4a0493cf0e8a1cfca0894178cba50569c29401281e222c5248e950dca3bcca09cbff0ee230129e7c1c5002e10f49e7941190fe0f3c30d53cfa3b64f3aa04c72d17353f069c2940f0dd250244f68bff1f822fdaa07cb4b17ca2f9ca06ceb12817385474554098dd227b46568b95070e3ac45fd540196ae30345fc8c01180e3dac12389ed19122c326c4cca71b121bcca008c8f2806005c0e294032522005aa03c00717095016445888927561f149d75403863a0c543b354018c2a071400b8081062a081a9ffcc0b16a62e140028b6c9b13007c25b841900ce36229fec8c5106d4f0e9c2865d27861ba44f68cad11162e7a9e1d3c317dd36266c493fb838a06f430c4d89803636229fcd3f327ef001c5c48b7d16fe0e1c5c153f5831205b29f9c007170d3f066568eb0994f329c7e0808d003644d49f8c16d03124f8e27285bca76f0d3469e50359de6496459f903516f932be1f38cae994f3f04047808d092a4edc37993e30a22157c2b48f9909ca1cd4224884d194e1af44588440994f481c6538440a7df051c0a4818f01d94fb63688708a40f302490393eba7262eba9f4cbad0b262efa9f3cbab0da22ea29f2d2c916914f8e7e0808f011a308c22453e1997e21fa9efcb770b262dd29dbcfc1011e023400f801b096e1064033816d276e11229eec6e510d24e369c68ba6a7b721fc2288878a76f1a0c30c4fc1811e3f0489a83d3276e1bcc39b871f27414ede7e0873f276d4f4e047808d088d4f469c293c58dd21fe45b48215169d4ede9db9135079e4f4c2b491db1f824f149e853d584124f529eccbfd17d63d9460453d7874244aa9eacbfd17d630245e08bdf241a34ac68853d39f824edc89a83cf278a185428893d18e52125443f93cf88424f366058bfd17d62fd46048eb11a561fe29e5d3c911114f0e9c293c3214342845fe53c997ce1f3c5f253c5a26a058c04686831846140c2af84e509ce1d0c42693c5278f22b435e53c580d610dc0f485bd1c5e47bc869822523b14ede7e0873f1f821cd47e084190e524eda9e1c8892783292474a93bf8dd22faa9dbc6150cfa1a0c42853a99116292474a938197fa1fe45f551618682232c41b4fc1811e3f0489a83d3108e458437992b58e764e828b0cfc1256a211c89a83cf10fe058c1e99381077a006c210849522c2197433e856923b613942738745095e16f403593a9041208944c593b71de64eb475d8a491d2a1bb45f38be516964ef61238e74a7770e9c97e53b9874e0de28b0cfc1256a211c89a83cf10fe058c1e99381077a023c046801b0842125430a84fb0a061444035884909ca139c3a285bd2752082411280e710a6111c4c5916127624ee49db498b97da2b5c58b8bf716aa2dbc1a5898aa7734e1477993ad1d7629245238e95140e1bb45f387c30ea54ede6038bf317f62d445f487cf276b091c95953b1a7564ec49d9cc0d178619845f053b1a75a4ebc1c39391a7222ee29d7cbd90cc22eea9d6cb1b15b62d5c5f78bf908622dc29d5cc07177e19845ee53a9811e0234179834708a6116477191ef01cd4ad67e0873925694e566038bf31cea2fea95acfc12702007c24a84b7083201a429d84d70e5a1d1495a9394a74f30146068bc317fe2fb45f087710dca4e8e6958ddaa70b36cc5f386d117c94ad6338867d0cba476c210861b07a64e94104823b1a664e146028bed17ee2d5412392b4a70b3bcc9c293871116292474a8e130dda4e8a9d2c08f27414e8e5f38be51d162d2a9d0c25b040d4e6675d9387a7322f127e0cfc10de64e049c3867d0ad24e844285207a40e300a9d0c61b0e260f4c10353879f824e049c3872310a14e665f18cb31765481e5fe8baf240e2f7a9cad1db0cae15ca9c3c6f3011e185c42783d326eb081c39e825a9f834e0489a93870c26157c2728fc10d7a1afc22e93749f834e0489a83d3079e4e1c281816300d64e84288887f092a3f043a3821f05e60ce45cd4fc19f8230229c1cbc10cc22f7a7e0cef3180610847e08713040e08249cc939527054e86047808d109e1d1c223821f273f0ce41795387a70e44d41e7887f02c60f4c9c0849523b6185432e84af00d64e2c210865d1de64e7c779865d08423f067e0820927321bb45f54fc185e60c849cc8f6b1116292c7398fc110114e7e6038bfb17d21b2c9cec88b273734ac372539993da32b45fe90e718154e1e9c0801f092a)) (q (ReplayFast.packedGroup 6 0x7142248637188e19740e2808f0d1e213c9c2830f062a10842218cbf05e6082460593c111154f6e4fa8cbd1abb2ebc6fd8bc0994f067c6c084e10832187c2108495194e51d40e28d5d0032507c338867d0e7e1cb4a1794132795357632e861f0842069c39f87450e5a50049c293db180a4f3c6ae8bf6a7b7504c9ed41a798120c3c18e808f038a197430f842128561a3c3538837282621a40d38c0aa8571084a155475833e51ce20c8d81003a51ae55e861ca7b710849e5d38510d228ec51a8e95195a362437293ca994f007455e889d0c3930fe4f78cd510d24f3a55ec18d037a05b20cfcc3f033e500c55e8ca728d60714a1f8739094e28a2948d1d706fd067e55e929110fe100c20283cf033e01aa948d47325224a6c55e946b27b650fc65384a513d602245138a2d28ea1cfc3968021070e026aa3ac089122151ce94d8abd28d64f6c21b8683010551c69d68c06a8d74a6c55e8c3f194e484c62e9307056a51ac3b380870112511c488546b994e30fc55e8c5d242610dc5175291957a30fc653841927f6480430a9291288a227c2b88019011228a4a23c73f0e5a1ffaa22c76907a6186a948c31d1826021a55ecc3f157a500c653929115e21ce40e2946aa52330fc55e9403194e484c39c929114523d667ac8014a863484c3798f9914512af69ed929b0892329c61f8abd253622747a6cf4d0c2d4f6ea018c3ea737230ca18537d97d6302c604939b17e92af620c93fb1ec62af45788614957b106455e4f63863a1d9261fcca7187e1bcca238f63288a4f6c43c887f080610141fd806b0a6a4df444b8446a7b7329c61f8f6308424f6c256935528aa05ac44e8a290e661c8439d946ea7b730fc39c93daa8df289c512802113c2284ca36d3c31c2a3ac29edcca7187e1bcc7b19445288e12549ed946d28aa50fca1d8a29003212ac30d867107a60f3c0b1806b05e60cf4903546da8aa19f4a35c01928d30054514545598ba50ec30a53dba7b6511c22353db886e4f6aa22c08f062a0c3c64792010c36021c1e7816309565152a1fc0150ad248029edc43d1d2610f4a238c5d287650fa7b1cf6327b630fc2599444a6772e145fe8c0918064cec5b65467a61238c2a22cc3f0e725112a32d45d28bd518e5ff8bf71d162d52a30c86d0c462eac7918baca8bf2e246008bb3180e2d5c5b88bf9178a0d34a11545da8ba516c5af545d869601cc5c093df16fe2cfc8b78b82a8b72dac5ac8b6916ba2cf4a128b66a6830d349a05445a8b6511c224808f191e3d8c61f86f30842185430d93f5230e51149ff872510a219bc39e9406a88b1cdc38f94070cde511460551df96fe477c59f518188ae4602a2dcc3f096612544268845113a225430a8c8f0abe139439a86bd240d32166428b44a8b34c241bf4f639ec6110aa2bcb8516da0d341e2545585e601aaa29cb87181a01cc5b7545181b202eaa27cb810ee62e0aa26cc010ee6301a7b1c89d1ec5512e2538086a8934f7c5bb8df31645511e0468c8f27f551165d78b8517fa2f045fa8b6d069a164ca20c6d11f7e3ac29ecc00717114e766568b971d622e527b1c6170c2a06f46478d51811e110261fcca70842125461f929b1ec64d540b583cf10fe50ec30a865d288210cc21b939d27b25114338933100323ab451289eb108e1fe404d89ed0f9e3542a22c4a51e514f6632e93d8a73b197433e939ca88330fc7b18ca726aa05aca1d929b2882111c2528086a8871f3c4475441887a50fe6118082a73b4cc400c939ca87b10849ecc49527b150ee647848f011150e68f08b58a86f2e045be8b7716f62e0c330910aa52b4a545b3543597fe2dbc5e18bf716721f3c70e94339c32223a9cecead13d62894365877927394f66605888b14923a549ec53d197fe1f3c5fb5035874a0dea7b1cc3f26aa06f47a6d3f527c530fe20c93fb206a30fc7b1937d10f2225c7a688b7088d3d3681a84191ec630fc653849527a23d349be8879112e19749fd88cf0ce250cc60553d1a06a10647b1937d10f2225c61f93fb1176111a9bfc23705e53d8e61f8ca708423d8ca1a943726fe197424a93d0a86f329c61f873f286b3d8c20c93fb08424dfca0f936ca867006400a8a2513d6442c0104f6388324fec24a8c23003200547568a2513d61de47b189ed1912244439f872d0e8a008485c809b2787091c5864c3fa06a10646538421086610f418a830f0c3618540b583cf02c6021c43f8495094601ac1798209278630fc3968745282d30fe32e8c3ea7871cfc39493c2987f419461f5035a06a10649fd84490832308c55ec61b0032005455e84b6a85f2fb45ff86cb274d507e32e86711816222c5238cd5175e2fac5fe8c0925822f7a81ad035283e50bc6bc5431889e1b1aa17c45110fd507e20c8615206a507c2215429a33621fa61fcc0b1116292474a8beb17fa30fc601541f912e21e281ac419194e186c30a865d08421254a0f889d285240d49e8c72d0e8a505281ac08b09ca197404784e108421254a15868f27a24f340458731092a4e2c9fa84211546302c4458a49148e3a5466a903516d94f4622b93d0a7eb02dc9fa542d8dca2faaa15c84f279950a620c8615113a110aa13c989108550961a994238b2645baa10c495240d507e187831d09c2108424a8837112e1ca439f93cca83702e404f93f502954f4622a86c6a79f2fb45ff8c3f1809) (ReplayFast.packedGroup 6 0xad43b541a7834e25ae6bf8b9a834f067c2a08729076a227c247848d09c225ac3a184e5092a069c7dc861d0c720f4c0358c332739507e2b98018a73b0f3c1e9939d26c652ec428539d90a22e7c9c28421296e503c18782f304121ba49ce89ec834f0ed444f848f091a13844b5819f092a07140d3940318261f7c00c41a7838a1084a0f81a7003125ae21e843f00321a0c3f48572913f5294259819f294a227c4b587430e6218f49be53c1a0ca4f024b5d4a5096625aa9fbc44726ff0714a3b496b833e0ed4a5292d7113e187c319863d12d6108424a8747109e4dfc15a87110ecd4dfe60593f727822f7c330905fa0be2ee24b5d4a50966067ca52863d113e4b5c2db83b50a82108424a8729297210cc21a83f7067a52d49e682b512d64dfaa5dc09f0bc552e60cf872909c2135c44f94a50c7a18cc27288cb26662144a5bc447038207142f154b5a5220b8411283dd296705ac51454b197862dbc70e8b38a95f020ca56c6830fe23d4aa52c19f09ca0ed46c084d70e461cf439a889f294952aea0182b50ece1dac28887fea95302243ff54a5a8da500c94594a50a22529e3b583d30c395296a0188510bc6070453c546d88424aae6058bfd16a62fd4a368c02a32f311c201907e913f4ddc1da489b99aa2e5c72f8b98876b226c39c819f09ca0ed48cb889b2806135c3918735113e4a2e30687650ae21ffa44fc449038211062f18850876b465c44d86f3033e11047cc83b48883183444f8764876b465c44d86f3033e150430f8495109a51aca5286390c6618dc27284e709c21cf40359403294e11040e081b708760ed40a4914f181129d65c28e4f16d91106a018421088225ac458928f255614449459321002a46ac53a8a30a94f529c220930929120de2a53c1b7112a1b12a52c89b0966465c44d819f280615045cd843b28e6196c0c6861d294714449b6546b803a144ca354d7d916e35f2a50cb5716e2366459d549f8c7201aa8cbc89b0966465aa27d499289e21a28cbd197038a067c44d86f30a823e64391873d0e6a527ca508c47088611246be8cbf08b60c5417954a1a7fe214433794870cb5527e30f84950cfe225ca4f800f2929527e33f949d8ce6481aa4dc08726d95266727949796d6397c5b4514f970a2db41f3914ea92b2ebc5c28bfd17822fd45b685931bf61b441a68feea29f2ebc5c28b53166e2db4065839b069a453aa49d49110da3022a48ca35195a22246055487832e06641bf5197913612cc8cb542b811a50aaa41cb7701f62c8aa3fd3092219329e6538c08a32f226c379819f0a8213947cc84e709ae1384391873d0e6a465ca3f8b9b1afa32fc22b837927fd51fe2a084432906065c32d947f2912521ca47d30906f1522622a84570d89520e22194830c7251fc8c39487a8ba302aa41c541092a196c0c692070bc6070430e8449011e323aa3ac207010d4de65ba8bb300e62d728cbc5411f3221348cb8c470c6e190ca39937928ee11049fa808f28e951ce4548d7ca6f351dc21081e90882023c18a830f191e0bcc30e83e12246053486a8b5b02860d2c5c283c5130a4de28cbcf99109a508431c9473232d4a3e458928ea8e751dc9fa861d191e023c22088b10d8a078c22a844f06f203ba8cbc541109a508431c806b0c3e465a9eac35322dd465ea3b84211812465c22088b10d8a11540f1844f07022ebc5e08b6d14ea2cda8cbc421062a0c3c21c82f307c2105c653839306f9329e43690a714752a9e2b8801891372a9c0cf889b0c1a3d8c0e28ca70892227c5554ca79b02007c578801891374f54553819f28e616dc252889b232e4b5c653808d011607040de9483291152165f58bf50d924f02a41d04f0e221ffa4b5c2b312d6005a8cbc73f0e52214244dc19f154e51cc25292d70c7a16dc27084d70c3e1254a41889b087610e48cb872d290e1fc400b9484a32f465c3f8948d802e51a28cbcf53209e51a244dd2d71136465aa45c3e716b5465e82792ab280618442209197291302ec04254879ea6413ca42cead002a026c01089eb0d92365aa41c19f154e13842a087dd182612dc96b942f287b22bc11f542f908a2e6a853ce17170a2d4c8538bf4a7ab2134553819f27aa07143068f6308914f5655384d709ca178c0e08ca7a8061122553caa7033e50bc653863d0b6e18cc2a0861f0842125422187450e5a4f541d19435a6120dea553caa70cba50bc0cf8ca70c7a50f29fbd413271621a451d8a351d2a32b44458d88a6670c7499953d5800e2e045be8b870ef24f2a553d42f154e51dc2244aa7833e329c319808f191e022c2a084d70c7e16cca17947f0c7a16dc30f8421092a139c9ea873f0e8a1cb442c861d02da4354553814727ee2f845e18c0d0cc250d29eac08b0842302c2219483270a1ca439894370c3a001c0b693d528cd520e21093c10e524f32a3fd4790bc6323c0e0942aa8f3178c86a861ca85f2274a17541da82621a4a0e8a3aa85f329ca3b819f25ae18f424a84e1285e51e4422861f088251fc9e0948190964e1261fd413187d51fe45787e9047d51f666a947b90da2e72a3cd477191e0054a355477811a06f4a3acc8f0c3950be0cf8ca709c218f430f8495063a0c3c44a884b108a20dc9c293c197d630246cb8c02994f067c2a084950832360400e8abd194e18dc30e81c5113a4f04424868f2857023c22453c1913a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138483348b9888209f48c788b926f952363b283170ed522e645c827d2a2219c4a6294f509ca12bca4687ef29461d9c15794e10b79544613e94c50c2a3d3420c550f983e2df28c7d4c50ce6185430b84e509c2106435f81b31e9909f6220918f0e6209f49be550daa161f147a88b82aa173d445bf5133802a3ab404d801722664cc2a80cd81096e106403380690c363db400d92ac84fb22e48c787310882139426b827d09c252b424a95010d0a2e145f58e9318122fd460194850fe61b243c1861f29461b942de8a2918b2037451e9509a4b22db2a83c24f040d5416a518086aa031254a80550397862ec45b78ce7167154066048bdf175e188ca42427d8882463c398827d26f953fe10f8206a9fb46840a383ab03d153ee04587ff29d1537e30a85110b7a3d34a6f808b0ffd09f6220918f0e62125413e861f290953e63f982af0ecd53de0b3808485031e0c92c427d9172185c30a918f09ca3ee4257819f0b7a3d34a6f87f7016e06cc3b18085043e2244103828104fa11dc5cd518f917211043a394f529ee16dc96b884b0e8e4ffc388876705c6463aa7bc8b908821d1c27294f5109e12bca7b884b27fe16f406e80e50e223ca4827806aa9ef22e4220874709ca53d425785bd0e22537aa7acf571b0212dc20c80690ed641ec97b92aca9af186435f81b302d9530e4739258905b1254416546984560de27b2c387173134ae6958f649173110424a84e51172535ca3494c326aa536c2de54e58ad6323aa6cc2e306fd535e24a8d8108321854a4ec65d29b2302aa1bc007286d49f633a8671002d22e622084e5092a22e493e94698c3e4f0293ed4c326aa16f434293f49173213424a8d81105b1064a4e861488831d0c41684412992378c9138d7f10fe206445c94e5095e448c6bbc00716e5232e8538a48888320b40cf927d1196535c2a084e51b024b5ca6284d70e860cf43949407261251a4a7a881908ea35dc0dc8440a9eb501c827808528ce53c61708766a9c74e0c60554698a824c246c092d7067a5314416819f28d2206423a84710742464aa34c5411b024b5c2db904f29c61444a348766a9c73e7c3b480a128b1535e465927d105a538c83d850b08321d0c27294d710361d8ca79940729e216f2a79c1db236153c607280dd261201ac9f88084a9af20b4a71907b09ca142c3a1841924fa53a430b85bd0cea501c07280dd29ad53be1f383c8a9c720b4a7187e125be1f7ca73c017145151a61579468a9474bdc3b348cba4fa20b4a738d810b6e4b5ca62874309c21ca4a51808b119653bc3088763280e53c404280bb154604141dd54f1844a4e82a77d4eb010a059c30e94ed838602eaa75c2b30ed5232e4658acd106d528e46594a30fc24b7c3ef8017145d528e41b82df0662528c3b454e982ba059ca6bd4d700d5539e93e872909ae1394a73907b083216f4a74868110a153a630b818921aa1102a73c82d29c61f843ef8082a9c720b427294e5095e16f4a1e851129c5539620c8764a9c71d9c97b94e1055e4db2a70c06b057e036c043543d8c2a536c30d527d905a1f7493e8d8125ae1384a1e8b9aa4fb20b43ee819f184a138493e88af114208fc41b8685066e1d9c00b82bea4fb1d0c27084e5105a1f743b287670a1610642de94df112620dc185927ca9bf185c7a687f7016e535e8278084a98f4fd41bf52638696498a416d4d72992530427294dd096e01a420c861b00ce3db400d82c50e52531c3a1819f04b221440df867d299621e440c882ca9bb4d5402b94db837e4fd2a6ccb8517d62ff460487791ea234ac7b054d7a98e125439493cd181553562138b869ecb109c7b24d8997de30046068d8911ce3a92a69c4e509c21af2802cb8717ee40145ff4f6596fa3d945c054c18c2a530c20c529da3da1854a60929ca9a3150430a53cd970a109c9e654cf842a2dbaa63d4c71bc6532631e8d80a98f139427094c7033e2e6c45794c91d261faca66c337106d5326457884d0e86139c7dc88a1095e1fac3f4881b2986323c31f85b70c3a4d94a6494cb036611dc8d083b8a99700540b654c9a6124f5c6f58474a98f19cc45686bd298b18cc6c054c38c2a3d34a60c08d191d505e74a93cb8ff22ff2416c82d063d227e5c98ea5172d067e44f84a7033d0ed61da87c50f862fc21dacbf30f9e2fea0d3c3a306f5067e1da889f154e123c0d3819f0a82125439f87450e5a2114a0b861f084252bc9e554bd8ce215ca9e5d40128264e149e58c3f13f6518aa57c40310a621eaa0bc421188e01ac0b194170c39227e0d3889f0de63e6244fc89f033e15040d3873f076a135c25b92d709c21cb4a55843d086e10fca57489f834e1ce40cf8541034e1cfc1da861f092a12dc2db863d0e8a1cb4a5e8845113d52fe9c28a3b147a3a5450586e517ce2fa47b78be4a97b475c42c837a913f504c1de84212796262a0d3c89f094e069aa5cc671003152d618a830f05e5529630e818d0cb5069e1da889f154e12940d34aa7891e1daca018c1307a618740e28aa6834f067c27081a7113e123424783b50c3e12549bf94a5296e52e432b8dab296a10cc00c867d0ae552d662384030c6e52d2a5cc84d1b5552de4278daba7b62fac5fe8dab180552d6467887aa94b067c0d3861f092a4f02a3bc6e518b227bc51e8a19101230147528bfaa85b504c9ed942c834f227c25281a6a73b) (ReplayFast.packedGroup 6 0x230c36381e323be2fbc5c48c0d180e2d5c6578b70a3d35584a9980b90e8a2bf45cf95732a9e47a257ec41b095e02e42fc8d8b033e03940358afd07464c24461847105ce0de257ec0b9083617e46c580e52a6653148f684e110a63b0220dd5332ac202e439f87450e5a106c9fc841b017254cc39687450e7e139420c84e11b02558424a8afd11861b1c0f1957523bf498cab9956f23d12bf620d80b90e8a1cfcaa8441b817254cc39687450e7e12dc6c0956115fa125420c841b07463f048ef955ca477109ca0751df87c238fca099005076a21ac833ca3b146a384c8ef4fc197de30345fc8c0717662f8c364923a883701a420d9563041208d4101876b270a2e7c8028fc1283a109ca944afd817254cc39687450e7e139425b8067083213846c09561033e419c3a283a31186534ca1e861b15fa006c7b650679b02106425b806900ce106c1a49563046a080c100801b0ed6419ca6b86570ce20c7c899557597de2e246068bf9180e1b243c183532a8641647465573a4c62e1c5fb8c0516aa2dbca6a82470f8a307c1ca8e1aaae310b4731556f80e62dac5b38b3d1642091c3e283992adb109c70d8c1e9137226c523556b90b20df2ab4cdd116795546ab09550aacf50f49aa8c8f2acb02349fa4e3fa91a177c71f5563a87a0dfaab0c845017147a68f48b58995f1e0c657555f842a347aaaed43d06f5556e2c989c6aab32e44aabc623173954ce39c80b8a9eb22e45d4514fa9ea2f0a74dcc050c462f7245cc8b917ed09f61bf8379075203a205cc27d0de602e42728e9b09ae1c8c39e8735229e4ffc6018c0b17ea1f1431e8baf16a62e1431b8c470c3e12540078411119e54e4123842706a6307ca998a4925163a7470b839101e237ec2f18bc0a29f09f4a8e8e9b84fa1c8c13e87351d35429ea2c8b9a9d373a6c05c854104fa2fd46058c030f8a2e14379873d27fe2e6c9848427183e2924853839306f13a6e05c827d1d3612cc8a754ada93621b28a7c5410c3e1bcc24a865b109a30245d78bc11bf63a7451d948714e93a6e05c84e50a8209f43798495109a135c270873d0e6a18cc5d78bc10b26300c604863900d619cc30f8b9b11624a3c36281db229e3a6c984837f29f252b400a80e8aaa7384c74547638b262e2a05cc27d0ec602e4aa9887eaaab41b444355538e7a12c439a9123197e55465cf8b732a9f01cc5ad40b984fa1cd405c5005a8c63854802554d81f63f82aa5cfe91d1555262fd91ecaa8f2e5ca9dc7cf172902e605c87632a7609f2aa2d25916cd550e3378614aa831dcc404445f86fa117c1bf553f983e2dcaa9ed30924ad53ee7a894fb170154ee391873d181654e65c284272555477e6568c1f23bd54de5c1807316d554d65c0807316d154be9d7950aaa532e1c5bd862316e954960e181bb0c31416682c8bb2aa27543444354fb9bee2e0a05cc27d0e6a02e2849c7e125be539a05cc27d0e4602e2548c0e10b7902e605c85df8a222a4205cc19f04fa1bcc3b195250e7a2e6ca9488c7096253ec05c868f0bbe54bc00a948d0c2602eca99806b2a26034c0c783b9212554ce1579531865e0bcaa97d475145153ee046808b29f61ffc56884750372185aa94c7632a5219bc4285529aa4602e613e876310a212c4a9484d709ca1bcc30b85e301720104a3ad2f728e92a162888a84a0db41b45cc552d85d21072a92cb9b0ec6549413e552b9eea2e7aa94c08d29f61a0430b55279e9e1852a92c73d09624c249ff55238a2219c430a54758ece3774a3a87feaa032e2ca808b9caa43185c30d8683191d547e1e181a902a91d8e13e87632a3b51cc5cd551b977637cc5984f979f2e2ef2a8ccb33166245bc58f5517974a2edc5b18ce7165945f61e483c506020a9a58ec15d00d522665bb94f51c9d1d8e44c868504fa2c74425808b0de645f430b853502ce53a4042876326e92c76342808d16395456342808d22fa185c29a8c8f0fba53a244cc27d09662262a60c01502c253e4035549ba9162dca652c773172d298e6528a62920b062c4824899913219cca69943191622e6a726c3531485226613e819f092a2134a608c2509623934a1888931132184ca51876729360054a7c830b00d62e6c8ca80bb181203c432e8bdf17822ebc6598c5120a146560ca9194aa270364a2c5431984a12c430b94311122528c3b3951300d653e4a65551380ca058404382beaa233f4c57f5501972232cc5c654f5976e188c5d05431984a067c45087f3002a005ca184e4d9c9a1852a60c84d092a5304903549b8d06526aa6ec47108ea0eac6f554c18e6a09f2220c353132909f613e94c9088241ec0468c8f231f142c8c7543781fe333a355d0f917351106220827d29921aac257918fa7c22e6a05ac0b500811aaea6484192a021852220c27d2992530422086730ce219bc647861b287a1aac8c788508d5753743558878a31f12dc033806909ca139c398816d21aa006c43c887f117a1acc20a814307762a8a220c27d29925304220819f231e1394a6e84b70832019c034861b02da006c162943710a2195c0a693850cba19f4a65887910fe233c1f08467063e302c11e83b5110e29245238e13130a1c247688b7ea9c32c5459b5437912621e28c7c84b04fa532422084950e62213c43c887f119e302c2059436a0cf19d4a6b48b98c462f6213ec27d298a22e433a861709ca)) (q (ReplayFast.packedGroup 6 0x30046ea8c0c8477562420d80b91bc640b430d816320f608ec7ab9385033e12548bd83d71e262944158941100d619f433884af271e2faca67941714762ff45ef92c1175d4e2e5c98bfd1baa30228bdc3bd092a0f844c5958517f9378e146823b01723d5cac483bd0836067c24a95910e860ac41eb83e108060fdc5c9898b1baa2ff2146c23b2b12378c05c8f57033e45ec816861b20f6058c9c5828d10fd53862c98fe4851b02e40cf841b047656247ab8de322f640b430d816320f64e2c201806b095e0fec1e883e109ce139432b8747272e006c076865d0ce219bc00b824f26ca0c7c14693ef03ca53829c5c65d092a4e2c7b593a907c20f5c15882b700d6005c25795218cfa19c49034f6b947628d474a8cad1ed64e961da8886a2f7564415883d708064df26f1d17b0e8645ec05c8f570476106c0cf84e1274a378ca9081631d261fac15b83d72a2a107cabfc3312afd54563f588af29994e9605c819f2b220ac493693a4a2f702e4a90816302d23d5c00d95890476106c0cf84e509ce2134a8a865d0d0619cc00b82b707ae0f84acb840322f601ac0f484af01da53869b28b6d02862ebca708bc0ab2f54840b495150d06005c15b83d72b2b0f8424a959397fa3024ac2cdd517d5545624a86152b2213ec15883d707c2100c1fb9413173a52fea5f93a8a74b02e4a8a93a50d06224c2709584a74b1854ac88c8f05624e92ac4c0b91eae08ec0cf873d2b11564630a86170a6a563e0b1806aab131bcc2589589205a186c0b1806b05620f5c1fb8b9aab13185430b8c8f02c6023c035825b2b053d5e05c9455205a1c4a388d58700d508ee05c819f04763d5c8a18711057a005c0b483de8e2308ec39180b9033e1394ac487110e261d9c29a84190c260ad403585bd032a0f62ac4cc5d14511c4e9008a2884771ca439180b9033e08ec9aa816b10961c4cac4558d9bee1f0c7864713a6aa058c257806b05620f5c17687132b05562624a94550cba562211dc7230172106c24a84b7083201a4398920120f6185411d865d10965624ac5867d0ce24e5c903558ba822095400b558993d60084512910b144d561e201887eab070ac41035581876a38e29bdcc0726f62d5a72bc7731cae3c8a13dc27b063d533ea678b549d373a6c5d6557b940e1d52a69c2bd07bd106e05c819f0836534c2a085b725ae3c268eb8f092521534e27294d30e5a106c2de80b929a634cc0cf80dd01ca55ec42284af0e7e475c03592e315f955ee37984b510b24762a69c4e529a5558e1fa93d6aaa32e4ca6fc779172d534e20d80b9033e16f406e80e5095e475c035943b07ad106e05c819f083615046c091d70e720f640b594de8837139420d516186fe04ec1bc441b8172067c20d92011a661254ab184b709c2135c033806922c21cfc3a2872d29a655ec57e884d2aa155ee8ed957b07c20fd4abed38528262e4c3728c59147a4ea45ce557b87ae080c13e55798c462eaaaa8ca31142627ac0108a2d145628cc36487831d2e32caa69d2011a662114abb8afd23b64e1432b94bd22660adc1eb83e107ea2e7c1a483b5172a0c7c11e8709173a27ec66a93a8a2c302e40cf841b240234cc24a91610e52534c51491db109e481aa69d56322c21ca425b806900ce02e4699819f08364804abb95512af2534c1fa83d72af6021c160557b87ea0f5c90082032429534e398872906922324a698671145e005c12a82b70e220c7aabcd5431059554605c819f08364804abd5161aac602e469984e1033e106c90084952aa255e43a18a2923b656048b0861520f619f400b82b707ae0f841fa8b93172e2e746eacdd50ff145866998495240212dc51491db00d2019cabe921523b634ccac186150d1e15c40479160ab0b005ca088f87061a20daac1c08d011620048b05581aac6067c05c841b092a34cc90095512af228a48ed938509c2308ca8a884d0c2a4e3c1049580a71f2fac37493db175e4e3c6045581802e1faca08830d2aff224c41b5579aaa2558c05c8d33033e106c90084950e8e28a48ed94132afe195c903861520f6197433e938b22660adc127831f07ae0c841998c0b07c20ed4abc557f909a20b2aa8d563096e01a403380b91a6613840cf841b24021254aa88743278e55ecabe9215173555f69c28209046a080c1eb83e107ea2e4c5cf86e913da31646568a3d0c2a19744438b970f9e36d45fb557ba3b628a2aa8c0b9033e106cabb9563096e019c69984d709c2480424a87472aa22bf48ed82212826195ca5e9133056e093c1eb831f242a18541f08321181619741da938b2af33b645cc557782d219d430c55638e72558aa08d411002d48561fa8e4324294f1e33993c6aaeb1f747c055638172067c20d920129bd55868ed80892abb1d94a4687feaaa319cc30a54df8de612c48eb929107ae0f643fb943b856228a220dc5350832475c37983d707b24a440b587f7056a0ac4a1d40b9883654cca6480b929af214c43c441b81721cb405c873f08351a2e047868aa3d350f42de4afd810e02240429132883702e43a2956115fa54cc9fc80b9083647a42db92d7283b2164ab582ed06f5503e1c38b7ca3d3139420d85bd2ace106c25780b909ca16f4072806b01ba2bf4ab094df10923ca47a7904e95fb02e43968afc995f01cc5b24afd81721cfc05c841b0bf254cca629561092a13843a28afd23d2) (ReplayFast.packedGroup 6 0x15040cf80b925de0f641eb816b28754f2e97782b51dee08dc5115395a5ae1dac884c6112119288e19e92ef05e51a963528849144534de5a88bf3048e4e52695d2ef07b5288e3528845144531ae69b8dfa9447288c35280350c1e150430f819f092a34ac62386370c7a31ac345801f282a1d14396928b211a0b1c6ae83471d3735dc89182f304124e145c98b8b2ab62e326aec8b71af134ae51186a5006a19742a094151a561a2c74d84b70e8a1cb494593dc98d700d4307819f18d534aea0a8a230d4a00d4306865d0c3e1254a6288ab291a1cb46c49385274a30fc5234c6ba11a02e2511c73f0d4b3574635867f1a561a9432e8495144531ae01a8e9b0d4a357430f8495282a36aa352c96b0d491aa62018c6a8d4b3a6c6ae8d2b0cba125435286a9240e19fc511c4a722111aa601a85411d361a9432d81991aba183c0cf84950d5219fca0a83d929391aa601a8e9b1aba34ac30f84951812129c5f593db0e524f2a352cd5d006a187c24a86a5282a4f02352c0350a8218e403586a90d4a1a9c69588ab1aba187c0cf8495066220dc3df94150ce619d432e8c091b12221c5238cd5113e21b41f08a22a82b129c695540191ce48326aecd2b006a183424a8c13150a52343df940100323a6c6ae538f975e2f045c285930b52109c67b89c49f833c5c43d4d5d8d0a197430f8c0b110e292474e8d5c9d371294695c035033e02e42a0872f8c1e473a388c2b107bd00d601a848f0e22535c397861490c318048f6472f8e222114397938f0cba00d424785df0e22067c24a84a510c2129c3a2872d1f8250548028d2b27492186247801d092a129c27087450e5a186c4308e9aa82f0e8c1bc486191863db49d3818710c21b1aa00c67d0d020062455c6710cea0062397c035091e186c0b1907b271e177c388819f11561cbc3418019094e1254251872d00d655f415683e107ad22ae01a848f0c36058c83d8711033e1cbc34188ab00323bac3a292f3a82e007c11b94548e5f1cbc01a848f271e177c38892f32801515625193cea85355e45ed54018cba1d149eec495108e4f7439c9400a7bb12549d28a49148e3a547098cd528c6129ca09938527b94bce25280349dd70fd41d192148e5f00d4247907b0ce200642ef819f0e22211430d8163271e1cbc3a28845092a129c4238e9ba80227d65ca8b931eca2e72397c65d092a230ca0b8e9b0e5e0eb41998eeb13e93a6e9798e9aa42b0f5c18584709d37505c00f801d1d360fd490a83d705c208d274dd4170cba007c11b872d282e12544fa84a307c23a6aa0bc6f309564f3e9778e9b9d3601aa979c4a925e60ab403553c5866e11d29d3c9051ed94e3e39f8710a5e74bbc1eb4711806a123c38886149ed7466ca63482da5e61afa388c035091e0074388882d0c3641eca14482d806a123c2ef8f6b271e19fc253882ca73336a4593538f9ed61a0c2708035091e41ec00c9515173544263908c0a9ed700d4388848f0bbe129c24a949c944723143388475066e0062388c03509461c42390cbfd17d6300c3b891088e2300d4247861b02c61c4401a848f0bbe1c8433f84a7144620b6252882c944700d4247861b02c61c8483d86830032138425187eb2afe01aa390c035091e177c30d816320f6197424a87211ed6504c5119109173d288e511849502c61294a908019033e4ad4971c4a300d54ad615683d6a2132ff45f58c0322123d827b5c6f3095a12ac0358c0b0cba30245fe8baf18061dcc3e18e3b1736188c1fb8e9b29722f7a79dc3f71d370ab4a984721806a123c2ef87290e41378e5c68b8b144b445459247218e42129caca4a2389464bba509c01904b20c7a390c19f18160f5c14d84a7270a12546048bfd17ea2fac3fc87790f9e27b4502875484f70ab413d82f28bbf41ec2ef948d00311c4e5b58bbf175a3a6c6fa8b3484770ccc7ab4035847602e41de841b092a00d439083e10e26185430b94552b2213ec64783d1108e100c176873f011e4ad4a098745297e262a389c23b29ae08ec422823b0e4200d41f088470cba1254389873913eb4e146f183b5110e29245238e9519aa4ea49e749e1977a2c545994721806a08ec05c841b033e21fc390945525c65642390c845205a186c0b1907b0cba125439f872107ae0ac415b806b002e19f433888470e72504c9c28745095e4e9c7b58869271a3a6c9e289ed13ea32b465e93988e4340b4900865d144a1c843968afc8e43480451387210e76284c9de89e0806b08ec05c80351446317430a8617260e05a41e882ed108a1cfc28880b91e76562ca3a4f3b8a22021ca238766944708eca6b80350172551c9c7819f0172106c29a861308324bbc27285bd0863065486440358172067c43f80351e764c1a01ac713033e02e477b823b083656144259417142600845118a2d0e7227ac4e08035077a1d1421889e0ab0b1c4c0cf80b91dee08ec9c795852402211c57e538f8e7208ea389c73f047708ec05c819f271e1c4caa3853529d91c4e11d80b9033e3bdc9c780b9033e561438954edaa8e184ca6983df056a0aec0358195145253b4a1f5589aaba561630983d8aa8f186c1e8876aa82f1a140b58031287d4e3e11d80b9260e0ad430b81690c2a14440cf83d718ba0bb45148f9b1f0e005a8bdd547110d3d5e127831e847708ec05c887f051b0fec5cd423b851a1d0c11d4de397de))) (q (q (ReplayFast.packedGroup 6 0x527ca63d403038a4db2a5fd1db057a238c28585110ece089c03587ff02c6500ca69530b95c24c2c514549f950a5574289860d0a1653b4ac4530b82d64f6c62e861d2956500c285851100d64c2c00a4ae18a26124c3b2856f2ab9238e8ed82bd040e14443b3831b0ffd147e28f8c0a913f34d4444451f95c21cd41da83bd006a1bf4117889f0cba4e945248a471496384c5038e7317ea2d4c6018c0917fa0d1c84f87730da256343a98755100e0bdc2a5851f090a238a44fcae1006a1bf411482310e6a300c6048bfd0ee63024a4f8a2928ee527c514861f113e18444348493147652e625c94b79c260d1aa57d2d70b81527e0b5889f18b95276262849295c31cf45705479a85a1d4aa3bc6170c2a058c283806aa85b187c27d8614a7b705ac62e908d07b2187496b9125033214dc32d4ae18e6a51b401a8ae102d21bf452883de95c34f1401a873527b608cc0f78a51076a0ef41eb83e116262fd45a98c0318122ff479187730da228ec51a8ed91cae384c656832506460a941a393a51112255c57051a38b82468c2dc5415a24a4e2a9edca510cae01a41738227173651b4695816b1452284c60ecc1d01114f1601a86fca77f3354791538f87ee3c4cac1538b8d8613a4360441b94a2106c119538187424d42985c1c1032e02ea979d125260d457e3f0915ea24b18d4a4f51098bde4d8a857c5110fbe1d92833c4332789401631985b89f830fb48574e9b803605ac62e80dd113e18ec11892909c0b423496b4329920625841944dab8a1a0062609c069224924465a48e8b17b5227e30e853723ae20ae1ec83dd062a0b02352c2ed083d106e17683da868f2fd45768bfc858f0e8c551403584f61cb413d884b0069067e0b48910817300640b4861c806b09ec01a80b90c7a18dc0cf884f0c3e125460594e3271d067e01a80b90c7a311c13d861f092a0b1c20c939d0e5252da05cc27b006a187c163819f01720d1c60987290f7e30246058c0317d61e0c5c28869084e52421a3c84f0c3e129424a87291b55067e01a819f08364b5c884841b006a0b1c96b861f092a0d1c394827a88370b1c01a854104f61a9430f849508321ca47dc863900d60d1e9ce93c0858f1c8c13dc27b108a20ac13d8d5d0d4a4e2c01a8541083612dc42487450e7e106430e86370c86311c00f801d0c3e125444f816d011a022caae8347058e3a6a44fc03504f620aca578c4684f74e2c20d80350a8212dc4158c470c3e125413d884d113e36ac61982e310f636264548b9a913f12544528743001e362213dd38b0836106401a8541096e1a94415861d0c86007427284d70c3e125413d947902da023444f955d1b55227e9c5841b083200d42a084b70d4a20ac30e801d0c8609ec0b6808b09ae1394a3c8c470c3e227c61982e31f81227e25b801f092a4e1416393db292a003c891930b04124efa13dd38b0836106401a8541096e1a94415861d188e138426b819f08064e740b4889f0e8e195c2b98019065a09ea44fd38b0836106401a8541096e1a94415861d02d2311c20184e109ae067c44f887a9b134f6c61fcbf516a62fac7028b6c913f2064a0a83d6905720ac4228c3f271600d42a0841b10561d1439f84b7003a139427084190d4a187c24a8fb90c3a18e40b6808d0366557436288c31b1240141da9067113d30fe9c580350a82106c41587450e7e12dc270841909ae1a9430f819f092a3ee430e863902d201ac9ce86570ae600641568c3f11863bac9794c3f8cae504c9c28d89187e0ed45ca89fb14321c2411e831f064251dc4048be890574e2c20d80350a8212dc00e84e509c21064352861f092a3ee430e8639270220ac0b681b30d8a22b4a42482b833e00d42a0938b083612dc3528fb909ae4e04426863900d6106430e861f092a05a49ce8dab105622b400c87eb11414e0601a85412716106c25b86a51f7218e420c861d003a139427084d70c3e12549c0816d28f202340d986c5285a3c5caae542da70a50b44628b9aa703527401a85412716106c20c86a51f7218e4035939d0c3e125460493db270152769c5841b08321a947dc84e509c2135c2f1937d0c3a027c9b18b9aa8eb109c5cf53cfa2464582947c66d00d5106e20d84a72a6531365a28bbb177a1bce12393ec88371ce401a819f0836311c982819f006a106c623908d0c221bcc20d84e109ae00d462384030d4a15040cf8c4d07ae15cc15693ce88371bcc39a938b0d4a00d42a0819f092a139427084a70e7a213420d928f28ea196c0b191cea8eb18e4a0f806aa51f2e6c90392ef0c7201ac458928f07ae0ee4a31c2df08e11bce39c86f2a8472e945a4942317b54dee6008b7120b24deaa2ad1d704f94f3e2538e5d28a91bce01a8541033e1bcc035816303320f62379c7350d4a00d40cf84d709c2507c32b86f3221215ca379c19f006a129ca0f80650de61a942a08e5d17364f3ca2ac91102d21c4404253b18d7211d29cac24716854e2e9c58845272a129405c5395a71600d42a09463109218cca2a863d25ae16dc30f819f092a0ef47849395270a362461f8745148e4ec49d254638e724e2aa2ac73f271520ae3f488a1105615caa1dc24f29fd507e884939ca82b0ab4a0f53dd808a01042f1538b894a4f7401a863d09664b5c0cf849501724e54846816b14520ac41eb83e127154e5696b82b527294f76252803525ae) (ReplayFast.packedGroup 6 0xd449059138a127163cad992ef111637be21095b49b3723142c7866f0bd656647a986c50fc2076c9b6482d806a1974416800729c62e14a4e8f5317363fa49ed8a291933476c77b850b25dd20b632e8b6d1812163cad98b9b118a56e4a0a87bf0fbe1f84416936d170a076c1f384272716187ca49482d9fd24f2a0cfcc09043a00d45f58bf50d922d4c5898ad3151e200c0cf8c111c4a2cdc5ef882d170a32645cd8d9b17823d445248a47149a3a547098cd513d2430cade894f1ec6401402d8c3d137237ba7b1c7d5097a1c1a6f7cc170afa37ba6cdd3bf26121794a4e87270b7e4b5c06e833d27e228a264cce250cba538c2f2949d0e4e16fc96b80dd27ba0acc112904f040e1f8412d482da77e475cadf8b9b1fd214443ef882d2889067e604821d006a2fac5fa86c916a62ebc5cd819f29662e1464c86c91006366c3ea8d2d1e2f47fc5244d9b97be531c36495dd0c462c4c5478f17148e293466a89e9129e016c4dc8d9a9e2f1b245ef95dd0c462c4c5698a8f110e222c3eb95c3147628fc74a89e92b95366e5ef857d0d2d32665fa821d17d62d4c6048baf0d922e6c0cf8bdf298e00d4a598b852bba188c5898ad3151e1974a7186610cca199ca4e8f53084e0f1c285861d19321d9478b90930f7e206c6c981b31b3532667b181bd26d90f1e36483c70fae3264ade43c7982e241c4d283c6a98f430c3c795da878f255c3a48c3d02e6253c1f5865b147628d430b8e1313060534ad782a7078d52ce1fa94c725c256fc61083d70a1652cc0b482bb215e0062970cbdf175e30245898a8f100610847f4888b0a221f7c87591db288a1da45e08c1325c2338aa63c65d29c652747a98fe92b7e308428594b29fd310cc21a936c9ea71f7c2c284c91ea5067e2c7819f118a2e147f486750ce24db43f094cc9fd3163cad995b90f7e3fa46e8419f8b1e56ccadf819f0ce2531aa59d1db296557763c695ad2bb7239c6e1419fa3ae576c62e92130c2a28a428882bd22be067c1ee55dba24a0ad4619920f07ba28a430891daabb34b5c98353f185664fc2a4ec513293951b60b1946cabaf4b5ca5780e527c557564458421277e574e97795b4ab9b00d471253bf8f2e142c2c584af0c76151a1adc35b199d20b696b82b52b9a1da240cc5f70c6633148dc882d2a46484c4108819118a061c0d98035277e0794a5185bb01ae0112ae8c00716f942e600a90b8ab9f153438355cd8c220f72ae5c69b0d2e069448189b50afa127429586e4ab93448c43f55c78e06173aae2cd2d1fb6222aae1c94f1fb557064da857c91bf18b446f55bfa3ae56d61ec83d702c656d2ad9c797006a56caadec2450fae48caaddc5310dc956e62c788c5282a56de3cc823ea82b01ac0f09414ab6b0ad403555b38f2e142c31a8546ab63311c983521f8a16151a905c3ef243d4016313920a9c4b17dc802427b892a389413d524f85c2493aad7c00b048212fc38555ad893a1e3437245558aaa4612700c887148e281c66a8a491d2a49bc90687f91b6a31dc29682d9030a154c7009184ab5715642e38487097d4a762fb8633253a16e2ad4c8c52b4f078c6b755a587f62202ad1c1b3030e0792ad0c58f0bd61af2acfc5c10bfe434aaced0530eb5566e31991b8ab3323142c785eb0cde08fc89286bca0131f548045597842a4832a16ca0719aa3a94a168c76a77f33142c785f70c6646e441688210366061c01a81e509e204cc2dd43bf948e0efc9df5595898a011298bc069262d54e628593e0843b0874605518f81ba170269bd5952b2d087669b94bf043a54e43cd86fd2b32088c11692ad188e463aacccb85173643e4003840b2b2f08c462390c0ab2b0bb43cd82292246142c956557f988e21faa9cd57f043a1cf4a9c5591983e2e0aac4c6750c2d087639e821ca55713ec3a9421d9a6e087466f81632afe1e6c1da87af0ede4aaaac2ca0b14954aae5fa8bfd0da22d4c60192ab278610845cd89fb1a56281c93c557f92d634de69b8c0aaafb18b431588f6aaf319bcaadc5eb0bc554c630e818d226134de39e8bf50e6a300c3e28d37170a307c5248e17084e54e45a980731736091c5b68fa107260e6459b94bf2a6654c26e7c22f1b9e1bf2a99c6f10f3a474aa98c6fd2a6208c41148511255954c637e955d0462142c9a855218da61c1a2a7c54f0ab2286c7098aec943f28bc9a88a1ea95f0394a574e83930e29241e1888905363a0a651c0bf194553fe1f3834d078544be36a912ea9db19ac44754d78a3a01aaa5fc6ef04f5527e1f38d929a6f087469b913102c605cc3cf879d0e6a1dbc39e8a8f15a62c4c5fa8c03181630245a987c5173651b430f912510d238ec5ef8a3d0cce39cc871905aa8db4bbc30d876107b950fe1da88889a6f1cd410e8b9b0e7a302ca36941f0f7214e42a286150cba34dc9d28a491c262fd45fe93c316a5507e1fb9312a32f4b5c30b438f848e0e3a28fd43f18b9106e00b82c0843b00d428f821d0dfa284c20d919715c24c2c62390c1080a01ac28592012ac14c2e17694ab283e43028cbc737103229443b3441ba32e21e210ec73d0a3e00d437e8a130e6a195c528821d272e311c176822720fe483c467841b1451087631b821d10f1106e528823305da483c60e841b086a10cc00c4a139a6608c4623441b84660b9c528841b02d2284a28fc0350e6a147ca5f930b150a)) (q (ReplayFast.packedGroup 6 0x5846524888cac1f2e6caf88dc716da2fd436485ed1c2a1dbc10e819f0e8e41049c18c030f8a0134aff88869c2b2f0410e819f0e8e57c4820938317ea300c3e2804d006a38542ff8baf0b263f8c5c2939726530fec623833915c24ca270acbc127062fd460187c51c2a16e45d78593272e2e147f1cfc71fc538565e0938318061f145ef861f0c7a19046238baf0b2639ec25c84f10aea3f0c2c891750aca27943b48fc7056a2e122f6c21d033e1d1caf88b9b20820eac02685f30bda08740cf85f317ea1d1caf88b9b20820eac0268dc7006a583ca4e85f318061f141d5804d0c7a19046238cbf067238049948a29170a041c0a38d0519c6164427884b9183e385468d45ed8f42309c32181dd02960524070818919c617b2b07c87f07f632fc207850b0c3650f486a8146ac1b12ec63445ed8b22186c30b84190bd9582e43f95f0ac1305ac04450418756013431b88bd03c618149c590410cea47bab03ce131b9558162ff85b8ac07190443c55ff9492292c74a8e131ce657fab00c0e11b1557fe40385751a131b243e2827b1a11390636487c5190627b44f78c8914321c1c7208806abf7309c43f432d8f46024419692bf0ed615ac3ff4dc7abe208740cf874717ea300c36487c51736102c1cf95f910fe371c1cf95fb081621fc3b782090dce27b4656840b10fe1e8c61387a11e8e57f660f8b849b8f3b3c1bc876f17ea1b24104822b0dce01ac4f68539195a371c9d255fb88160de27a3c1631e8e15f2afcc39f081651a462355f78a06141c268503590fe40d406f8c26abeb164427852a7a54e46eaaf9c22b00d557c610e819f26f957be54a95d88dd30d8c374534d870e2f729a3d34723da4d349eb5337849e4cdaabcca1d051d47060c7819106f5136e2f5938b0d7a136cabc91c10c2d57b631a85890d7957ae5d68387176157a65df83871785579e05580d0abcb22ec440847903ba34828f6c5ff23d9578e3cb88ca833f067c60555e1846a080c41055dfa3fa4cc451382bb241d576e0b1861b0ad25752824c1c5209157567f483d8ab9b0d2c3648215072a3a2cae1d01b13f556e618a83d8ab670d34510527b866e1f8493d481b90360cdc19e936d00d6140c2b953539972358a6cac63d1b2a489c43c8d211bfe062c9a946ad8d5a078c97c55af940a27b2955ca052555349e00c8d26ab334bbc2198474a03727bc683901b1329554e00d80e8a99b0e7c115828ea9672554829549396f60d345b1546d934e56aaa22c20f22f94fc619f839f118a4c24238419f8e86067a9e6c77d11ce26629e5d42d25094da612592329b7716c42d480cd1b750f1e3cc83c6a6530ad49078e0114514b861fe9468a16b1e3c85a529d90d24964a945289933223da8fed0af23fa005a8ffc01f265147f63f094a2a27323146645093a34e17027a9cb7b1c9e2d8a700c21f05660bca61fc3ab03c611e2534c5131529232e28591da90474f6c9448014904315f4285876a9033462403545bb82c618722bed36900d50f1e1fe833b056a08ac17941ada24621f20cfc96b033e20845a9821d17d62fd46048a69170a0f1c2dd865d035a566c0038c3f092a4f321e3ca69170a302410e819f1022208c410876f16a62fac5fa8b13151e200c3cc8f3f0f2e05cc1e38b9b11962f7c0038819039215f4aeb8bae8afb1b246e186232bba531c51a8a3f187a32b44f489b70d3a34b42be48cb970a2e6c5a98bf5224a07848d88605166e20645b683e723f920665c2840908f211d41c9842111963d421e3c173170a2d4c32e83c72bae206400343c78cba2e1460486c916262b4c5478baf1c022f7c33086650cce5774a638fdb078d380632e95b9173529a6604821d16a62fac534819f10061e6479f87971c024b5c7a94e01843a2fd45f58b53181238040b9876f0d922c4c5698a8f175e424c5ef8dc30c465774a638a3b146a28fc61e8e13195a27a44db95bd1a5a44e2849d1251ea751b45cd4e0182c605cc3b786c916262b4c547865d232e2ebc9798bdf0cca199c6e195dd298e28ec61e8e132b7a305a0cfc96b16a608745f58c09033e29a261fc65d17fa4a74a7187270c3e3a94aa98a3a94d316ec32e8bf517fa1f3ca16882d93f63a2a2ddcbf517fa1f3c5898a8f1c02221c70a8346835b2ebc10e8beb18122d4c5478ad316262fd45fe87790d923a2c4fd89ef19aa2a043fc95ad1d4a126c3168a44833f302410e803516a62fac0cf8b6d042a06b44168b9b14d22e1400383e7069a17dc31990930b76292405e896d06e129a65cd821d033e2d4c5f58b6d035a20b42cf8c0917ea1b245898a8f2b9a2f7caea8a49148e3a5466a8c3f21863cdc534805b133e127c2408d9b869626ea616d36d02d242348cb482da77e00d432e8819000e538c5c28f5317364bbc7f48ef7279506b60cf8b6d1812087401a8beb17ea1b245a98b1315a62a3c4018baf105a2e6c6cd8bdf000e188caee94c7170a4b848ff8e9d1ab6384cade8c9927962f042c990eb20ee173c82b8c2d111606b466753cba93a28a40b593db19c60f7c34082bb002947fe4f38a3b14923cdc696888700b630f43eb89b92273305c2be81a50d39366e0cf821d17ea20b45cd8baf18122fac3648b531b362f042c9909314923a5486195ad2271424e4459093084e2e1289ccb6d17d62fd43648b1315a62a3c5248a471d2a30b44dd8cd5187e) (ReplayFast.packedGroup 6 0x36d443483e10c3e584a639c9f9115e1fac19b8aab27c63cfca7c9574906f1b24450961b0fba58644fd481b8e8630245f58b9b13f210ec21c936d115e3a4ca57961f17fa1de45c28bf50d922d4c1238eab16da206c25c84d70e164b9c4fd481ba6da16144fc88af2c3e1fa47498573103636ac28188370f7631cc17793a128ce0222755c35307ce3aaab0fcf3f215d5866b0c8bfcac3b06f4926561b91421efc38482470e862d4ab0cd42d0f7e2282b09c9f9115e10e419b93e308e211d47c581350b814b9e66a8ea50c3e50b43df8c8b2499379600b801913d526a69738c470f5a100c6f245579d4a1fe46da8779241a00ac29683e1030a0b641eb88f7053626a43aa85570eb138163078e04a85350a45ff560f8b363192b05c6730d5557fea6580191bcd375e2c98dd6abfb19cc31c95f183c21b0a9f1d19527c61702aebc3ab08ed52be31f94aea9bb10f47cd8086a96f522c43554af8c2e05747a6cf4d24995276a8a84e90b71493630b93f50b81177e28985dea0431a5c7a94dc780ca52ba66cd5d700d5322e21d86851141041e083804094a7164c5c649f98026302a390c0e124990be64ff8e730f9248cc17c88088d2b342c82845ed8f9220148108c1689db09244874347818a33a210ec63d10fa21e420091230a8614e40cfd43d0b81004e10e8beb2be208740cf874704be371c2f68bf518062db459b87c50d2a2ff43b884ed13f2004c6458baf19b24e0c3908ef9092a291c2e08a0721a62be427d861a80272f7c5fe877117ea1f145698a8f04be187c31e8c47175e0b245cd80cb14a6199433080130b2a165ca4e8a491d2a384c6418347041e3ece7d984bea93b311c17282eb10e621dc444842129ba0f6cafe49f98d2a17b46e395f10c6e583c0cf8c030d2a2ff43b88bf50f8a371c5b6821d0e8e097c5d789f90e4239d477c958d093a29245238a4b05f23a545038e730efa2be440383270a9641d68c289b112cd27e6af88b9b117a1974355c637088913b60cf8c030d2a2ff43b885ed166e371c5b68bf52be208743a3825f006a1aac5ef8b9b13f2322c5d7887f19b216e443c8463270613b46cf4c8b97be1dc45898ad3151e322c73a8ef92b1a292417c8e951d3a1df47d8832720ea258a645cbdf0ee21f145898ad3151e197430a84fb15f228245058a071d2a3a747098a4b1432320c3be8d131112201c107830520ea2b924fccbfd17ea2b4c547825f0c3e18f43208c47175e32fc16483390196294c33089f894a71dc473a8ef92b1a292417c83271d2a3a744b08fb1201e32ea4fccbfd0ee22fd43648b13151e1994333801313f21b9c4f68c8925ba344a4fcc59517fa2fd43e28ad3151e082410782f320e60a6c4d18c79097e52dc504401397fa1dc45fa87c50d922c4c5698a8f186a16ac24d89c5195a32245108889068e344c1a7835100251aae5fe877117ea1f143648ad3151e18dc7128baf173622f44408cbf07f616242a38b8509f60d3457c8a091416281c74a89bb20aa292c50c8c830b2e43dc4438889100e083c46a8ae48d2b2fd40cf8c030f8a1b242f68b371b8e2db45898ad3151e57c43558bdf19161dbc61387a302e6190c5cd805d0d2a2ebc5298b8519b24e0c5e08fe3110e166c2cc8a4914963a547398c83207227e266cc7c50bca1c9c2de84e721a657fc66c861694a7190caed93068d2b05cc3b787c50d922c4c5698a53170a1a542ca859722b227b465688870cba484ca4e51598d924562a4ecb1315a62a3c32e86650cce185430b851102ba05849b68a2905ea07bc60c4695869a3f8c7e38a211432271440386951975294e06581730ede1b245898ad3151e058c983865d14a62f042c98c351be6584c4e94a5399c6186c7f48a52a653309c3218c4510f9322e35595f1033e00d45cd8c8b0c7a17049cb93e10a1650f28accc8319d21b92645cc8b173657c40cf960b197e142c71f4c8b8bda2cdc3558baf173600d45fa819f18061f143648dc716da57c410e87470c82311c8ac9329197e0ce45c28e012c320d3430f8b1315a6527451480a3072e307c5248a4712da406c645821119d145662f68b37175e00d45fa819f18061f146e38b6d2be208743a3861f17364ca48ac8b84ac334e0c5e096178b263f8a8acc34d01960e5c60f8a491d3a25b48ac46ab8d5657c2b07c5f71b163894a5cd0d326a941067e185910aca1d9270ac2b5241d342632092eb10f517b6af8821d033e1d1c0268b9b075641045fa8c030f8a17b45fe87711b3e1974a7185f31c2a57fc7588c1f08422e141fd91cb0c2a13ec7e18af914123a547098d08a397311c439833908e1367e3b893a51cea5634524823d0642367a70ace15006a067c60185ed17fa1dc45fa87c5043a1d1caf88b9b208201342f995ff1df2197430a84fb1f862be427894b9141138560cf8c030bda2ff43b88bf5043a1d1caf88b9b20820eac0268641188e32fc19c8e1527064e9473a8a49047a367e74a8d9f051d385601a8771009a17cc720820905e60a3c102c313040a09722f6cbf5033e300c3e286c91b8e2db45898ad3151e08743a395f1173641045ef85ed27062f0470a876f184e05cc32181dd2c1e17fc5d785931cf63f8c25d84bd170a472c05e8c352c26274c4fd90512c2b31a46895613893a0d2c36485931fc627bc641821719d2238407f80b3125e41dc0ab8d5b0352)))) (q (q (q (ReplayFast.packedGroup 6 0xd6e5fa80e713f21d1c5cd835b27822fac0738c0306b62ff43b88b8517360da43df8bf50d921d1c12f89f9115240a44268baf17820d4c2c98a21137638a449d8e8d13da285c50484bd05f2127464188091ede0b4c83a435b973627e4b158b9b13f20da43f887f326da06743df8bf517d61b240738747170a300c5898a8f18121e0c1ad92130c2e18540b3815d0a161d74514884d00d607bc5e0833906a638041f0886b147628f47098c7313750d6e5f580e7180630243c18b8506d227e43f887f326da06745cd87bf17ea1b243a38b13151e187c4348a3b147a384ca478b6d293a2ebc4268bc127260be4383835906b552765fa80e718061e0c30f886914763a5467e82090c7654f2a47c0e718061e0c4348bf514763a5467e89f9033a0d34107884d0f0621a451d8e13147a2fd43648b13151e2f048fb8c7385f21c1c2cd8cce88ab484ca7b861686d32fd45f586c901ce1d1c5c28c0313f211545fe87711736523c4549029109a22845d78bc108420d4c2c984452c6e288430f8b6d18e627b44e28c8306d237c2a47cbf5278330245f58c0317fa1dc43e08b8504be50b450c880906424f0430f86170c2a13ec63b8a0914163a5451e8cfd26763c8c104839f07c20e049fa843b036611ba9e0cc0317fa1f045f587711012201c60493c11cbe149c51d8a3d1d2a282c67e8f6f18f20b4cb1c4347819a0d1a22ac9f908aa58ac5cd5485a9d257bc9b64cd986a648aa240c43908764db222acbeb01ce300c6048783170a2fd4364874713f2120430b86150a160d4c5cd884d178252145b68cd9175e48ac5ef88b11142322c22a4cd9a6120e7c7a68cd9087606cca4a522b8c4648aaa42cbeb01ce300c6048783170a2fd4364874724b228ec74a939304f652745d7448197d6039c6018c090f062e143a38bf50c3e21a4a428a3b1d2a33f4104848117360e7c627948e890330245f58bf501ce300c3c1861f10d228ec24a86c913f22db41a684811c4a2ebc4269393a09a2f02240cc0917d62fd40738c030f06187c4348a3b1d2a33f45b6820f042e0d3451e8e730d921d1c12f8ad3151e27e45ef82f9137612044268bc12726166c46c800d12ca267c193849f0af2203ab1fcc4710e658f611886fcac7717046e38cdf19e333c443f56398a960a8483ad075064d58de454839f26051436046801d0a1a05b430e5635a182185c1769633831601aab18c4152c5f062c30b562d8c6e229c222559fab3e16e2b15c8a91f9d56ee29695baa89f2d943648b66a0df040460b44558c2e4e2c9fa844f08aa0dea69ec34d19aa2614a27906f1a7958a65bf8b8317021dcc7b747fb811a022c3fd4d51811a3542b0dd1310eba18e4b0d56278dfa0284118876b0a165052b12c7f10a22564c8928614ac471e246174f5f8fe23d7ab10d12502a21852b0dc15d0c31586636984a08c17182c97c5531a426304ca98561391322d7aa98c513242654c48ff55fd845a40f285dc6d30daa235466790bb0b9d2a7e90f8a9f249957bea5194c1010d373e1cf8dcea9e321344fc4f6f8da23dba54fd21f2132185c27484dd153d487e31f92d7226253c481e4a9f82ba44c454f921f29d1564e2888a94a8f351e443455758a222ad2a57c1b70382052289ec015002e44f44f55435873e50d2920cbf317ca53d49204441a7d21102627c50b189d527630a850b0c2e484c7a685c10b7253a43fb85ff05de54f48695495867211ba6ebcb871762375c5e1546797622f0c6ce8b6e81cf1cd407348a5914a36529f1c7eb087222829ccc43f27b6021299ac1b3030e532a973c6d1172d46fe29b861ca30f2dd49ca8fa09f6f2ea49ca93989353185c2e081bd27e9206e3b380a10df9039e4fc881b1352039a41bcc470f5a46fa073c81b17ea2fac3648b1313f2302441b865d0cfe19cc74982f5087a3edc5fe8b9b115e0cdc2ab91871c0a4f8c07383f52ac64cd2073c9f9106e3a4c5cd8337115e2fd45f58c090cba19fc33982f510363edc5fe8b130d9210f42ab91871c0a4f8c973941f0f76150c29c85c10b7248040738137027611da973c9f9103620dc749843d17362fd45f58c090cba19fc33982f51f6e2ff458986c90aae461c70280352939461e4f289d30ef22f7c5e086c916262a3c5d785930c464b0482885cf0d3647dc51d80af03423a543a18ccf241a08345a94fb7a2be3cfc0b18030906f302440d8beb17ea27e45cd88af086e20da2abc9ef19aa281c2ab496b8a2257ba40dc96b103531ce5fa86c917822ebc2c98b8506a626544fd89d312ee2c4c5698a8f292a327c7db481b970a2fd45f586c913f230245cd88af109a2f0440d8baf0b2631cc41b865d1d260bd41a98673175e164c4ca89d31376279c5698bdf0c46290c0bf84bd0d3641446f981a1160931ce4578b85181210ec21c936d1d260d4c3f489bb144228ec4f68c730b0e57f4b0f8bfd0ef23a9490692590c3e08245b6861727ea461a639cc09137628ec5d78bdf0c464b048fb8bfd0ede3d7a40dc9f9173622bc6048beb17ea206c41b8673170a27e45cd8bf517d63024457884d1782206c41b8e9306a60cdc32e86c918e62ff43bc92e712ee27ec3a18b53048e3aac3858b6d28ce0f8423893d70726495459b546797ea091c5fe8c0917d61b24ac98db5092a28ec60889bb166e0e6455c52e797d61de44fc8e9317ea1b244f78cd504f6) (ReplayFast.packedGroup 6 0x8da270d26316b255bc5b84237a91e214c0988745046e138442293f889c318cc71284e1229633140d98f4c846f04c442281310e8a08da26dd573281d08de26d95f50262523c429955f1186180caf6941500ca08dc6c08419006a007430e82eb21c9533e5c38a9315ae2c5c6028bed17622d546068bc3299e519c1a686c90b263f1c4218a2113f6291c4b989ed2b7a3d8c84490e91fb623dc447866b1205136e429948f0262557c9fc88c309b64e2c0f19537170e2fb45d88b5517862dbca3386c90b26091c7e389fb246554dea0795372ae7477c5f78b5716e22b161ca8ac4aabf54dca29940f195e2e7aa9bd537180d08de09882370e8a214ca47813128cb2124a324caf870e32ba11bc1310e8a08daa75c31904b9519e60287c5181948265f487c517dd024650e82af01224822872c2f121c9518ea338b38a5f315143de423790a6523c09882370726518c1d792f8991b08540658c8ca8d71e0c75552f9a91e214c30f92f8a1cb2af4872816ca5f3477c97c8b70a88f2ecc5e2801116754be68ef8c0d17122fbcaaf8b569c832fb460694cf1c8108dea47885302624fe4892946311864be411b8a1d05de0b9c176876729d611c42b5831d288d518e5cf95372ae60e1c5c952f98c724494098948f11862124b2092f928d62b8417582f108e14be609888c30c6a4494a47860315fa518c28884d125f2590c17582f108f1590e4619643065e500c23b52f983c61ae497c56439186511c56891330ece076c1718478a8c7187455a816728c60bac1788471063a1122a31d55d0ed650ac1719462ac830acc103825b061a0c6c18c8c4308e157d6429948f27f1502e39c813090a704c439c8852a58f08c496386fc90a704c43a28131108a214a91dc045011257d2429d23b0262523c2fe96370f6600d46e3962b182216e431d92d728160e8c984885306f20b9c2388479036e079aa05cb9f17260ed45ce8387281558e61da87c1180158dea4781312c6e00d425787bd05de21648e95637a91e4f5409885fd2c5630442dc85bf009e18ec96b80dd10b258dc1bc91d305c64104570876b09e21444268563785de08945708afcac5718ccb13c5f90b71502e5fd8b5128165642a7bd30929e34704239523b82621ce491d549d822202ea91dd23b27ab2124098523b8262527491d8bb1178621142c9948f180a2e1c098874516aa4f54a478131294a2e7291dd48f026253dcb12940f29e22fbc3a2923aac4b211409854f1a91e53dca4e813129e2379e30188c3074657b4a0a930900ca50741bc82e708e211e4a1581e303b603a49fa801d1bcd53dea4e813129ee2114a478131294a2e4ab01c387173d57f628595ef8c6a1852a7bc131108a04c4a4e948f294a53c2a07d40f171153c67b28b9ea94b180c46183a32bda50549848379044a0b8417782e718661d9c3b5847108f22bf418e851103b60052a4ec1310e8a52729ead3d517fd5276a4e8bed291e04c45aa88450d92301460693b30f8a3c5c4434de5802a379266cccd917dd5276a4e8131294a21145c454a5a93a04c4a52884517dd5296a47949d0262211466cc6c9180e2ecc5e28be30f063362a4ed48f284a503ea078b829dff3bfc6ed5425a84a29fc5f48ba717ae4e349c88bb90f8a164c7a88e3b1b262924526878b07d6356c4f48df30d29509644195e92bd60e1c5458b0f17ba4eaca12548f8e7e04c2a42c201008550968758f5091cf4b044738f60a7932dd45d58ba716862d743bc8eaaa783109c5ba52c3978a1f3c5de5295a52a2dc285dd3c917dd41d65d587cf1765329e17382ed08e931ce1a986c90b2624ec4218e8d13fe127424d87070e123c0c25e824b18d2030c60b47fb8c7a1112305c7af2c0510963fd8c8a86b70e545b6413186b61cf40738131084a0d6ca5f89f9109a182a618ca091c264f0a305cb5318062ff45fa8b85178230c45e08b5317fa2fd43058b849863091c9e1835313f6280c66a897f2676304454fcb37142f03ec448c3990719182ea128bae884b0d6ca8e89f886d308b4179413186b627e4a8e835b297e27e40989213184a185c30a850b084a1fcc9b6816702ba0da2212c60b13f204c430a850b0c2e30949098b9b18120d6ca5f884d290a2f043789131153e05740b08baf26da0bd421c88a111622f7c7b586230849182e4fc81310c2a142c30b8c2524262e6c1ad94bf0c161fcc9b6815d2bfa01aa305c50b290a44c43b0815d02c24db45148439047504c65cd8c0906b652fc5c280e713f2187c09887f10fe64db450b8b53109a182c458961b2c4e1bf45b68209072a347a305cb8518121fc43f9936d08762d4c6398baf0f7e187c6018bdf200e304ca98916d09a2182c0eb8c310742224423b4c3197822e145fa8b1315a62a3c5b68a75069a28ec51e8e9d1c264e4c7398dfb20ae37c484f86d321c6407c6184c738c3e4b5c81e820905da0b9c1188b6d1a3e0e4c1cd846f03ae2cda098cb9b06b652fc07389f9189e487c50b94f118e6329c9b68ad10876322c45890070cb654c40cc8193031a134423781c70c1604bc09884f0994f2f0490f8baf189e187c17a8439114222c45ef90070cb654c40cc819709a2182c9618425970a0d4c2c98b5318122fd45898ad3151e2db453a83e7072a28ec8258ca71ab626ec0628425217531ce28896252949285e39e835a86d328a403582272079)) (q (ReplayFast.packedGroup 6 0x2e72a0ad01717894b9e2c98e9d1ab6384c4dd8df10ba61b4c36a80a518d2235438687c9182d477ea4680a10ed53ffe5b988450262136c5c58b911d3f188c5c68b9f0b26485c66d4dd797162e443118dd72c6e1e4c41e86f7092a35ba6ebc62325ce58da6b7ce9f295924ce97389ba89b7212426d8bf7126604c46b7884511862fb43648b8724d2180c431839307460eb46eb8b6f299e2d544b48ffe9adf136c5ce4caf917e180c4318d6f2469136e4249415126604c4a5284db17ca2df45f488c30c0621144318bef07460eb465744dba82a136c5bf8845281d136e26d8933282a477ca524fed9186181c7f650e186a60f9c1cb90e0a3bf230c0988603108a218c5fc83a3075a0ebc8ef44db8d9224cca5288c3282a04c4301886307260e8c1d683af24c62114a9a84e11086136c4b98ab116a15296a528b92abd7238447f892f12ba385c1a98ed113760f0c05681fd04964a0aa97c6b72a5e13e2a9bc6150c2e10649b28603009a3bd435d84f8a94b52945ca5535a7d20e1c82c54a5a82a2e644229602a84b106427784910ace1342a0ac933117e49a44248933282a509409894a51adf22fc2c78d6f0d7a04f4893952f89ee1234a6254a58262211491ac8bf0b1e1b1435e8193224a0794046808b246a524e41d88390f322002a12c6031265505649988bf026225c29a6c6c912ee25ec70b899513fe29242cc859b1ec6345c7658c64a4830e5c5924933908a24ca826d04d149140ae5f08bd717b24d345f14933a05624cc5fb9241146a32b4a0a4fb597f22a0c5dd93af0b2648ac2e784971f695056424952f17f148de6068bc32766585a815c933109240ac5c38bb117da30345e193b328ce1b242c991899fae221a815c933281e3d4ea128cd89bfb57ac5d349339bfa24cc5c84e359f8e291a6fec933172a212449988032c8124ce8c4964312660e4c1d683af291e37f45f08bd716f62f8c5b18b4927ca2ac421392369bfb2124a0a94a50c4654da499d1892c8623040988863109237f45f08a7b157e2bfc5eb8ba516f62f645f18b63176e524c1f386c90b263f1c4dd8a211246274c51d89c512d23d4c316862b0c122cb4a8b80cb243636641b88b490412085c674833f053230f407a80471266074408d4dfda312212409888c12c8640ac5bf8bf717522fe45f294f516ce523c5dd93af069a164c19f86dd1c6a291c6fe502b8262230443191892c86185c30a9263029a54d48a786091bd640ac5498ad7162e2ec45f68c0d27662dbc59c94d50d923d9e1cb8f66a057188c8158b5caa6b230443195350c120cfc6f58d7508f211dc0c581bd083a02041768290a05754a41a6862307ce2ecca0a833f08ee10848155643918204c41d188630c2e1854b2396452c85591e074837b2c8b4c2428585390b16140c418883b06222002074c0b7031203a2b21c37b026e4fd40de8472a31346244608b9517222124b214c639082318c1bd5643900646244609640ac6f2d6c1a68b9d295a28ec52989ba991b1b246465189a312200c4248b9116e658dc5ca564196e658de5c58b9d173e109c5c68d11172629ac57790eaa313187c8c4839307460eb41d788492a6d58965eb8ba517c62d8c5a495cd17b546260989189067e57d6aaf95f50cb5557e2a2955ea31304c4424861f2a6a04c48c4885d0cb6151429b853d0c3a20c441d8311100202349fa816d00360b1a8c4c13123120cfc1d695732beb06640c98478aae73cfc32d955f8a7a20ea8c4c8490262462430f953507260ebca9bd263282a001c9ef8b59287232dc59154a5981a52945e1553590c618249319415000e4f7c59f8b592872404459154a5a9aa498c5498ad7162e2fb45aa93b316de1b241ca8f66a82b001c5ba51898262304c1d1884910c63ee4304804f10ba3cfc32d961f23fe162c766c4d109e521762049188846f2ec45ba8d93176504c609882371b663b3431e885d0b7a185c2dc8189006a309cab34db3826221146d9538b8c82311c89182ef10f536ce09887391b653d3683f860b224536ce09882371b663d3445a86371bda21e417893d5082a06449c553d59bda18dc65f8c6d0c294a0623c942b036e02027a6d3d502621d146d9823702621cfc7a69415291e4a049528de69e9b3d345f9548f800e2dfaa0ac80316fa2d949d1c07317dd4a069408b8916e22d5c82c8c01069a3e32940c8032502001ca9a8b77167e2dec9d18e6ca8173fbc2d44f4d9b6608dc098873f17062fa45b58b5127d21b241a68a2113da358c3b78d5d173136ce0988745026208dc9e588531e9a2dfc5d48bf917ca0d4c21393d517f22eeca028593149226ec6d992a517293d36098823710a63d349ab93cb1092379a9e5c8b50c0637b4af69122a6af214c45b914b87464c0a872cbab177a41dc5ed4f4d826208dc42993d5254e4a9445a8de796e62e445cf8b93171a2d0483684270cc24ed2429c8b326ae311c97d423782622114a05948f046e2fe45bf813110a6379c5b3485382621d1411b8bf717ca523c5fc885316fe58dc5f883b52795214eb12823710a62d9c11b8bf9046e2dfca4781311bcf1d140394853826208dc5bf948f17e62fe44298bf1076a3d346f38b949e9b2fdc3b98ba917b236446e1485382621ce44298237291e04c4a528b9490a704c439c823716fe2fe4213948f17ee490451a8cad27aa501211bc1310e72) (ReplayFast.packedGroup 6 0x307c5248a47149a3a746ad8cd513d212247768a7b157e2bfc1a98f8513762f6c36986d52a62287c515862d0c56028c6174d3b8746211469d8bb29eab3d545d04d3b9a762e826e4c59b1b9141d611491d49ddb1224311866119ba253c34a4edf8b263b7c5bf8b7b17062c8c33087c51cfe221a76fc5931dbe2f649d7951b1936336a76fcdad0f8a307c1a98a491ab6385c2c989bb228a2cb421380fb0ba61c141c84dada28a2f7269dcb75175229bc5798ab3174a2eb466d87c51492291c70b8e1319aa42ac9658b43272a374484f92830da634ea448c13109b63ffc00883a3108a34f45fc8b8917c641645d98c070c460d4cb2b8891167654c450f8a3b1d3a32cc24a93170dee1e749a84a1f90da21a41f0876f06f60de437b80d5046208a42588a1e91230d4c58d8adb152e03ec060897725962d5c12388908183188c6588cd5132a37c485586d30daa03044694d3d8262136c7ff801107462114b21885d0f6a3bb2642c34d0b26393c90b8a3b280a376489f8e9d137629ec55f8aff218e415c36986d511a9296e22d829691d753d4598823791d6393a08ecb2d2c922cca017cbf9270e595a008cfff09b604c493182370d263fb40088b8715262c5c5d88bc316de2ce41cb80fb108a3034a6a8fe1189625dc1f183e519623674a81852d005d00460988fed24c6004408e8bbb17422ddc5df8b5f16520f9c065839706da25a465688452829047600881311fda230c422811d14be164c52d8a6715d62dfc5c48b5917062c8c3e2839701f6180c43183ad167e091c91f897712f625f470b8cb119aa27fc4df8a491b3a09bc9058edf1be62224315957094b704c47f68a5b09c2180c8a44a5b82623fb452f926307ce34f464283e70b26109c6258b3115be296ca864d3d87ce3fb446190e11676125406583970dee412c898861f03c2180c3604a5f97522ecc5ae8bad27822c9c3e28dad1c390476422801102623fb446192630db6297c5bf8b7527be2e245ac8b8116463e14065839701f6585ca2e9441124604741f083ad084207242394a5f908a00440988fed24c623c42c98a5f1a7a2d9c5b48427288134f61da84271a7a307a642d1a51669297e461945f12e30eb44b848f194be2eca008c1311fda498c42280f700222e845bb8b5f178a2ca421383e701960e5c1b6896918563214301890a81ef3fb43c990af0dee180c2c7911b2ca24c7a008c131108a3fb44619263002241d45758b7f16ea2ab49ef8b5917022c8c7c280cb072e03ec491897713a6047c07b8cc1247e4574481824711e141d646181311fda2114008926314be41d45b38b3107ce46962138c4aa0eb04c47f688451186004452f859324c641d45b48b21084e3e1407d897707160e4c4b8507587ce164c0988fed1186109c6258b331f0a25dc301886312160e4c8d28b1e9897032c1cb8c4a94bf498c5d48a6f15e62acc5ae93c1175641d459383e71c3a0e5c4bb8e171a0e26147c28a4919523244a7f8599111e07cc15086690cd63062008d26317122ecc5b88b3b07ce180c2c7839714be004211bd2631ffe136c36d8237170e2fdc5498ad7162e2ec45f08bc316de164cb208845181a4ecca3393f3246e336c7f294d5075a1b545248fcd17fe385c6ad861f1c3a01842e78b3901e2040407f8ccf0c12013477a82f527de075c7ac423789b604c4b208845046e2dd45bd8b77228a2e2211bd641108a08dc5dd914f177e2d7c5e287c5293d08de26d9641108a04c411b8ba917b245145fc423789b61b6cb20884529323ffc0989387046e164c8a28a7b15fe2f745b1950d8f8a109c4448a47130a335452483e71b2618b431595eaa28b164c3118661242e54346ec4237974a2d745d683e719b61f1411b8a470c3e26148a25387800e2f8c5d98b710c46393c51d8e9d270e36746f88495167602f437b913103ba4a1e3049286a933498ca4c964d16fd5266a4c964717755266a4c8a83158e2ea4a7a965517b15266a4c8ba517662d745d68bab20ea37641f38d151e4552662c99657076a307c5238cd51f0a50a4a4c565797c6513460086d12455593eb278bb2ac83498c7ff84db0db604c442296532c822dfc5418ac7175253d45ec8bbb2cab2d9c5fc86611f9a336ab29d2630f261bdc37c82092c8a59440038b2316ea54a49ef8b59072e32dab28c8c112160cfc26f883aac9f2e945ae93c1164e336c70c8e1ca1c32ecc5b890e11675590693188452c8259365bd8b7727be2e24b25cb812c9319847f25647a29e2d7c5e292c3293d590609884db1ffe2114b2096458c124942b20c0072c07230419f83ad2bea185430b8d751bd6323c23c86f703161ed27ffcfff1739522e30394ce9fff2dcc09884db1ffe522c42296030d262e545cc8b8b14d62bbc5578b8d173e41b42c98353183e29245258e171c2626ec73986d30daa58dc5a0824725061c3408080ff097a333c46a9217064626dc315857b101958de1d392caac53181c1d488629ff3032c74e896d19ce3fe41b9561797062e047918a3b147a28d474e8a0b19f6339c6409628a917585c4228b7329162e545cc8b8b14d62bbc5c68b5b173e41b42c98427183e364c5248a470c5a18ac66a89852bd709bcaf592589a7b34f452356179ffe136cb01c131108a5292a67c3b110c5529645f86030b1e218c36286bd246a077c8928c7d0f6a0b9c41d4fff9ffe))) (q (q (ReplayFast.packedGroup 6 0x1289ec019227949ee359927aa7c719d4b0d53cfac7e3d32775c4331dd5288e0348a229e1301a4784525d8b6e559a7fac34d24b9236e2cb88da9b0f361c7fa53cb8bf65802390c63f0e414e1e3f994dca6bb0ce4a6653518e0258e298fc34d29dd4b362a292cca4cb163c9324a89917a2a2298bc8af27c54b7e339962ca38718f42dc45558a42155233cc67926b9143e047850ea30b14848c250b7917a42da8cfc1b32385123e247919ea38b0bc48e252a193a6198c0809050a26f0d3431191371c9d0c1e64f8b1315a62a3c104820f042a085c5a98c3d11ee0cfc469928109762cdc38587070ba603e41835281875637e273fc59319761a5c3508663039d21d680f84a08d571e6c37c44eb80222e6a222c6611df10cb63c990ae823b029c8be4091a4c626ea008c011023a2124048411d916a1aaa048c11d09d62114008813101224a9c220832d07522fec623887510e60dec1bc80d505c208946198767010e52a2196c011023a0cb442292a509d62e645b99475088a50145d48bbb275e29242c98de79ab6546a222cb8b171a1f1460f8a491ab64a045924091865a2114008811d254a13ac0988445012235de9528b7320da1e6c37b8495254a2e2c60f8a49171a3a746ad922719ce2c92048c0911aed111619688450022047495284eb1726498c5b99475171650145c68a490b2626ec3648b9488831e6c69b86f8865b2114008811d254a2e7a048c0910f361bdc37c84b1045a311cb1a4091876218240268f01254a2fec3208643188e21d4439832d1c02410404884f908321daa08ec8490022111445b8b9509d604c40088845088a22dc45a811d1cfe2e7c1da83a91bce110495092cb25be2dec5bb8b81167e19849de52df983e291c503861509f62e5c7b7876f1daa5722950c131002213ac22288b5023a379c5fdc6090c2a3f0ca12444197062fecac886d10882291a73fc011088a22d445b884524c62e7c8ea8445002222dc5ca8445002222dc5c68445002222dc42284eb173e0ed460f8a4924c62e2c2c98932823b21240088445116a13ac422811d1cfe2e2208ec011088a22dc5c6884509d6004422288b5116e51d45cf94051492356c5c5859306a64a0408e8b30a50303ec83b8b90a44f2d8c59080fb20ed47fe9f48bbf166a4eac6f94e7f96f62ddc9ef8b8316462e043308e7f1bb547565bf8b7b16ee4f7cb254fff8a721eda6f3c011088a22dc27588450c3e21d46f38fff10922dcc1d48b9f076a307c5248b8b1d3a0dec05e8df117193ffe6f38445002221cc62381311ffe469611886f8a09b159c27b4fff888a004427588451092187c45a88b71ffe2dcc1da8b9917162e3460f8a4d13d229247098d5b1722164c330907722ea3f4c2e788e90aee37cc5988b2f2c1a48ca7ffc8b5270a311c1648bef178a2ecc5fc8b89152e2b6c58d8b3b18022f8c82c8c072c721dc4639866318a53a268268b8c9bcf0044623844510e622d445b84eb108a04c46f38e8910922e7c5b983b51aee0ec49c29263183e29244dd804d076a307c9c28a470882294c5d48ba517422eac5d386611b3d379e4228445002221cc62388b5116e04c46f38e8996e63cd40034de78022187c22288b5116e3a22222c011088a18dc9e58ded10f20bc49ea9630888b00442228011026219043218de719be321a6f3c0110c8213ac42281311bce3ffc1d4938b279e218a7ffcfff2349379e008864109d621148ea938b22464ee49ab88491bce2e528eac61f108a13ac00881311d123ffea328c471aba0bac1778641197e0eb48e5928105213a269c2884509d621249318b73171651d45c68593132a288452389c5280a16ac59d80cb16e113ae4228011026222cc7ff8d3d025f1e54459887b244e311c1718c3310920ba47ad84d110661f8417694c909d63c04304825b10c613d409781390ed6081c30880bb007d13ae45992270f2a21ec62382e31866532442992630c6e21241748f5b09a20bb41f086430c3e35fc0778b7328ea1dac308800710661efc41d8c3309d60e4c42d84f504fe081c01f92df017603c45c58e8916c64a845b84e89a88e3a2474144eb90c613ac14c4fff802222cc7ff86371bda21e4b178d209fff00446bf8853116621147ff91a596e63c0400350e1ac4a2f627ffc8490022214c93188451afe22cc0988b7328ea34f442988b321c2001c6bf8fff1715438645984449fff4e146bf861f0c86311c690833b10f620cc7ad83e105da1efc400831b05220e4c5ad9447111229244b689bb06da164c0658b289ddb0db4ad989689a7b182c3d28c86802321240084a619c323f82448d075045e0a6414a833304b9136e1518524802304c47ff80110746298409884db00223ffc1d188451a7a22445fb8be1178630349d99467110e292474e8d5b1c2601845d8859317c2173c25d84b915ae2a4c1ae8df301fe2ce430492cb200e2d54277909f092a234c6fd85ad122e189406748918262136c7ff80110746211469e907511222eec8a78bbf178a287e3e28ab715ee29cc5bb8d93183e0fa41f58a49148e384c66a8e5f10d22ef43b787891fe21be447d8b450462374484f91ff0da628cc05188d89123224409884db1ffe004469e8d3b143e45145bd4a1f912204c426d8fff002234f469d8a1f228a2f6250fc13109b63ffc00883a31a7a34ec4488dad1dbe04542c990750f8a) (ReplayFast.packedGroup 6 0xd745fb8845291e36c4475402f907e19741ae86c90da221140978fb3005e2ab45bb8a6716ea2dec5c48b7d170254a47e688870f8a2e0c3999652805f21140978f1d0cba00bc5e28bbf17861f1471c8898805f211409786c91e3a0d74003913f0daa1b4c41f865d1b620d740038d6f0e7600bc5f18edf17c100be1ae80071ade1cec0178a9315ae3034a338b39110e29247e68e9d1ab61884a819077094203d47e4402f86ba00bc3118237190a1f1459a513fa27e2e8278ec35d1baf1cfc0038d7791820eb419f8f5d0d1e071478e4d6f97da4e3411b8b2e825f2dcc5c6884506ba04bc00386d10d9235bc6d8835d000e2e7c5c9873b1aee2e5a6b7cb8b0d9219746b78b9c825f2114364835d1bae13ac9c295d10e8204ba6ebc35d000e1d041ae8b931bae2e727d9cd7d254a4e126b7cb91107a0d7431194ad1ade402c51d802b1d133a746ad8dd30b9d39463648b929897011c32e8c4b158e2f645d48a8317762dfc2c9834d172a21145fc8fc7137626f44f28a47147632f49f48e51117233745fb4e51a54a35fc5f88ddb17e5312e023865d06ba312c72888451d122ddc5e28a73156e2e845df87c5110e3f8c5248a471496165c2ca8e951c2633547399613178635f46ae8bb90ede344c68d88071f6215347d94e89908a39448ab8e89171248dc952834b23a948de5c18b7b17121f142c98b872a52497ca0751658e72485a744d157108a394432e8e8906ba36c40034e89869a164c74492a5132a274c8ff8d8d1fc63a0a744c59322ca3a245ee93f317c54596a339236a2af2114728835d26f244fe6d8835d14bd305660a8d9c9ca335fc32e8e5116ee2dd4a948df51ebe2c8a728ce511ebf0ebc3048a8c9ca30d746bf865d108a3d7c7284f679b3a2cea7afcf5f178a2f0c71588989ebf3d7c5968be107ce2c527afc34d1d122a4c58b8ad7181a2ce4a6a8f669d13164c89b4e839be62cea728d64f1741329e00a8019194d38d61258249286d34f669e8b9e9b63182402687451f3a1a3c0e181b91de934f671a9554994f005c5184c4b96e6011c5c5865d108a0d345cf8e891ee913ae45987331a790c1e29f859083eb166425d8a42808f00446d98bf5279e13ac02381f518062e143648beb0da22a246048bfd17822ebc2c98b13151e0c1ca868c0a860f300c5c288b1060e078c8ab88b10c7244948988f5f0902329c37c430787ce0d345e08baf0b262c4c5478b37019617d411b80fb072e2c5462589690c5618b456084231aaa1e2c8b241f58d922fac3688bfd27c2302c3c98b85151230241f3834d03ea25b42138e8283eb1b245f586d117fa4f846058793118a2e145448c0907ce0d345e08baf03ea36c4ad38b3683eb271474e8983147607d2023c4eb279e00440238beb1472004427593cf170a0d345e08baf0b262fd460483e71442210c4dd8a3512d226241838e51227e302c435876f03e944fe5c2834d0b2628844b48a3507ce0d742fa913f166d456619c822d250144fe0f188b114ea187c8ab4e5186ba4cea183c011175e2e141a68bc10b26210c4c48a2112d228d44dd804717d64f3c5fa8db3060e1e4c9f081f5181536c60658ce71b620dc20faca49170a0f9c1a68ad316262a3c1ae886b14ea482c89f8e830c563f6c863842b05b60b4449581f4860f00445d78b85069a2f042c989bb1492288451a8bf515a62c4c5478bfd060e302c1f3886b24163ac489f87810efe3f6a183d3cf00222ebc5c2834d1782164c5108969146a0f9c2fa8b371ca24f1a023c4eb279e00445c28db3008e22f49ea411b941624ea023c34d17822ebc2c98bf515a62c4c5478c0907ce2884421893b132a27b451a897f131227fc4e9804718061e0cad6878710de18b461e9159193e4d7c07f839104964edc0a98c16808f2ebc5e08593132a274c49d89ff144224844b489c5118a569c2c78b37019636646738d9d06da0dc45a9849d0c3e18b41c98209060e0cfc36180f505320724023811aa88f18140ec86c0a84b12c403553e18f2622b43ee858f1061499e27b926709f14f1e2c78605278d4f3e0088baf170a2fd45e08db306ba4f3c36486d117d62ff42758e7f28e61e6c35580070dee12c41168c4727c139fe5ef8ad3151e302431183e70daa1b4c364859310da28ec51f8e9d13d232cc9f4905711a624c44cb8e7f0a4e12829e7c011175e2e149e784eaa7d3033431285aaa79f2f7c5e0859317ea2c4c5479137181256cc4f689c5279e3f1c4fd940528e62fac80e93e8a80b302ca7193f38f8a3f8a80ecfab0f0e30f480e80cd0b554fa62c98ad31626274c9508c9f27d2305a3c3c787042e320a9f4c7c904961c229e7cbdf1782164c89b8c091afe300a47cc7d311f10efe3b983bea3a312248e85351809a4fca962c883280943760b393e898970d2c62550bfa79e58ea43bc8771ddd3f4e20492c491b70d4446d4d8d90064d4251cc8bd1472363465f4cdd9fa642fa52cc39714b1030e83980c28a5333742944a45a35e291282dd0dd20b5506e42393a0a82b0fe4aed4f479e8e01aa411c16b10454fce2ff94fc9ba700f46e94ed3a35e3b4a91dc03f24754fa67af94c09abf12f46af46b58d6a54ba356c6b10d59472e31e959e865347148e54097812e0ca290ac43324294c460dd941aa2670064899487790ee4c42620c761188149a64609268a5a301a4968400586ba)) (q (ReplayFast.packedGroup 6 0x1ce42c98d611b5a1f148c44d618b262f8c311835323ee3584a054d3b8e7234ea66cd02b19b237f42c983531f7e336a508c8451d3e004432e8e2b16ee4f7c5bd8b872a522e245088b8196ea23041d1873310c6485c2228dd911162e043df84210f263f8c26f86f694232e245bb8b7516f62e1c9ef8d5f15d6299c55688030cba2df4875873f1ebe37647658d7716461f5c4838b3f01f637cc1238e7913a612ec5084e2b80222114715868f0ae2158c7aa88c11d3e19747bc8bc5176e2f0c7a8873f148e20c466a876f1b853de674f80111eaa19742c98f7920dd3f8e39988c1074620c43d394f70f693de639f8f551c560044422868b08921a3c2b885630ada23041d1865d1aee3d74418833d1ebe47247bc854307c253c40354e2b9eaa23044228e9f0746004432e81c5037211cc1f08fe3178a2f0c8a78e2b10d93f8e008865d0b263f8c837cc531ff33d7c59c4fe3802219747af8f798b26045c6298b2c822f164c311886d147628d451f8e9d1ab632b44f48df120a23a0c34d81171ef13d564228bb3002219749e0888b1492356c7f18f5f1ea93f8e008865d17664f044458a491c26385c1a98ba10e7e35dc9ca83910b961c2a74fcd7d254a4d5a6ebca3b1c263132048c0110cba2d645af8b5d0b2624cc5b5884501222dc2499c8451bad1dee5ca8b730ef61b44364883f107a004432e80471d3e21145ad8fe317261ce42208c0122f624cc5244fe38d922e2c5c68b9317222e7c5ce873922893f6e6f980c113a53a7e4228b5b10a62e2c3648b930e662e4474f8b9c9f933994524477b8ef62dca78ec4bb1d1331a43844e7fa1e6292271cd3c316811dee3bd8b8a9c17274c4fd905118d22c32631c9d3151332c466a89951c16318a3bdc011108a19745c682378b262e7c07bcfd71ea1011e023802f175e2f045478b1317ea2e142c982370cea19c4339936d1816004c07b877b0d921b445f58bfd1512302471c950d1805275652480f113a938e646283370f261f84419477b8ce6302c009834d1782164c5fa8ad3162619747e39393144227ec5238a09147627b471c8a3917d635fc60187c51a363d8c44784bb218e26ac3bd90f917f91dee57c877b09fd38e63398c0b0cea19c49b685930cba302471c93f3180538e61f385931f8e291c4fd8ad316262a3c46283370b1e3b7441d87bf0fc21dbc4478bfd10de1d54315862d053a3d8c7ed4237805e2e145fa8bc1175e011c11b86c90da22fac5fe80f71c721a2c73f879b1afe2a14aae928b2a7138e65f58bdf0b262e14547865d06ba51cc604862314ea402c7448a3a882f1fcc45783370f2641e211bc02f17be2e145d78bc10b262fd402380f7082e08dc6bf9405180508de11b8bde882f0d345e0865d1d26105ca398d7f18062fac17a859317ea2b4c5898a8f137a28845218cbd137e27b425e9051203a41ba20bcbc10b2608de89b8c0881ef2e6c017c0470cba00bc3398237107e105c5bb8b7f17121b243688b7d17022dcc46180f717061f144438a491c2e180c39c8d9b1fda218c59f8b2307264dc207bc73301ed359e31b88b50f3621e220bc6730ce2105c6b38e3917f1359e6b38e399186180c62580731b370eb43a288629acf1b2446186a717dd321658a8b3a93c3078c30391ee8d4f180c39c8898882f19cc32e835d082e18dc45a8ded10f20f84178841503222e5436486d1190a1a9c45a88eb17261e6c0398f0113c132169f3879b174d1a9e5f7879b1801105e5ca86c90cba19cc5c5835d082e20fc33886750c0632145cf955500e62924523874512da33546b386b30d4e1abc7288b9d06ba0f9ca5b876f0dee1be4258911b094e0824116822309ee0dc4035803f017a35be0b0819a9acf1d1430188631e020e4c5c98b8d173a0f9c7fc8b24990b1b441ae8e5108c21e4c5cb44618c0622fc39f88630b1e04bc41d86f9002e0b9c1418232846f011c01786730cba08dc5ca88c3190a2fdc31b8d7d254a35746bf916b05e21182642cba91776164c5bf83e7190a3d7c58a8b30990b2dfc1f38bf9069a288451a8fc7148e2c1c5418ac717e649647f1886d241609bc44585310f963f6a529c741299d08de023802f0ce619c432e823717122dcc9ef8c4b17061f1444389719b362922048c7c5110e02445244237808e00bc339865d046e18dc45a887910fa0bc44b88d7d254a35fc230ccbf1ffe150c29f86710c061b1c9cd846110c61d14356861b09a200749d3497192e22e2c529834d132a291c5cf9475190a2e6269ec3b310c532163e2888e92e322d431b887d06ba21e41788415032223ae3019118846f0d34023802f0ce619c433a865d06ba08dc4758971178630342c98995148e312ca3394d5111d25c61ae86750ce219cc32e823711d6230c6428d3d12e2359c78087392745359e3a28d6692e3230c7f689711acf0f9c1a6835d00e6416467294a09a7b0d34a9a8a21132a28d45238e4f241649644cc862b0f062b3c5458b0f2b8a301a642c23718973d7c39f8a5f8c06163c48588f1809e47aa475cca717622ecc5d088eb1bfa4de439d8fed14bd23ae5d088eb174e1ccc07b8fed11e123ae36d83370e7e180c76e890b0fc24f2211bcb8b046e2e3244cc6a310c508de2c9834d06ba2e745108a35296e020c3b78d3d025f22fc39f858f1acd00be0238c4b005e04bc7d98b94825f00bc5dd8ba916fe) (q (ReplayFast.packedGroup 6 0x2bbc40dd0eb1a2219842c98d5f0d920d2c4dd8a21085a279c4f695ca868f0d1c1b545bb8a2216ecb0f469997662f8c82c8c0d1ee6188c2f6c34b23ed138628982bd0109105e301873910c50fa600886750ce23a7c1d188c30ce619741f49133082e2ea45dd8bf917ca2fdc5f985930f06542c5248a471ab633546f9886b16620f840f18479061e11ca20bc2f51d3e138420b85cdabd22ee220bc4230b26230c3018d9b01ee3d4436486d514922c0c53f8b4b2412385c6ad8e13048e105c3868101286d138674f83a311862f1482c8c0d17de301c36483530f06180c6cd899514423a344318b5713a627ec4f6849522de37cc6df8dd119fa300459d84b90f7e082454e8fd32ad60de462180d50572289a211cdfd17650fa600886710185074e04888c3002219cc0e983e90c061ce46cd8fed09c10fa604880110ce2312a0e9c0110ce62dc45af8b670122230c32e8b6503a62dac1c38b6f254a180c6cd945a83a7513c5ae8b5f0b263d7c6298b20812302445b940c38e7e08da048cb5b0122074c0618b9483a722d47a640c381860fa400881d317162e343398b9d28ea1974aaa8a47130a33545248d5b1c2e20fc86686d50da629ac5578aef1732105c07f88d311b24744315862d11f5105e41e85d70e0a4a0a061c0110cba074c5c580c317190fa600886710e6608de45f86030b1e218c8e691ea83a700443398b9e81232e545c68e51012103067b28b9281232e2c00886730cba08da009c04701222ebc5e08bf516da2f7c2c980c11816004ca7181d30d921b445f58bfd07d230243118875242e274cae3888683a702440608c0b170a538c5e08baf0187164c07b40c183a602440238b6d17822e1434c947317ea17b43688bfd082e300c36a86d3107e30245d7859317be2b4c5898a8f018619743318db310362d4c12380c1166e173443a897713a60e442e98423074241d2211ca8f16262e142118ccf014654c451448758c4632c466a91f119651736331865f0c46173407f92e711a628ec85540c1848e164c1cc80fb018225dc1c6481b873e1dea061c83f0db62b4c5898a8f10362cdc06183a10ef62d4a061c83f10361b543698623048e21d44e989db1ab633544bf89e702fe122443486971a161e242bb839101864d7a43ac6d50da6164c2e885cf01fe1c0c4698997215628ec51e8e9d1ce621d4659481b8b263f6a3bdc73d2595105e45787dd065a322c20b936c8bdb2ebc5ef8b850d3251cc60486230b262fd45698b13151e0d4c4ca8a212816274c4f289fb138a28d424a85ab017a1dec601922b10da12244a7878907c230f48868b53193e17b46e8477b970a2ebc2c98353132a25dc5fa877b0cba36cc37d86f7045e08c43d38b5326124e04123837b166e0e4c6d4477b8b26314c59b83a10e6a4b1c37b87a727011a665fa8beb0d922ebc2c98bdf15a62c4c54783530d3222a46bf92431f9e35e46018c4717fa1dbc16487c118e62654950469986a62fac3648baf0b262f7c6048623132a28844bb89fb13da27142d580bd0ef622bc34c8b53048e1c243df8a9f17d60e847e9837d06f60824927920d18862ff234ccbaf17be3024311859306a628844e285ab017a0e7c3a1833f286a1a64afa858b0cba3c823bdcc0917be48c460146998b260d4c51089c50b5602f4a058495132a27944e98a4318a6414425c8b3701e2013477284f3039215d434c43e98f3634dc22094bf0df9074e0488b9a822f0a6414a830d04b9024602380110cba1dec0488fb307d20e8c08b8ba9177622e45fb884517f2074c6588cd51be221b405e83e106f5074e523950a822f1dec02383e9074602447d9883d0022197436486d1108a1a2c08b8bc3181a2fb45ff81d31e9e519c4438739149241d47a18d5b15e24c2434781c5037211bc5688df31b622ce20e9c3a303a5045e023877b01220fa408b88450da21b2450f8b7716ea2dec40d8b7c943f21140088f4f1f661a2c368865d1ea6287c5e28bbf229e2ef43e28e3b0ede1d9c0508f98943f34ec0088f4f0746206c5f18bdb0e723b7c7a18933a6120de41189380903700447a7868b07461ce483a914518024b2c5688af11e861a3c98481c5037211ba08bc0470ef602441f488450d923ecc41e80110cba045c5bb8b7b2a522e245c08b7c822f011c3bd809107d2206c42286c91f6620fc41e80110cba24cc3998d77022e2f148a792171ea1045e008865d022d28465ab8b3b1d06091c1cc80fb1c19045e1d187331ebe045c55f8a7b15fe2f8c5968b491abe109c7a883991f91045e3118117242e0f841f5837b017a16ac4e28cb11d3a35544f28a3b21de3a0c82888e919b924ce5dc8bef17ae109c6888a491ab63d7c6f98b2e9037211436483a300224f9c5d381d38f260cb439986f70d1e12c40e2930903a50fa60488fb3107a00445ac8b5f16ba2d8ca27893316de188c39c9217108a2dc48418dd88123004432e809117522eec2c9884517f22dfc7eb950a8123024474f884514220fa45bb923716e90fa674f88451422004432e83e917862ec45f08a93162e3034a338593110e357c5248d5b1c26018478e85ce87d321140088a111e9e3a7c345865d19b22bdc5e28a73156e2e845df914f2bd21f146c98e3b06a63d445dc83e907d61dbc3c48773149223dc5de89bb201e206c0f78035143d3366422801114223a7c32e8cd91a76) (ReplayFast.packedGroup 6 0x1004451887b10fa3b3c623938b05ca483c13e43ff8172138451783ff002613ac2008e0d1bfa2e7a706c01b0c86311c112827c9bfb13841ff84eb002610045c880b91726006c9c28d330ede3b3c13e82090406478c2108de10a3d0ffe05c84e107fe28bea09902b08462e743118869146a32b45cf86612aa9147e3308a2e87ff004c275840101720ffc0b5920f10563ce41708e0d10f50ffe00984eb080202e427083ff1716147c0b4816304fa0824927823523c60bbc21084471a6621ec043861f0c222e4442b8aa3017a37f46f88661275627145fc8c0116ae32249e14dfd9be2355c4e289cb097232b462c8493092a28bc5fc8cab17dd28be1da888c8a3f20ac1ee806900ca493ca2a43ff802610049dc822b188e36cc4158d330a8614e40b486151cf23ca205cc01309d60ffc1e3884501710f1e15e8e2b26d61f7c00b816907ba578c8eb40b989d60ffc42984e1002638ac1e380b902d6147c641808d0ec628bc06c8e9910ae37f442c8e1507b20d04ab9929a9d3338ac28f808d02d61d8c51780bd23b20de428583e11d3248026abc5931aad0f1e00984eb07fe38ac42983a7078e02e40b5851f011a1d8c1e68a2f2772476405e83e10f2e142caa38e998c3e2e2c6f88e9d147651ea28fc16b088e005428f83d9238a42ba1e6c16b011a1d8c5178377241e3d041e64a2f82d602ec7bd88228ec7035408280ba8173004c27583ff1c5628bc3b180b89c571f8415d936a8173144c27583ff10a6004c715808d20f602e430f865d1e820f848eb8541153a12e42e7947d13a538ae00c84472c3e019cadf43ff908a0ffa639c031002e50246394dfd82d6475c1ba850b01763dec30e4c83a49e08d4176920e87ff138400984eb1bfa0af464188e3040e0ffc12d8319063634ba1ffc01327720ff41ff91c518863d3c983442388462ea2641c01309d613846fe8e2b20560af41048221044a57842be876f25f214e463d87bf1e9e18640b480331dee0f845ce886b147628d474a8cad1bb22fe46418bee9c570af400d840123c64eec1ee8163184e09f4a5595e09bfb004c2758dfd1d323b6c1bc837f075203a41ee83d9056a0aec2238e2b011a021494d87ff01b2313e627806a9db7475c1fe850b1c562bf40b588190c3a2a14aae4e9980263a6411a924f05de0bb4a5583d69d33004c1d3822b1c562bf40b5881910420f34542868f2aba3d0428591d690331ef497c8c6e879b05ac98393db0c3a0f3428588189c57144c71587bd25f2150c909907b1cf33df43474e2b8a2638fc570948d25163ee26fec401254e37f4706c85706f137f66fe823505de52ac9824dfd8456311c69987a11e8d28963d38ed489c32114270485f80ce01943dc44e1802613ac270885f0e6636fc512801f045231f4033948707fe058c2be83d9056e111c046851727f528966df8a251b6536fe032823118f936ce8eb806b02c620aa512c7a7144929c65448a46944b1bdc29a8a7090bf138400984eb10be2e7c5c58a2517212c7e7cb93c3163d2896330900d1492356c6d98661144936ce46683a918bd138600984eb10be1384399832d1a761e4c8af86f9045208c46d995bf23ae01ac55384471e82021406c88229b67142c538c4ab0a82480451744e189d6004c6ac885f1af256fc2108dad09c20e4c42c8a711b662e2a538cbe327ca2cb453892c49b67555c5ca859317322e7c5ce87c51d3113868eb95bf23b20dec11880e90afa01ac15d819701b2111c270861a9b5b0ea466c4d798f3a142ca46955d1c7e4a2c58c861d02d655826acc73b2c6d33668eb91d906f608c406f806a98bf1ce46ac4a138f3a15f242fcf4d080233646bc8c5f10e619043218c47142609f48ec816b241e217c67982ad27ee1bfa62fc4011a66337c3d787b102c615f46798f39056e317c2234d798f36284c41bc6fd006a1be2275cb8d09d62e52381c34f1f9513ae5c88013106e35e42758b8b173a2d6c42287029b531f045cb470395de29ac3df85930db62e7c33087d70f9e41b47ef8b970f260cb469d915f0eca1d9c43a8083092a274c0ce84e11966173c05189c50e06333c1a78a2089d713ac66c8dad180e36a41da4dad99b213ac6d48d8c9af335e45248b911bb221145cf4da98f36336439c86ab0dee12c498592eb2afd35e65c588371d3a385c6ad8e1317222bbc5358b5b0b2621145cf866120ee173c25c8d791682427c1a583950202091c07f8389085a333a6bcc73901e203ec5928d790c1213ac61b84952a0135e61d8804d0c123bd461b84f71efe12c404685908ac3013461b84f90ac2363c2c84d6189765482241c4bb09061c1a69dc733215934de0b183de9a17080412e4cd9914641fc305c60b25d520de41b8b9281fb3b6c33086c90b2639ec25d84bd1d2a3a746ad8e130f0e43a480e93e920ee56f484f88fb182e03f446c4837971a2e5441b8b9917162e444228b9f20da198436485931cf612ec25e8cd91db5342631281cd0d3533665778a6b1ab6384cb0a907697f71d14026860924ce2fea64fc9ef19624072640cd0910f12e0621f8c7280632e040b5803098e705a4a69808b0d0a4e64625c51301712e063f982bb270e144c3b64a9f99023dba45ccc1325f120de00988b9116620dc8de48b996b62e745c68b8b108a2e7c5c98b95100622e45c84a1f9116221c21087bf1f3522e63118a6b155e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x384c7488b1f23fd296645b805f0c3e0fec238847908420724522c6611cc2147a40dc84500c202e4952902b084603f4311859300260ef440d8b7117f22fbca388a9715b62c6c603834b0d921e0c2b08b3b01960e5c6fa8d9d186a412c32f8663139612741f783ed05f2257a40dc6230b26206c5b38be517e60d2c3c186dd1b86274c4f28a4714763a747da481b8c4629145f48b6b161e2b3c545881a948b198431187c5070e376453f8ac316ca289e1a58fcc81fb0184211902b00260ef45fb8b6f17da2a4c60693b3162e2b5c602946710a62ce407e856116a9214e1a585931be6274c6838a588ac336c48038bfa80c302e40098d7d00c23b8c1fa83a3045208c42b08733118221147758853105636cc0b587a71b1e1bdc41884ab01122002429c73310c608c4114832d1a761e4c24a83ff09be20c43df8853144e29146ec8a491d3a32cc51883cd194d291651583cd1a4d289e51383cd2bbd214e51683cd1d59158642280b900c20e8c00983f506f63b8c1188e071afa29142b088531751158605c8d7d002601847038ee3045208c41d183f506f62914415816b150636cc05e856118d229ec55f8aff17ba2f8c6388bdb169228ac3b992c9284611ec28384ab1cea0d5c1aa88d9092619ac2a78907097210b47434c698c4637c44e28e9d195a28ec434944d154f19849d24a8397ee2ec45498c0d27662c5c5ff8a2d0b26357c270847b18d239d2522c0bd07ea35e4ada806b0fee108421a8433032e244475693311a4e329c517c6230cc2222c6248df09223144430d4061908a02e40308d7d002628bc52d891117522e945ae8bab16862ecc9ca834b088a0e543308a491fca385c7098ab91a0524462c98a4517b22d8c5f18bdb06963e144fd8910948b164c36d8a450c462a9c5418ac7160e2d9c5fc8bf1275e0d2c7e68dd91d961f443e988f9120e28ec74e89bb20aa415c8894aa7948a1ccc7af8aa716e22da4590866101f61382553c34b0c46164c43a921712ee274c553866116ae2cec1ca9370954f3e5c2228e8294b702e43998d7d1aee5914b014a458b262fdc5b793b317fe0d2c36889bd137e37cc7fc4a2f8e6635f41968d3b0f2612548af86f911c629447af8a25094e4bbc9078a45154e296c6538a2f14612a9e6938a2f1455296e2c987930df229443b387bf0412188c65989c5195a37645b88b5716760d2c8084a459d5a28b4517c4351931238e399965080c3211403043619bea2cca030c061017235f4009856106c2232e0da8853974a1c4e5d58bb30cc24e5473a456197b22fcc5fc8bf117ee53d477f4361817235f4030836116c629ec55f8aff17ba2f8c5ed8be10ee61b442c9834b28823f944dd91f7085e10b43348a3b0c5618b491044e1a45a3be21b0c36116e230341a5965686c3164c36d83b50cc2221c5248a471d3a356c66a8cef21de13843119461292e37c41b08fcc89c319842c98b6f17fe0d2c7f24061908a004c05c8061175229bc57981b5174a2d745d68b4317664e543e28395069637643898a49085e10b470b8e13247e427ca1b870c80c302e40098d7925de35f436d806115062b1c5ec8b6717f253d49d7834b1f9a37bc96240618172004c6bc92ef2b6a138403085930172004c2108435086615845b88be3152e2b6c58d8c0716ae4cc4311834b072a091c2a483891cca25dc51d8cb1132a21a4905826f20ae1b4c36a96228ac3004c05c8433086a108427085930ac24b145b18a7b157e2bfc5a48d2714920d2c1ca85491cc91c4e70d92c48ac302e403085610842004c382cd792ba51586311859322ca4b12275c163226113860308013017235f43828d7925de56d421a843304ba15845b88be309c24cc432e84ea8ac3004c05c870500c235f438985608e0b0af411188530e0a238a2b0c0b91afa004c2b0865d1af24bbcada84350866349c275c51109d515865ee87c501720eb439d85931afa221c5248d5b1be62cb4304804d1b62158408b90070dea13dc793911a8e271cec2c9862310ea198490b89d313ca17446ec869b01e21f140e48ef50e25214e3ce88ca8e0b44c4977929889d7185430e81630cb513861d6873b0c4637d459d8c5f009a296a030c593017235f400986db16de2f845498c0d27662c5c56b94670696221c5248fcd1c2e356c4dd861f0c4218940308df30b9e1b4c36a870501fe040459c8ccf11b210b447d838905924c1c1ca8db116a902e605c8b8c805b3a744dd85a906ae0d5401643ff89562a9cadf40c99776091c5df92c50f8a292470b8e131c8e0e2205ccb8b108a36a427084eb07fe214c05c8b95173a164c9c28b91145e0ea45c9862329be48ac4348a3b146a3a5474e8d5b195a32cc7d58df121de126c0548e2b16362d5c59d80c9148938ae2228b969b5321145c584eb07fe214c05c83a709c22e44517d385145e36a45ce862310d228ec74a8e9d1be202f472a837c9b5328bc538d4df173928be2c9938517ae2fbc5f690bb0c4629c46ec43ff97162e646d480b909c2004c27583ff145e2e545c88b9d2aae38365cb8e5f1476384c71c4da989d62e2c7068da92775383627583a70172004c6d493b906f608ac6d9882b00ce05a49b280e903d23bd26d4c01309d602e427083ff145e504c1f08b932ab22e645ca83a70e8a36a45ce8871147628f474a8e131ce633f49199015101137f61ab88d8945f) (ReplayFast.packedGroup 6 0x5622537ca6f02d24f6ca69808494df022c0468c4a94b722d431b8ded1902017c20292eb0a7e31b436186bd2aee181c0f24a5997ee30345aa8bed28ce53549da4a4596ce2dc45b7927f16c928de03380650f79284618d876c93975604434495f94fe2b0c581895e92b715143dc48e9809a4a0414b8a1d04024b4c1eb48e384ba0a5a194c8b70651232e0b18877ab720f7240dc83b10620c441a047d98ef22da22ddc4f709ea14ec2c8452181e23f845b944e78c3a498430b43ff8cba03f21e6c69f1a1a3be2077c19501dd0d8632e8b9f01fb2e545a093bd172d0186424806081930bc420f40b9a6523202030c84500c202e400980c901fa23041b08b5f1dc60fd41d18eeb06f6148477183c70b76320c519924f046a1e64619436180c22edc5e280b901fa35fc5e1914f177603245dc86c917422adc57b8a7306c22ef49618779258249bc51d8a3d146a199c3328e9d12da282c6568f5f0eaa2224594830101960e5c65d8c1722b641ca1b0c061176e2f1405c80fd1afe2f0c4018bbb01922ee43648ba1156e004c1a585bb168a0854a638395048e406c4a689fb148e09b491995bd1e621f5404b40fd80c203245dc8bc517762e8405c80132bd222dc9528d5d1d3e0fec02f8bbd16be190462382eb2b9a2d141d6930f1e0211e421a91928193018405c80131afa03f477183f5074608a411880c90e6623047758361105636cc0b587a7146612ac37b4361846208a41968d3b0f264c841ff83cd0109032603080b9002603f47038bc51afa2f0c8a78bbb177e1f140648bbd1bae397a064ce07168a2f146bc95bf1b5a10845948399019103f60308bb7017235f45e18ba1229e004c5af80fd10060d8452d84e68e27256c43645299fde32ea273cbbb168a091c1ca8bbd0da24b0c1a58bc5156e2bdc6268e7513f6280c333866519aa2654476897f1b863cdc1c4877f0f0232d4216809704d90d86399832d1a761e4c471915f0df24c845288a25086a05a469540fd976e2f146be8bc317762adc57b8a73177e03f45de86d10ee6397c51d8a3d146a384c5058cad1f2a37dc96283010cce199448389a50696288496e95ab1a0503f66be8bc31af22edc5e295d3084210d421992c52642291c2888cd51b861dbc54294a680c321141b080b90746004c1fa837b01fa23047758ee300c2139c290c52107ba3d7c0744521946e493a28fc4211a21139e1d183f506f63b8c7af80e907ba16ec9274361908a018405c80fd1afe147c9c2836117522f645b38be517e22fdc3bc836286c3147c05c80fd1afe018400983bd11964e142c9836116c629ec57f8bd717c62f6c5f087cf06963e1449d8843144225dc4e98a0b12e627147af8c772a2e2cb4290839701f637cc2fa8c571e5a33042e983ed1cc50d862c9938509ce188c1b08b71069628844e28f5f1ecd0d8631185930cc23d7c474881b0f9e0d8228fc061017203f46bf88030e92147c29445bb9afe230419f8741075a35dcafa85bb260e185c032879907ee05a48af847900fe4a4c0f34529958e2c1c5d48bd916ce2f945fc8bf729ea164c1a586dd12ee274c4f28a4720ee125c6ec8f311a220e1479987d88a3f03f403080b91afe004c28f8a6f15e62acc0da8ba516ba2e9c5d88b4317661b241ca866106963d7c7db897712f6385c4f789ff149205fc8618dd11e62402228fc0fd00c202e46bf88030026164c28f8b63157e2f5c5f18be10d920d2c4ca8a21129a25dc4fd89ed0a522d249f28215072a56f4861826d07123d8c21780968a5335fc460833f0e820eb46bb95f518ba484c5159307057a087c3cc8a228a3f164c07e8061017235fc00983bd09ce188c28f87130a5219845b88b57042a0e541a58cb71ebe2cea294c6230d92147c2c98f5f11d221dc1a58df5144226ec56f8aa1138a28d429448e995ce2aa45b8922713a6356c6588cd50a5121de1a58a10903725c46ec47138c462d945f786611bea3d7c597451f9afe2304401833f0e820eb46bb95f518ba484c2dd93070c2e01a43cc83f702d256d48fe883322be577c6f284211382264c3df866121d62232273cb6f17da2a4c9d98f5f09cd03f642280fd01720e8c00983f506f602f40308e9f0a3e1586211902b17ca2fcc5fb94f50f062a6c6f8451f80c202e407e8e9f084640ac1d1801307ea0dec05e8ee304120d741de851f0c4637c44e289cb19623a746568d5518b2279451d856119fa21a43c693ab1476188c436886920a25444474817f05b915865f792091bb1147e05c80fd1d3e018421183a300260fd41bd8ee317da30349d994670a3e15849278b5507ae091c21092b28a3f164c0748b39184237cc2108c9c81fb211407e44e7962e214c59c4363869648aa194c87700bd03f6030881b270a0ca4a09902b084603f49158c690c4621a451d8a351d2a32b45538b7117de0d8c37343299036018405c8013116e35741fd805f20c6311c17584e721c20eb41948479086a3c040f344e78172004c40d84e7175206d438944e78172004c45b805f1aba311c175861f103601842c9851f16e22fbc1a584e707260eb41d78b571c462cea273c8b700be357462382eb07f60b9490782ef08e211e421a84330226464c99886091e02218c9f7941b09ce307228fc593116e017c30f866114b20ebc43b84210a3e29146f38a48948b0ebc1d686610b26147c5228a491ab6)) (q (ReplayFast.packedGroup 6 0x31342e68b1505172e9c59c425980c2032430188c32bda574a11bc423009e08dca3885cd182a2e9a11bcbf7180a262c24a8e40821f018406488c30c06366c39c8fed009e1c1407786710cea47ac2c486b125de11d41eb830b05be106a077c6031186366caf692ef18e20f5c0b18a5100d6507c7cc40c980c2180c07788bf0e7e163c431810f019208dcb1486712469043e1a48675036e1b12064c10f00c2180c077873f117e218c761858f04b232bc338867523d60cb439f828b010620e441d8317225203241eb42598e7e22fca5286710cea11843d487b5224a058c475819107b1043e03080ef0e7e22fc2c78259021e32bc33a8349806631a4223410f8e7e529433a810e84b3018430180ef0e7e22fc4318ec30b1e2c7c0878caf0ce247ac12c832d9a7a04f447586350e5d096639f828b01061f8441c410f865a1e4c23040ef80c203bc0878345116a18dc200887c821f03bc12c836100c2182c1a4885f021e475c3dc8b6305ca483a087c06101de043c12c836106922e7c31a853907fe18521a4c73906910d860308bd9079e0d8427591d70f7a019470a8c9889d718d428595770066111c18a876c879f35e41b0879f224a15f415d87612aee111a12cc10f01de096465b84010689096608780ef00c2180c39c860b079e195c1a484eb0b1212c427c804f04b22e7a275d1d726261ee21a4c6f90dee08a411884b11b65096639c80610c0636b41d4806700d218d42c484b120ea0d245db86f709de096430a876f1eee1974455831f05360ed44438a47140e2e545cb83d18da21d521e7cd792b7d0d86a0194ab088e449433a9306821f03bc030810f173e356406041d58a0e151a087c6030e8a0e9c43188b5173903be1de8061021e03bc1b081d50d5e22d431b887d10f24bac1e78c6e86c30f44077c10f0842018430187390c1603bc5ce8b9f06c21adca1f861f148e2e645398cd5088e023c18a8ca510d60f849078d8f003e50642688877044e058c0358589096213ba1b0c42106c2500c3b7913102c621dc1f084ea8bdb091c6d740ef80c2182c39c810f084207545ce85ed173e1adc30f8a73088e044418a8d6702d6483c07780ba8d6f226ca1f45ed80c2043c210860b03aa2e742f694030ede1e7c898912502c6185c32e887707c232cc62645ed80c2043c1b0c4470cea2d0c1b044eb953621aa1b0d4ab224a29ca0eac603009a0ec4a578447011e0d82087c1d5021e0f4603083d1068b27d45cf410f821e022c04781d5077a01841a286af06c3180c3a2804d29160ec48f586bb23dd0d1603088b514b602e47808360821f01841a283d103aa180c2758657021e44cc338858327b61ad457e85ed07b20f5cad182b1224a1afa2f6d413270a4c8c35f861f13ea416460685ed16e11ad62c184c31b5652f2087c3d1021d13ae030834507a2075458f91330ce214449ed84eb15fa3bdca698c9d23b513ae28880610ce20f440ea84c324262a7430f9125092a4e743b784eb01822e7a275cbf717da518c3648e96868b07541de806109d60d14357cb9d018251c21a2c0610e8a0134a4583b10d6a0d14a9b927d04b913ae6428a5a87a3180c45a863710fa101497585891d81075603086030e72182c1e88d0d009e34f40ea808f23d61adc3578c5d1a6d075668683d100c2182c39c84eb04b60754041867127b635f2275c0610c1613aa686c3d100c21ce4686808b0222359c0b580bb01de21da6b3c08b011e359c043824f044650426b3c4a715064494a3b865d173e555469dca491ab6378a686c06107a2182c39c84eb03aa020c33893db1a1a359c111885f1a761bec78984b12b0601aa6b3ceb71a1934ee42f80c89a1b3074253808883ab182c087c67502d24f6c08781c703aa4322275cb1f010619c42754b1f8cea29ba1e8c0610c161ce46868d3b163e023c6b38d37003a05ac43b908d07be107c03391250a2e0f4269bcd8f056e0f5c1ef8d3702c6032437c4d67811e0aec653831b1ace34c46c74d679ace3bda6c7d44b2001359e69b9410963f1ce43058d3b04b6020c33893db163e35f2305c6370c152c7e6b38d79010656d433885112a462c7c8e293db2ac113ae28884eb0c722fec8924d7d9b1e36c46d484a709621bd46be80889b5336a437d4db18df236a652883d69b1f363c37d86f710be1a926c7c4a70962022469b86f91afb560c3dc4d3794a234dc3524d77848e35763e28dae9a7705a4539908d2249343639c80610c060134a4583b1116a343404591ef0d664f6c08993ee9a1b0d1412e82231e26467414c44598b0e19c441c833d08b2449436143d187a2186a65bc3d907ae058c0b5924f04f932d61f08cb39e0a222a653c2bb1a5d32760b180c899330bbca2a4c858ce219d40414c8386820b7c17483d699030bbc11c4c71a39e185a351c6a316e131a61878838989b2ecc5e28c8516e1312e62e82b7055a51dc0434c3596fa2dfc5c48b83070e2e1a0e9c1d316b10cbe197959893c30ebc4f04bfb856a44c43b54bd9916a02e2305c8b50c1621f25dbca830dee14e40354607875e078c30381448b9b17345dd45f5869617d25d3cb31166a0e1c59744eba4263174ab084eb0c312e966bc8639224a44c415a94ab273a18446954b63846251525a1c79f25e52c7e2899213224a47149ce4a9b946a32b48368888818303045ca4a838df60bbc37b4a7382d2) (ReplayFast.packedGroup 6 0x17fc869829b109621dc5fa83e10da21f045518e5718112a8e422951c932f0c2c449847492f312cc85f47f5980a2dac1f38b8289ab12cc2e090990bfe434c30d91a31c72019442f85171a4a1bf400f873d046510c621883d889071ebc71e421d9a6225e20eac84517fa300c5f586cb03aa125455181d5205a12bc2528495043a21145fe8beb18063a4c33f865d23da4d5459b8deb09062e1492e91e909aa13942ab8c090fea2fd43fc8dd50f8227bc449889d07c22e6c50c8475064255023facc0917d61b2c5e08bdf18062c4c5698a8f0fea1c7411e825316a603ec1cc8c531e16297c6e490aa8aaf572472e87b683ab08744228e9305ea2fac5ef8c0317fa2b4c547865d18222cdc0ea861f25ae18f41648c091d4a28fc4f486970d360ade0e682ad839637020eac21d1822211433f8bfd17d6300c3b88e9305ea2f7c5898a8f0b82212c5fa87c103aa2e14a1e84fb1f8639547b787471416281c12f8a3d143240e44048c7f1812253c8db41d5908a2ff46018bf50f82463c6e38beb0ee21b2c7498b13087a265c60487b30aae2864403857503aa0f7c1eb86130a8e475a0eac2ad056e01ac0ea8a28932f21149218b9a843b21145fe8beb18061b2c10e8495132e2a8e30f863d1b2e30224cbc21d205a12bc2528495108a2fac5b68bfd18061dc4365867f17822f7c5698a8f26aa120c5c2834d10962fd43728e8d0f8235344f689ef0b36166425e8a0514323dbc1e890391f4e13fa241cbeb0d0a1a0c9008163145201ac6a383e125d60bb4604958b1ba908764228beb16da2ff45ef867f0b3e087430f863d18123a9451d8a3d146a3a547098e73132e120c5c24997908a3984749421d908a2db45fe8bdf0cfe167c10e8b8518fe302499d8a3b147a28d474a8e131ce6120e42583e717d6300c3b886cb17822b4c5478bf51baa1b9c3e0901f0906127c551899698ff21146868b9a843b21145fe821d108a300c604942f108a2fac3b88e93087a31fca0a91a298ff1b2c698920102d60a6c27d83d90eb20f845058a3d1b6908764228d890439295652a8c7f2309388e8eb8d4692f316e42e085ff21a625e210ec63d043a21e443e8e2305e21eda730c60f0c7610f48e74aa38d962a8cad94e5dab92448c9674e5589223dda723c52d0a4e1a5a720c4c7092538f66868ebf10fd1d1e3a391c89c73019c25791a29c57118c23491ee9c4712bc29c91cb0c35386e21c87f31141385689894f89bdf2e049b64ded8c0e5762286d04f011e144428680890ed2037405094d89bd3484c30a86170a16057479f94e89bcf08c481e4dd78df218bc104818306e136c631e87a32b0d07d636981f49b5322a47e84d8f8bf63eb2616c845115e4c5c21b88a10fd230b26bec8451af31fec5cd433b867608ac14c413bac3a22bc452861711421fa499a924d0b8216e40ae90d3027634da6bbc2270df11fee45487fa9acf0cec14c82ef1069351e00b82b728120f5a1d2c3a5259534de239952d08ed254676789509a1b22a48144cb7a24221f2657c16709cd329692c8b64993b0ce4237827705e51bbe3778034914f229c3fd4ac597d630245a98b85158a2db212cc259003132661f7862e990b075c7404a7194e22e4a637cbfd17d61de46044c69a5220ff417083dc986b08f45b98b8d173a2c945ad94b7072e297a60ac01d02d64e640888c5d17b316d405d4b1f963e47ba5d3d11b0b752e966678b6381f6443c632923e92d71a0c3f8896a9687005400c803e963f07a40c792d4962b1f0476b4aa3841e372254dc0d70b7d297e51d8cd51ab649547c74a5ba38a0bbc6a349f1874e4b824c5d085238525e68d383da91e318f410e887d210a424a465cebd1545226e28991728ffb1fbc3b6450d8c3a18540c6850c8e5f2ef4a148d568e0b47040f446bb8a7a164235bcc6d24011ad671e88868d632d945dc8e1d165d1abe5e28b711c3a2cea356c13d009d1a667f688c30c0613dc6cd804e8c172ecc7b38bc48c0f0ad43cc876687ff05ac1ff8c5c8afb1c6441a44eb80ce27c2230c6611721106e5b88c0117de1b2c34c4417908e03ba1ffd1bf1cb90fa643b8822879f0c743fe43498f861dc4365832d8ea6561444443298332185a12cc4cf183508de65d8b5e83a722dc02f410f86962d92077c845005d03263a283b11bd1030e45f8741291502462b384ee805f2124008c061019200bc008809103a619c446183a31d3e030c20b83e91869032603086030192043c5468f5f0e7e163c1d18a5f0ce249a4a4480ee821f018406488c30c06366c0878ee307ea0e8c775931b082e11e41bd924f03c603a41ee410f80c2032446189790c06366c1de810f086a10cc12c91330ce2160c35e86c50c3e44940f182370ede52aca094237846e291212cc433086a108446186031b36105c1c982590ce249ac4559331002e005485c809b069635dc0104259886610d421094892302160c5d28019002e0054a37410f80c2032446186031b360ca408782590f660cb4338867522660d241b0803510b2485497786350a8e1b1cafb86ac86c3230c3018d9b1fda23c21a4c5890d624bbc19788cb00d50cb606480611186180c194810f04b21ecc32b93db2bda4bbc63883d702d2058c50e806b271e3cec57e86b52265096606480610652043c5228423163e096432e867122660aec698811307ae0f7c1f08d050c0e))) (q (q (ReplayFast.packedGroup 6 0x1354686884b0c7a18ec96b861f108a0abc0988bd91506164444d936d15361efc5d284ef0b6a09fa5d2c4b918062fac6048bf5158b1e0c3648ea684ff2a0c54e84f30e8e021411582b306fa09fc1034a9ba5ae18fc534808509a2089415984ef1886368a44dc08b1136134463f8746855f18f4099884500622b12108c4d51a1a0abc099884b0c7a4b5c108852702622a0c4268a9b108a04cc26a8d0d109608441db863d055e149c051861f0f7e1fc46c48015033a2a3c5898b6d18122fd45e08b3714ea12ec25e8a3b072e03ec6328c729537211409984d51a1a212c10883b70c7a0abc29380a325ae187c9318a9b033a2a3c5898c0317be2db45c28beb18122fd45e08b3714ea0f9c3648783147628f451a839714420be470b8d5b1dce16641078ba4953704ccac980148a4f25ac5c08014876f17fc54d421189aa343442592d7182a04c45418d0d0c7604cc26a83b72672179460a8bd90b222114425863d25ae0b2430f8d4d0f7e362425c874704be2a3c5898c0316da2e145f58c0917ea2cdc53a83e70d921e0c51d8a3d072e365c4728ed905f225b41088527187536265f58c0917ea29d436492049a9b2114686861f0c7a13541578c1502662f649b6884b0c76164496b8a6909a202143a382b3043e081c11e8b6d18122f0459b8a75072e03ec91e4c739c2e48fa60ac8450266135468682af0c7a2b164b58dee876f135468682af0266212c31e863b108a17fc1db813125462f644268ac497b302342889172958b04c42c891eb009a2b1460143b7826625ac6398b8118290abe099884b0c764b5c047808b00621fcc2c88131243e3534157801d109a2a5408884d10c222f6427742af8266023c04580311a9a04c415787f3108a226c99c80870bca528c26882ef05d61d1c7ab824f08720edc1484d4d826217fc2df84ef01ae226c42684d09a1b13540998845184a484c30a86170a1634346e3918f00d605b46a6924d010a212c6bcc22505664e84a9e8b9a9a9b04cc0b48d31a6de56fa0b6c08b006205b2686c22709ab211426a81331d26155e3f98aaa89ab135433f81331096155c8f68dc7231e1704a1e85130a163f0c72a806b1bce1a143418133108a1d1c63f807f002e2d0c9ae808298ff021c157943a92f3019c0328ab50f7a144ca824557908a3a4c26a85c1287a04cc2858513108a224c44e855712f2036c70a806a92f317042dc85ff2346469c043818f11620ee42398b9a91631cf49804557913a224c09987f30cfe212c26a85c1287a39547e1850b0a2616e42ff81d50d0a1a0c42287470aae2e6c06d83331f1601ac23a82f129f1155e2dc85ff0b82434c8d1808700ca2064a5144d58266211410ec0311d25075609988451b522e6a099c1d50c6619cc2fb8cc52102229c30a87b3043a323c01a808d0b06159c35e86bf09ee22c40c381e50266362a10ece2503ab21140ea821d09aa2ff46018979092a12cc257884b17d64e142ab8bf50ee230243e08d970ff2187c4f692ab0c2925e64228c0317fa212c5fa87c1043a075409884d51822167c6be8c0918fe504c5f5942d13f628647198b0d2786201c4048b9b0a9a08f45a9832112f20e7c30f82910c2e26a42e083771bd611ba2abd25d0c7a155a63fcdc7109604c45db8a8325ae1852625cbff180a3dbc5fb44d5843a211426a849509662ff46018beb0d961dc462591172675312e42281d51af1135610e81d509aa089c96b8b1502622a0a60ec22d05212c563918a8289ab0874422859f09aa187c31e941317fa300c5f58b6d18122e1499d83e7147a282c4258bf50f823dbc58a854b12f126762b3849109cd13560ea822689070eac4ce4227ac0a421a10ec1d5108a135410e84b31d36212c6e38c1d044e185427d8bfd18062fd4604877309062eda113c4b325ae18ec11883fd056e277411392911a8e00642da923a986308a437e4c1d8c7a337c699421d908a2ff45f58c030ee22f7c5898a8f09aa52041ae83bd03aa167c6be8c0910962fd43e0942d1432202440390390aee25e430f86290c2a13ec10e82d507e1277621e92b4932f312c4ee44d583aa21144cb84b309aa187c96b863d10962ff46018c0917ea397c51d8e1327862d4c39e8a82982b006491d4aa38bca17fc00d8c14844f023c2598c1d1506089c1589374932f0754422859f17fa300c5ef8beb0d961dc46be8c0910962fd43e0942d1432201c2bb89790c3e185430b8c5d09f6058c63b8a091d2a39648d149798d96397c6cb8a3d1416295463b44d58c2e31740b191a2856f10fc0b4908c843b1d4c63a93a883ab211433f81d509662ff4601821d170a0adc6088b3709aa4b5c5e08a830e7a1c8c1a980fb16a62fd49e182470732460a26ac4b31b8e21145fe8c030b8225e4a1e8c09109613ec5db877317ea120e39e8f6f18622d4a15bc84517fa08745c28e9305ea2f7c6018ad3151e075432e8b6d069a120c30f92d70c7a0b24604933b07ce28ec4b68e1309aa2cdc80582b72149135625985ff268616fc5fa80bd0f821c4c1b88a830e7a4fb41318b52890721145fe8c0309661a0c2e0943d09f6135400e85170a72120c8188c0926762fd43b98a3d14163dba26ac8450d06547426a421d908a3a4c0ea84b30d0a10f410e8c111b8e079c5cd83f5132e0f5a10ec8451d2610f470288451d2610f46018bfd03aa12cc84c85c1043a) (ReplayFast.packedGroup 6 0x8ec30f92d70c760cf42038d7304fe0874aff87bf087611d423881c903660e7c541861d009e2674279857517fa2f7c5f58c090d4250b44f2427f880e10dc15b919308e908ee095810b285e22bc0488c11109a371c98b88450422185430b8deb047608744d487e304fe4c24947427f8b1614e4afb883b09e60cfc027423b9822042c4579317086e0fd40b48d412656228423a8dab009e1fa440f8ecc812304ac422810b0422229404884b3094a12bca179317115e04ec0b386150c3a18fc96b833d1ae6532c99a81eb26fe322c0428477265611d43df8393109a0b0c17693a1040e0eac11e8bfd16da2fac6048bc1166e50b407d816d92ee48fa0b3c8af29ca323c2c28d7310620cf43dd413b985a042a048c12b108a042c10888a502da0244a1788af043a1efc3f187e90276187c31f92d70c760cf4aff843b109a2a0c0ce9263270a059c5478b1317fa2f7c5b68b8517d630245e08c6f166e2fd4a1683e723ee03ec1cb897713a64b942cc859b19822d8c1518cce82cf498c2ff81d70b7e11dc23a80bd07260f840b3413b821604ec30b421d821622bc645924d0c7e4b5c31d833d1ae657fa0f5ccaf2bfd04fe4ce861c812305b4095884502160844a1788af086e024445087e9044e18fc96b833d07ee0adc23a8d4708e200645a181e7008a04fc27a40918216229455183ff02d618742c2809083ab4c5c5cd416d821604ac099d317285d04ae422810b04221a0c3428133002a1fac0ea902d025603740b692d7285e0cc42da88af106505b62579355240247a40b0806b0662224c7c9412b83aa042c3418685026600543f58845042205b431f92d70c1e16dc198942f115e10e441991c508ea11c405d812b1f1505b60ea902d095e042c3418685026600543f5884504224d540b6816100d60cc40f588af1072137c8f442118e52039a0f5c10b0d061a14099801503aa12bc9aa816100d60cc40b688a5205a1fac33f865d23ca47a426f84e51f2620e43b782e5112e30d418f41d5826619fc0ea918f01ba30443078f7b0175075608586830d0a04cc00a87eb108a075431f92d7066250bc42588af0872039c41991c508ea0edc7c541d582161a0c3428133002a1fac00e884502da50bc42588af066e039c78f8517033d05b600e810b114a05ac900843d07b2145c2c585392a2a13aa099c8451d2605b425784a502661a143418845010e388c92e81d525ae089485341d58d061a1425784a5010e388c92e902d0966042c452884526aa47b47b6919b23d23dac894837b09be0884a8a83ba82db05b44228e9282db04cc6e386851822079c422810b02da4b5c1988b9b115e10e4203847482db04cc6e386851822079c08585c1285e22bc19b843908ee0dd423a4133908a3a4c09984a50966211408588a50fd6021c0b692d70c1e0cc415581d51736212c45784390476039c419876f16da2e145f58c0916a63aac5fa41d5887a1c420b6c10b0fd604cc81684af09662294422942f109622bc19b843901ce20e441984df0f76507c8f44133908a3a4c08587eb108a04cc31f92d70662212c073942f115e10e441991c508e211d47c5813f026a16fa0b3cb6d181231bc5604133821621148d185c1173622bc19b84392329042e0858673198a17dc09980b71b1504ce099810b0ce618cc30a850b108a42044538cc5184a17dc0b692b902ce06cca1886c082cf059c69893f482db04cc0858673198a42044538633184a484c0b3884502da1254a73884b021619cc45381330c6630945c08845210209fa0b6ce250215059e04587f312f205b2085c133108a084425984af03aa087442584d501ba07ac157813108aa149c286808d02ce185c3b180bb0b66042c5d38823009d143600a8f590fe2143496b4527842212cc25781d509aa04cc10e81eb0a4e115644987bc83d7006c31e845503d513564228211043a212c0ea84af094a04cc26a8557010a35e42c845578422075410e84d5108a04cc2ab936c89ab04cc25284af09aa155c259808b00621fcc04394a30f7a0bc41778f6b06fe16dc30b44d5908a18f43fd95c9224647b4613918b01ca0dfc1bd8221077508760ea8211095e04cc33f86830d0a087406e80150fe613548f28f7b0176184c0b0806b1f3e224e17882ef1c61135696b860d0b6a3e7a0f5c0dd0c7a36a4ae4912323ca07ac6b78c26843b211474981330422129425781d5043a1a1434184b3108a1fcc04394a309aa1ef417582f105de25e4449889d23a647b463f837f03ce11d4717421d91264a9a0eac8450422125425981d5109604cc10e82af04fd149e86e94f9232d0abe018852683ab35f41088495096604cc341821d0d0a005401881d5108a212c13f421d82660874157855792d62f62157c845042212cc42584950266155c1578b8104ff300c5f58c090f0609fa2c8cb1d232d0abe2ab8845042212cc42584a5092a04cc2c88a29002e4bdc3f982af0ecd1d1e1dc846e8b2300c49b64557843a35f226ac6850d06155c00b421d908a04cc10884950966129442581d5043a1a143418e930fe6021ca5182af8ede09fe5b68b8517d630245fa94c321650846099884509aa343496b863b0c7a212c1088c1104fe007406e85bf0bca0abc0988a830b6a208c2c887f10a1916462c884d10e8d208e06e9435173516d68e292ce855f00c44b5882284ff21341088c110266)) (q (ReplayFast.packedGroup 6 0x21440208013114214cc3df84b9181241c4198412d87560dec026802d052e11947a485f30c0a050492384671e020ccc19f837d044250d46b6812d14f2041432f8040825b132c2bf871d09e61fb4a10402d87560df4110837b07ea50d46b692cb009a09d409692871e921814016884b04a61c5c38d85330cfe19cc224807f08ee15fc46384f30a863e4a016c3ab06fa0884016412d87560df413a822106f650d402681e303ae113c2348f01025a051c2f9840904ba023c18d885100261a244504409809a0eaca1a837d044209d40f181d706f611a409681470be610249a88d6d1e02101c1fa810d04a61c5c38d807f18863c7c2bf942109e504b6026812d0bb6094c38d807f0afe13da2edc25d011e0c6c78f85bb0bc2134400e8112805b0eac1bd840707ea04342048d6d009a4a1c92381411e92176c302825d05ea0c6c6218baf17ea2f040168bde855f0eac339837b080e0fd46b692cb009a0cfc199846708ca0054780924702823d242bf85db0c0a13cc15784950a864ab4903467f8756013402094851dca119414b4673820a075c772465f898e14ca2b8c9ef0efa33543658ea51b6a56ec64c45658aca15c436240a9815206046174613973e183e1d18f908b6b1ce42c8c5fd2545155e1a0830b061e0f5a286c40b116e21ea275c8b510f621e43259122890321041ab83550ba609fc667445f86f6476407282ef00d5115620b8bd4887f03bc5bc443d80262de21f1d07b002d0e965c28ff516d9049e09385e283ab08bc92b41a383464362048c725074900c68858b9280272114009867303aa00c404787f1087a042a018cb9b002619cc0ea83e31096213404884550062011c5b695fd0902386c21f936c806307540188dee88b31e645668832887f004c339962103b6386c4258091261211d4239833905ce0b7c175845f07424e8461980b501d2071a21ec5110fe2004c3398c7b25e618745349608884b1c947f841d5802619cc0ea83e31096109460187e9114210f409884591aa110f61f180130ce607542128c030fd24ddc4504425909a02445d78bc10b26212c5fe84eb18121dcc5fa87c10da210945c283531376282451d850c884b02445d78bc10b2607541f1884b17fa13ac604877317ea1f040098673173610dc450856b0c2a10f430f829b1cbe31d41e841d5909a07549b683e3087e2e141a9809117fa2ebc0098bc10b26212c5fa80470da23e145b689fb084a2e6c24081db191635143df8dd116a510960ea936d07c6212c2128b9a8a4f08b463e450d802619cca3c44d58f12451a21fc0130ce610fc0b48c710c6a185a21ec6d1002619cc1eb92ef07ea18d45b68615069613ec4dd8a091edd0756009867307c6212c426809109aa10f45d78bfd17822fd40238b850b261b445b68353144228d428681d5180514361a9916f1e462d4c1f08b9b06660e7c21c8470887b024426a80130ce60f8c425843d114221343f5831707ae0f845d78bfd1782300c5fa85930ee63c8c3688a3d146a2884505834b1ede2db427d95ef23ad13ae96f801289ab0f8c6048455ac16004a1f1d43100250d1e0eb95d684fb521c13e4013908a2134009433198062fd45628bea842312542d840138122004c108413b9962341c1a385a882171444ac9876d17b2006c15f40e7891255f48e840b98f924da2009c0130216039c04880b91bde1fc42888c230c3a304c0b18c4e817302e4ad888952609004e04882111736004c08580e7012210dc4258bf5027622bc45087e907c64db209dcc0917fa2f045d78bdf1806481c09d8773240601ec51e8a0b05f20cc21ffcd0b25010f8e0b48c7109ce141c30e43b791a6236447b892d053a0f8c1bac15507910cc63b98a9e802702444258b9b002622a421b83fb10f6507c623805e864b0b8416042c382c6337a15bc03d00722a6455b421d8eee0c94404410b8122042c10e8e26855f10647e1823b251a13ba10ec2f501ce02442e2821d10962fd4009803103aa04ea016cc0917fa1b442c9862316262b4c5478beb18de4b049158a3b06ae0d546ad802d04fe241c6678c96827730245fe8baf17be2c4c56985c5180604ec90392030ee6197c3318a3d121a282c4d991851edd0aae63e822d00d509fe331917e843b02442e2884b0026039c5cd83fb043908ee7e19344843b265c4ee8c4681cf211474980e7006219fc04882119096004a0b3c79b278a1aaa073c09101ce042e42580ee81cf059c21c86830cfe1974048884b17ea004c085813b0fd622bc19b80e71e3e20cc977941f2b1e575209dcbfd18122ebc5e08bdf1806480c66a813a83d711c423b92ef26120bc40c8841c821722a421c83fb021621f20b3cb9b0122105a09dc7c10b261b4473d84bb097a2c4c5478e0a826b268425f413390fa254443c410b988e183c35440918216024433988ad2b35024608580910fba211410881330c7e4b5c79f942f115e04ea099c133026a211408580910fba30946f4936c826704d4099810a826b21140858211012250bc09a8e9282770cf44194135821622bc9df87dd066e10e409a88390c7e46542e084df0b7904d679f806b066220ca095c475026a11c2048c10b114a2114108812b012250bc98b88af043a12cc25284af02764c240b386150c3a18fc96b833d1ae607ac99a8abd08e90876095810b285e22bc98b8091108a08444528dc71822) (ReplayFast.packedGroup 6 0xa1e1d58d6d0d52102c1d58137050e0ccc237831d062a10e47d292bf07fd0a1e06a8129138604dc354840b07560a1c354846d1f4a02343ff83ff184e14243b243ff97fa300c5fa8beb1b3e302a143c0d50252270c09b806908160eac00c816f0a024584143846f084203544e18019017a102c1d5828708f222a43438fa5089215cc0da882b0f7e0abc81a861f0b562714656888d18150c4e016840b01be02442f985ff0c120eac02683ff06720ccc035844f01aa04dc09489c306262144236c8a9087611ca227c3ab1ad90ffe01683ab1ada4a0411083ab009a0a5c016840b012204dc198825c87ab102c29e853f10fd0cee20580df012217fc30283ab067e1d0c6bf8d212bca46d429e8654805b024430486cb00590c4e25180190986197a016c313017a00b2189c0910be617fc30286090756013418984b909ba13642ed833b067e0f544578eb307990f565e08baf18122f7ca7186231aad0c4e06f83ff0626023c0488609075601342ed83d481bf04141d580df03ba3b921ffc3ab009a176c04580910c120f5636583cd067e0cea1e6c3ab009a0ffc14b4313812218241d5804d0626035400a85db025a0ccc36582971bba0cec2c588350a8613ca19dcbd100264df2189c04d07561a3c048860906260cec00986a901920f3403f8d5322650f36082804d07560504199833106ee4a0219dc44f012103261d5804d067603240354313809a0eac34780910c1204dc2ed812d17a218142f981310bfe182402680130d52032411d8afd0946185429e84f281930eac026833f0b164a4c27984a30085024608283ab009a051c6b887e30906038c06a81d70ac611b43478503019202441e680610d520c4a048c0c908da041424181d7009a0eac0a380e30e6202441c080191cd10f363f88313a3d613d42dd853b067601aa064c105009a0eac0a380d50ac6120c0eb846d0d1e140c06480e30fc635c402284c7092214cc3f88105090601341d5814701aa35c43f180e30192158c23681d70d1e140c02284c7092214cc8cf8019066612e40e480bd23d6045c14b88910aea08ac1bb80811bba0c4c03583d50a7e162c3b48bd1270a21147d280412056108c2c985610e5e0f347268b888a6701843548615200647aa281c5e3098a4f72236c563020a387c3f98563009a0eac082814701c61f8c6b8846d00c21aa4299833900d615fc28194d109f114ce3f98105009a35c41d5814701c6018435480d50fc60a5c9408201008608ac261853300d51fce3f1804d0e62132c27b857f00d61c461158339250111b604781050906075c1d5804d17a21d147808e2b08da4eec4714563809a158c7ce87310e211fae5e98bcb0d132f241c38bce8ac7041424181d7009a0eac0a380d51ae204c43479595009a0eac082848303ae1a3c6b881310fc6158c344468f84424cdc00b4689809a0eac082814701aa038c42786890e8a1aa44ec4689912239a22b1c131003e213c42688490d1a27e408b85332be50326082848303ae01341d5814701aa038c3f18d71081604a44e180c90d121fac035822b06724a0439887450ac61aa4098884d0d191a2626284c302631a24009868e819301341d58105028e035407187e30252270c205848303ae35c409884c70986006419987f301924a4c18c89cc8fe7004c03092bd13f208ac08b40c9820a01341d5814701aa038c3f181291386120c0eb84c300320ccc26284c7097235c43f98421087202047d28e8501922f246058c031cee2fd23f9c105090601341d5814701aa038c3f181291386075c261801906661314263840b025622a445b8850826301341d58105028e035407187e30252270c2058d710fd601ac1158e4306724a04398813125021fc63a28bd08fd7128c27a84f10e8615fc183853d10fd158e047856304ba13c49ae92e28fd3151432a47e38756037c3b1c1dd1e911c5e709812598062fd45868bfc820b041409287118e8a1b2e5e886a9802627e2350d4fb18151a166588ba308130abc22685aa855f164c5da41298442102c9c44125820a04a41d5804d024a023408481d71122491c157801f1d450abe09483ab024a075c7a480df017a491c0848105009a224404691eb0376070405a82af022e13d41158377097212440358d410b1214f429f952507b2477c43f938517a221147d284230082164c6ab8e4d2a510496016810502520eac02680e301aa037c0928409016a0abc27a84c50225102600f822120ea359400b8113099239a2157c0b509464c2403583390811041609483ab009a1cc41c0810514f2132c15780d5109e044a082c731075601349a78129020a07040eb80851e92131c06f84f709ea14ec341d309292a01aa1c0c25306660a5a094c12907021cc4016467f8996197e2bf84f28bc351fc2588e6e8b9b004c5e843818702004c227c60917a10e0602683ab0252176c30485cd089e0e04205937c8bb71cf444845cd867e1d0c940844f845e04a430483ab1ada4df43a1802c889b41c45e9440991c60cc6047808b06660a5c040846e855f0eac0268f4909ee13d40ee853b025b4c249a4806a808317345e2402d875601341bd802d052e119c2328f011e9217cc0968851009a0eac1bd802d052e11940a08333259635b4a1a837d04420cfc22684671e02491c7a4812d008229e42f98113003a0abc7bb8d82808318142f981050386)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c66f864d080a21f244ec3a31186218a44dd6292a92038ca0e92b6912f21e437b88958a82321a449cb351e022d42448c87d0c9a3cf2446ce5113752136722953e82e302340b8949c90571f145e7427d8b7216f42a187f681fb03f4200887d105609f4417c63d082d20ae200887b10fa15141ff801b0fe63cf40358f39016e4b423f9c065032e463213ec40110f621f42a283ff23220b94762806b04fa065c101918c88bf100422f45bb9c922eea07ec8b701fa2e3a22fd2f123c503f620088b70ac618f469980fd074e117c2a185598bfa16e207ec8b7116a2e444518b9f0ac621245c686610bfa18f469988b711462e7c02b80e5108e309c07e43ff880221ec43e8ca119be1ec40c69487045220aa04dc77f10d1020e72385a880ff34b43ea85590e1901163cd90d0804300841894015802a4db201fcb050d3500be19f87431db9008662283fe802b005404140199d421c3200ac84d0b7601fc69388c310924c8400b8015003200bc0108045007e4cc44178fed10c646ac1c983ad074642e457480fb108e026c123923f09ea25dc4bd8495196227fc6738d1314621fcc6f2482f909201fc69388c3002e005400c803f108e278403f8d27002e005400c802f105e2764478865f15f916ee03f86031a4d01fe4268017002a006401780212662211c04d87c5108e026c4249321266219843498701110e292474a85bb1c2601fa2ddc849264200bc00b8019002a011401f883d0b2628c44ec85fd0b761ce44f5913304f6470a03fc849264235843308017002a00644e08993110e357c5248d5b0ba23a243498849264200bc00b8019002a011401f86c91bca1ce42dd86091be646aa017c083109a1cfc03f8019002e005401f8891111a2ba4424932107462304431933113863ab44238045104a3d7c2fe8d27235628c4465802f09463e8c6f9887513a522463a08cc2911b223420b8eae911b42e41ca801700320054022803f108e026c123873f1ebe17f427a85b5235612544f58215023232aa412c603104921360098eae905f03bc75748258e7e4472411c7bf0e39207e7f688c321a60e8c431481d8e3a21423fdc5f721511fce84089d88fe31e7c94b47e38c02013478083b1163e023404591eb105e4a4c68582988f0b066432c47698c8a2642397cbb30c46303238cd31b08dd1c461cf92ca8d9715041bf94870b6e19520f2d1eb011a3e7435e86c503260792350c56f09ed1a3e46186031b351a161cf92e08d072bec0098b1a8ce7150c65f465f8dde58aa2f0cee7223d176e2fc8d8a8aff50bc5cf457d802613722b1c417171d14ee64d90368a67416400984a280670f741eb81bd0065140e21083d70a0351d45b944e99ee6303226ecbc917a61de45e644d995ba2ed2251c2af174505660ac945088db3034a33888688cb19c42c186bc889f4bac1ec443b9eea2924709843b17062df468d8b7e887751d45ca8b931cee2e6221cd46900d5106e3c2922e87ff21f43d18a0e87ab03bc5ea433b8f4a4d82138c2150f063b9a08cc34b13da27dc61588ed12e648fc138811906dd0c4e43d88790806283a143c6d9132908ee0868a108473070c09840c9a2b25092048c04d07560e0406485ff0be6181404840c989ee52bc2639324812300b4064804d07560e04094807f037a07140488f0100861c6c11d861d17a104a614b8295067208e2064c84b22b202447808fe901223c04026810500860eac1c0844903ae07040e281bd028202f404280d300d6037c2588fe7176e44c42a286191f4a1a1452386a08123010c02683ab070200b422d845d052e4a0403f94af038210ec30486050bfe050446380c90472037c0489485020b131c25384f281bf01ac66f8ed48193019411680ed25761c6c2794043809a0eac1c0802d067e4d64940825100fe075c02180c900ca0bbc17082ed045a327423c94af038210d421d88bb118a17fc2f98141017a03b495d80df0e3213646b340df8cb613cc2ba881d08421d9c94d841b1f4a222c5248a47149a3a7466a89e901be10245d840dfa0e24082064c04d005a0cfc1d593592502094402181d700d608e40489485098e129c27980c9068e11e40e08195028103264128fe681230eac06986728087019c034858b047212c43da857d09e500b61d5804d020a037c016873107024d3c094806b00860cfc9ac9281012201fc0eb814101aa032426394848123162c33f87e50a8620d2021c0910bfe182414380df025201ac2f98105005a01341d587310702181402180d50ce600542f08ee5099619fc11d84950a860c4c14b833b07ea04341ea8769240d0f56026802d01be04a4035873107560e0402180d50ce6005433f84950122181430482870bfe17cc3f6920686770eac02180d506f50c4e232837a80870a1c06f812900d600b41d5804d0e624d3c1c080910be6181419d8e6f0cfe0c4c263804286771cc425884a30112010a189c28701be04a4035802d07560134398934f070202442f986051cde19fc1898043945602145198043145a00844ec92d9052e44f400987bf06423c3c99843138122013401687310bfe1814737823b1c810a1e06f812900d600b41d5804d0e624d3c1ea844f01aa270c26384a309e504a601687310e2100b606f80910be617fc302860907560134016833b06261cf427484dd050e04b403580d5026e4d7409494eb0d05) (ReplayFast.packedGroup 6 0x32fc97582e305da0ba4280883b10663d6c3df81711b2a16cc32385b71f4a123c18688630ed60e4c35184e31002223c149808b14920ecc0f48e170a4246820b8c5410022163c32a413b908e2114459887910f6066462980690a3a31b4aaf864b0c82193c29e8831062204ec28680fd10360e9c431853302e21c140f6808d026e20048ef837c82e321144598879109219044238bcb01fa22cc43c86410c963e9428685010f7e223c524864f0946225c0b888e321be2ee20b8cd5b1d3a0e9c07e850d10f2193c32084a30c963e94636887b0332187c2e885cf01e212e47de8171017a37c45c5417186220df48ef8221050a2004042814102e104ee45988310f7e212425188451f4a0f8430f889718ea3bbc19f813b1ebe313209dd2631092211c5a28b6717522eec5f28b07158e2d345bf83952096109c09d9270968b2d145b28b4b16fa0e54123842728663e825a2d26310921b244de8a21132a32f44df8969148e223c9e0940b056e00ac24d8c7f16be2d1457b8b77072a3da482b909698ff40dc25c8f5f239131d60cc881b0ca61052629c8b310f221ec0cc83e100d6448c65f92eb05d220ec2c78c52911b498c4468b94861b0c3412e8801003e39c2629c8b310661efc93188450a02212462986551f4a17f443185bf07261a8c05e888f149225b41b68b5a98a7211c4598d9500c1225e3d287331166225a44ac89510f12cc65ba8ba127ce314a593cb2716662cc4368940a861b0c6c186883298e7100453683dd016e062422f49b1854a25744d8855498e3078c4628478944b1cd45124b4f969e1de45a54c65895a1bf257ec545238a2bf2365c1e30c0a1b1a0b3c79b09fa059c3654c5d8f863b222f6c3990bd90ab634d82ad0d2d31462b5848e8fd321f43f4887a963f104c58f49a9916e102c7e289a91e79313e8dd8891238a13aa622c0fb073239ac6f94c439cfe376a61ac739184625d42098b3c986722d42758c2d0826337a617c8791fe621ea365c6cb10fd30b643d887d0f62283a612c0d90109308e3d891a497b303a41bd41218736048408f81cb19452cf61d4930c868711cc23c830f068526a61d1885c92eb1ce406f48118bf222fc44c47df91862e7a3eec48f0ad61d9a3e3c7df0fc2005224cc9a916e1112e3e395cf100d110e36486cf049906f65f78bf916ae06de1ca84428233235424c8c3c80eb1e4c3ca876f0fc21d7c3ef87db1026205c3ae87dd002a06f40db844b00ea04645ce8b6f17ee2fb40db842108f20e4c2218b55075a3022221c34b1ac625d462a411987ba110c23c83a3181101d63ee87db0f2a1e4c3ae87e10fbe005422581b7037a205c409875f0f7e1dbc210807517de2fe43648119072620442218b8906a62cf46648eb516ad2cf65c4844317f22fbc2108b711d562d5c1d6949124b120463f087dd0fbe005421a8b9e823311e408c40758fba1f6c3ca8f3f0f261d743f087df002a112c0de875f102201d408cc3dd088501d60db881710261efc3b78421086a11e45ec9263023201d43b78ca507261dbc59e83ad2a112cf63df876f18461dbc92c8b3c98471b24611956907ce3842611ca0312fe315208cc39316fa2d645c283ad075e478459f8b231ac6091c08c4bd98f7e1dbc2108bd9113d30561a98e0297b306dc0e281bd0c3e066c9fd881501ca1132408c1b7102e204c3df8421172a10d423c807510220e8c5fa481196fe1dbcaa2444b836e071440988110f7e1dbc8e293fb102a0f842108c1517a62e3c22588630bfa11345ec4c1587c210845e9949110d52f6691c8bd4974b1d9c2b5876a97031d9c3b685390a292d8e2da8bb28a6714cc5b88b4317661d142fe908b11312d0e2cf84548a671d141d380fd10922e245e2908b108e3c044318bf9167617f4301853301de35647d28bef0d92314a223c3dd07ae06f422346bb8d7647aa58fcecf10f52c7620b8ba28ca7105c5c784170ca603f430f81b507f63bbc45b8545261e10dc5b08b1d10923e9258ec8491e022ed46fa8b2a961b18fc0774afd87b2507c0c6806a95d317e453485bd212a2b7606d8084959b16e42de84af21a62b1697783d8957b03bc5e54aa386963a3a54fd21318ba0212236c46d17ed2a6e8e081e695330af41ee4a79918a57c2458c4b3116129a695b931c94671be437b8231096a01aa518c0e5145b19242de4a2b85de08d2514c43507ad28463f687ef00290c56954831513d710d400a4159805a211c0ac89532bf22f420acc73110e622f445d88a9108e102c043839f109e0dec388837901d20bbc1108bd10c36185c29c8fff0d1615a47bd806b0a2600540ac918a88731f0c60140878112150c2a2918f0a720e7c21c83f5010e08841be884713d527e6395833f052127aea1e8bd088730e7c1bd837901ba0884043c439010b021404349e19492336a21cc0890a8614e47204089873e3e449848438810f0224043801493bb150c2e049d98f2e163441849cd81ca170215fc08b057e270e977843508e927060f18605090526a62998bc50c163144741499d8fce1f9400a49978b1e1b0a4c9d0c729da305a4c8c8831f4a34ec7ba497998121ad4605496b80262f3a4a8c2df0685238e1a98b76919717dc84c48ad995a30ac7a885c91fc1229e96b91ec8303083c004915b06d606047ea419fa5ae067a184c8870612222a452c3ab19e9228e39e8d249143)) (q (ReplayFast.packedGroup 6 0x65c1f446b7a262058c3cf87050ec218743cf87050ebe44c40b1879d23ae21dc0098f41002a338c35b89110ada381c42e948724a60e8c378881c8e0b284c41046b780262a143ce93d32b7d1ace54f85110c3a06340b5806b1632021232ac01310ee2a649fb445f83c6181435f42e1832e3b1431e80dd05c2117a2a2c40b12a621ec0cb938b19be0bbc61385451b0a4b3432a45a1907a21a42d086e48d4b1514239847103260bac035430f8816056443d4275894e02120f7c30f263504a639281591fe1045e070863f0b7901fe5cc8bcf108e03bc39083af0b6a2fa43058b6b17e61b242cf8609022a2c3c5678a8b069601fc66a8d07132a1a1c5a888930d1e1d1442488b717ba2efc6028f370b32166c4cc86a5022e401447d4117809a2dac08a8acf1516246446c80d103de0dc4094811729d61fd413a88e88d4b0824107928111b20ce4a6b88fa8d0f0d2c36483951c5901fe5cc8bcf108e03bc3058b6b069601fa305c3af114e038c203837a80ff291c5cc83af108e2f3c07785b517d2004c6038bf3022a2c3c567835d00fe2d44347804d0e8a21242548bdd27564b145df8dd92a2610843df8a1f194e0974094407f948e27ec4bb894d048e0e5430595bd00fe06bc7ec426d848e25344bb89fb148e09b40d795bd00fe025a305c247072a43fa2d9c9a9260516961fa8d431dd64c6c23c455792d6301a29ec601006218f402b80e12bf500fe33089c519623a746568cfb13ca05fc7658309007d14861a582150b49146e21b847289c74b5c2dc85bd26aa12bc3fb434189521d0420b85f9117e218c20b83b1074e0d0226fc5fd121512a63a2841709520ec41d383410062211c00984a9074e29141d68417119a17f44fa88988953105c42384a90062137c24c8013109201048159413270a167c2fe8863119a146c30f8869147628f451a8e951c2639cc5058cad154e301c5fc84e317dd12660189413270a126228dc5b90b7a12bc9aa84a50fee02dc86980850672013410fc21f0531137e20b84df0bfa218a26fc4df002600c420b84a9119a4eec42a837b0112037431d8ce1010912a626f84170bf2176cb15863310c649749aa80b70a3651a49dd8db30952021228dc417109258ac319935526ca176c2fc90d30a3618543598ef48a37323c2af804d2099137e20b84df2c56176c92e851b095e475a28dc41709be17e401887b32c5600d42ed863326aa207c0ca90d30d4a107c1d8850d85d237e226fc3e10026211c0189413082e167c81584df10d628d4656884928264e14020850d154e2fba286c86b147628f451a8e951c2639cc5058cad154e301c5fc84e39ee242cc2258a5489bf00c44239413270a105c24ccbed0062004c606859f093221249d94499980a2fdc5ff8ebb221629245238a4b1c26281c739844b14aa312a1d9c39716590dde4ce871c8683176cb15863329710c668738b96806300c420b41d3832a0bb41bb8414806300c40e9925d204d00c601881d38bfa470a018c63d03a62e5c18c88b51722003c5cc8013173e21245c68661092a4d540b18031096a337c9764319905e105c4c5887d0c024bac35b88f0861b1a7c7258df285c722d4450428b8632096a0f6c28b167507a60ad83de837b37445a34191a4822d6a0b8c007167d003e39f800e8277192c65f410fa7822eca007c00f1a4222cc087887d032237fc20792fb237a1e5444b902524c6211c9c288450a02212400884a3137629245cf88eb03d1044e05d8084821f2114089800f1a42065c3d68ec5188e225c3ca8d85238a2124087833f0ca614042518897108e04ec9c29263137629240f48532821f225c00787950f5a361462388491d8a044c41488171a42065c0c691c50f561dbc4598847021e0dec8e683a310b60d0404791ea821f3e94251861f021e05c49c286871f4a128c30f91cf0aae21dc1ee8453086a0b044318015003e146c2b986090972290c171410fa4c6043c1de855707b20f7421084530536218c0f68609037a0c345438b0b16d22f6c5de8b3310a62eaa171cb5f17422ca482f8528837b2dc45ab8bef17f24d4c305414397120d345b84113801e34840cb87ad1d8a225c8e287ab0226050c3f98b3d06f604ec00f804f10b612dc8934143801e1eb47628c471092225c3ca8d85108a211c6908197031a471430f876f037a128c7d28897270a22cc0a14113801e1eb47628c47112e1e5469087ab1166044c171430d8f9e223cac283d085c7003c3d68ec5188e212425188970f2a36144228fa5108e4e146908197031a471430f876f116616140a181bd0fe62cf41bd801f009e216c26884f4837b212425188451f4a211c0b883d907ba108414d82e3037a2dc2171c847270a21140f48a49148e26ec503834b16d24a543aa41ed908e0d2c5b341e9908a21247d28847111e2f343e78bca82e34e1493189bb137a29244df81711ebe54aa0b8d4492a363e5c24c84272885050e3298f010a6604ec93189bb137a29244df94492a36109ca218f9682770e9c1bd41139092128c6c288451f4a211c9c28197032606348e2861f092a360426f858509c6007400f88630fe61a8c09d81130ca6294c4c8413b88ea3d7c18a83dd24c62c9ca058b3082274e141d9814301e2044c0e091cf24c6140444689bd149226fc447953b21c9003e459887910f606644228847109204ec007854100d6) (ReplayFast.packedGroup 6 0x38fa008c013002103769528030810b0374042415f82be02120b2c1650109034e069808481af035c04240d581aa0212076c16b010902de05b80848147028c042401d803a03b20b7c01d02dd006e00d816e834303843248d38821f005c89881730f361e4c3b7804701760954424810f0d1e2e3a087cb8f089a1b6c4228fa504ea21a451a8cad0342043c0da83de83432efc2dd8bc4821f3e945e38a3f13d228ec6ad8e9d089a128c6fd85d1046e043c48e8e47034212840e78937133d09d67d2844d15262b5c5b78bb117c22f0c513846c846f3e9422684a3022a09d44348a35195a08dc5d68bb31c922ea213ad463189211b211bcfa51476043c74e8e91046d095605d873b0b2108ee03f8b3483df005c0c3c84517a902ee05d8845002e011c3c98bd516c22f2c41588891492385c5a3834b1fd5043e51f89e90d362f1a05dc5b50842061c4228047002e1e6c3c9876f0e7207bc0878fed10924f6405d9452821f011c0c384210e7207bc2da8845002e1e6c3c9876f0476180c2f8810e84771ce42da8421030e211402380170f361e4c3b7884903de043c46188630d46498cab78b78821f043c9ec41efa2621e749778ef707b240040af8274821f02ec087419f85760c7a06ccb2507322d02023c845030e011c3ce8dad23ae1e7c898860f07463b8c707837b0dea03643fb808507ba0f643b083150986124a0c3c017171d043e6068b8717ee2d5459c94d506a6519c2f6406187462e3a023c79b002e44c43c9876f008e187c8e2819706f60e8c2808b9f179e2e7444f87c51795011e00b879f22621e743cd87930ede011ca9991d30dea27348e08d591092128c03093092702061c4618fa5089a043c43480bb14762f146ad8e82821f30345c38bc316aa311459c40bb889a3e9425180bb2a26485c087418788f207bc23940bba58a113469a4061909214045cf8b9d017619747d281870aea01845e741878d86215435f40bb9092544c6598a4907c2356c59e8de2808f356442480170f261dbc1c983a90746473442d885910ae2e7c0238bcf00c215d40f2406197961f1442640478f361e4c5cf85010ede2e749628a49148e385c66a8b91172a370c2c89186802f44c400b80470176061c0308b0d1b8e039437a85bd10b60df20c3c8470175036e210847281771dbc3c991310652005c02385d901b6004c5fa8c0318162e145ef87c5183e291c66a8dc301762eba085c72f17c5036e2ec8013008e005c19491310f3a1dbc4278c0b170a2f7c9c18f51148e33546e18baf1b8e039437a90a6817712cc6e340478216004c194879327fe1e7c05d80470f3a1e6c8d980db044612cc37d40db8f3e0ca405d819f25ae44c404280db213505463118cba8217211c02340bb808e1e6c05d810b108e3022085c0130216211c605410b8ede1e6c1948017253a28d46568847170a3d44009884f29c503ae78c91751ba648aa05dc84716d9011e009879b0f26005c194876f008e30146038c0317062dac92c8a35109232b49d59512808f011c009879b002e0ca40778baf1812302c5c28bf517be2db43e28623293d011e009879b06521e7c3b792d721b630246058b8517ea2db43e28d9124b1005e84080eb0f26300c0858393002e03ac00980bb0d521e6c3498329226205cc3b78c0915a6302c5478b13170a2ebc5fa8bc1008e1f145b6877b16a605840a88887148e292c66a8e730912201c2c98d5f242e18ac8764161a1ee0c8c786410b802e03ac5d78bc10ede1e4c3cd913102e6004c19480eb0176042c01d8c030d26164c6048c0b151e2c4c5c28bf50f8a092c0a88887148e292c66a8e7309aa122461e89b7100e357c2bd415196262a3c0098c0b0cd619a44818d9101cd042e07587930216300a00bc79f224a44c4aa1866f002e185c28981610109042e05d80eb17ea004c19480eb170a302c1a984271aba302a00bc0eb01761e7c8928329002644c43ce879b0f26550c337952302a21d8430b80170fee062c0c3929f1192042c11d825504524ffa12ac20728b20a2c98a87468477088ca83410ba53e23249c085ef27fe0eac7a440bb8f2603ac19480bb021614443b0823b002e095400982070452088c9ff423b82161e7c0a8410b81761e7c892832904760ae41f1867102150ae605d87ed27c6005a11dc2b90ff902ee84080ba833f144c256819e817703ac3cf9125065202ec04292130a2622ac32e866f04761fbc1f48a9d0dde1c721f4c329002612e46058b85175e2f0429d8f5081771e7c89880eb0f360ca43ce876f02c2449430b8675002619bc32e83e901b202ec08881df2702066c28083e1181232cc60543e998122db460583e917090f7e5ba8b5d1766043c1ef43e9884e0f7e1f38cb281d71e7c89280eb00362ba420b40eba26203ac42380ef01ca176a075d131108e03bc9e585db0f3e449486d80ea86531e7c89881630d6e0ca420b92d707d24f2c2ed8ae901b6469c54c43298026302c19486b30cea19c489881630f3e449400a861b0f3a21dc977879b0cba0f7c5ce46b3865219743ce876f0bb20fa45ef8baf1b8628d465680131816222c21095d317350f7e3b7876107be0f742108cb487d30ca489881630f3e0fa22ecc79b18110fa696b861b226a1d841ef83dd26e6071461c85d902610ca6898816307d20ca454c43e9a262058c663879f0f362a7c3598085238a))) (q (q (ReplayFast.packedGroup 6 0x163c45f873f0c061eb6027884710920792309c58f117e04bc641883a8b4f184c2cf87ad0c260bdc402859f0e72211c7f680ef109241c45e38fa30b4d2016309859f0ac51f66aa7843c8f5b105c5e946138b6a2c722d3c07f0e724e944e58a4710921dcc43a8bbc86c700c482180311fee317a17bc7d901f2184c5b882f714763a546008c07173e1a3c4618b570d4e39b45f740f98f5a2d5c07c8bb317c630046038c0d0ee6184c5b888490b4e2f1436883628f5b184c5b88c01180e0bdc51d8e9504be39b45f785b510924dec2d3461385ee28ec7098c01180e211c5fc93c316ae35643d642f796862ecc17b85f90c2620143d98821173e207444e48218c2620143d98b4317660bdc2fc8b71173e230c44c881d89d22f52402c61316862ecc17b88050267191c45a84152c4e32dc099480585ee2d0c5d987f78c8e22d4b1390f109d6150c891461396862ecc17b85f90c262dc45cf88c31132197c5ea461396862ecc30982f70bf229a45cf84070462505a17bcb43176616d46008c0716861f64606877317c62ecc58d8a970aae2fbc7528bd50c3e18a431384a916ae17f42dc84951ec227b44f78a05143231dc63c90e32a82201c27d88ff00b615dc4ae89b309fe002c17b83bd23d103e62da87ac81eb03e407a8c188feb22745b847ad89522f5232aca171789155e42385570fde1eb40098bcb0aae1fbc3d680130ca9155e2ab87ef908e0ed23f1c66122ea1a6c4028e911476370a3ecc03117a90b1e05e82c68f5b36345fc46558f822f32010c8b5004115fe1f385f48ab31f6c3b3438f984a044a1bec37d10ee185c30d856900290df60b48c6085d31f0c57c429186fa08c461c837a845719842bf411d81a2002408e40d98456292406c90c48457004c5cf80ef0fde1f6206cc013173e03bc5ca8e171ab60a44b158b910cc2156460892d7164a03ec7c78df301b20e9c3a2822b13e20de45b982e91de24a0a06ccb4101b2091c55c42919d2a2e540098b9f01de1254148861f0b6e18cc31e8b91173a19842598b9313ea1fbc5238cd510da0f841bf820919550a465ca80ef10c2195470b8013173e2c9407d84af0bfa129403585bd010a0e3c1128b730f5a5534941837923a6036411e82e9006a0a4232ac0e50c7e40921c7c013095e475c1c781630caa0f621c7d1d700d644b49dd82b1164a2d0406c850301f60e3a1e3d5bf078e1f8a3f7d17b1eea222c50f84212b7e1f8e28587970c76186c2ef80ec8fb355545cf47ad87260ea4aa68b248e5f1eb4208cec508221cba3d6c7ad19be039420985c10dea0dfa3d6c7d90f5a33c23ecc5c10f5b12d4ae4472f9d8a08c41bf8ec50462194466f85b70df91bc67068b948ddf10f4aa78b9e8cf712e471445ed87c20f9c1eb843c8bb3076c00a45c3872a0e6459045bb917e17e4431457dab3a340a274c0352c551376aa886ef0bb2219463784dd0afa3bcc397867b1ebe21142fe88490b7613a448585ed169e170c07d8247247e25dc70b8687149242ec44346ef89ba21946378ef3074619ce2fe8a8c89bb2194637867b09b915f64328c6f0cf61374432857d09d23bcc637872f10061eb433986ef0bf21de43c7890b15962d3c2e186f104db0d2c10a868704d91eb64328c6f0afa13a433088490bd91eae462833f0b1e369a397c67b0e5d1e5695b8d8e8de31bc42ec477b869633942fa467b90ca211c63746778cee19ec00a4081933a020438e475f811250d40cb865a8d031a0433e80148e8f20cc7ad88008e5f2f943bc8bf08afb21942be4721aa9a1c1670c8cda8ddf211c43286ef09b91bc61d191528ddf1bbc77985f91216013c460876f10921cfc2c7882506c215bc41846ef90ca31bc37783af17251bbe4328c6f09ba18047798a8d17251ade462899d1b42267400a833710650a1e1aa82868d6708844fc4699933a20d214fc29f0a4919ce5eb877917b5192630291b08c1f19ac91245ed977a1de45dc45c394e2170ca098f5f18dd137607784dc8bb31f645b245c38b862d541cc8b388b872d3c1cc85bb96661de459745b3867a01aa2d3c8471579106e47b841b042e1bb22c8cd2d0faa170a2aec7250d5114ee0f188c5114907fe15481fe8a1b1b842d3443d908e10f2100c201046510fe3348cf8887b10f421f44898c02494221ec5b5087a122421f853b16f617e428684890a762dec21f85f910922dfc5c48b7d167e2dcc45f873f10c60e4c2c7824716ee299c5758f5f0d322274a4184b916b2498c9a6923e8a7721245be8489087e14ec59f855d087e2e2424488490a762cfc2fe8b770cc2003c5c3880316fe2df45568a3b14923dd4546839307462d6493194390d0e2664136455d96fe2e2470b8d5b1c2656f42ae8f5f16e515761238b7714ce2bac5919483073214f6240838c8a7717f4286c90b16e512265bf940f170e2de406e8b72882b22d432385f90b7221f4339887883a7180408b83b1006214f48e18057184e074c20a80350a190bf61078489131d073e2ae82fd120506960d281ce8943199c9084489907a210480d4119a0fa1b9c372820f023111b68988a32889706ac0d89456887749646d294fe8813179495143e9846212c49c043e38bf616f484a80d687bf220c21d43299ebe1f8a18ac00f0b650ae62cf840884eb0e1c8754255907e44ba11bc6c9089502a601380a8836b004c570416b8026) (ReplayFast.packedGroup 6 0x544c50f82c685c711342518a491d3a16ac5d141df808e02ec20b8021008e504c3f78fa5089a38ec5e940bb874622dc18a404780421ce402385630176169c0ef8849082e211c16f8fa5089a128c5e993a51492291c6ad8cd523fe397c7cb42df8c0622720f7c0fb1885077e20b8847017621245b08bcf09460d2c55e8b4722de2f3205dc4170ac607bc39c83a320ea211c05d86f90dee08c425884a72612077c03541ef908e1ce405d81ee8523057c1ec41ef85221be2023c84900421ce40f7841705be011c1718bc717462ed45e78bcd09b2310a171c73903de105c1b182df8d561e6c148ca510dee1f743b54233949a27a45248d5b1d3a37ec67791a9123a415c3818fcc808f1ce445a8d7b008d07be39c80fd03de110401841ef8e72308c4ba841303de0de4a43885710f907be39c8c2312ea104c1488c330e7203f40f78c35109208ca148c3a3116e15141bd4233804214045e78fa51a760c620f7c6ab0f36477c37b848f0962129c04780a100fd008601088470b6a0f52010cb9f08aa17f40108b7103de0bdc11992ff181908ce0108b7108aa17f40f78c07108e2fe45ab8bef042a1e0c67e8c59147a49649d641ef8e7e230444c4021908e00845cf40b9875203bc45380e31a9e44aa010c84917f22d5c123802117de2fe436481ef1ebe0bdc4d48c0d180e08cc644870b24661f245f186c9181a3d7c6038783052235545e28b1b152e02e41c1848085232f149158bb30c162f5205ccbc517c62c6c54b8c2b1572355436480b904fe03fc6678355144108ce3c18bf913da42cc24a8bd5182203ba0f7cbc507462fbc5fc8b5700422f8c58d8a9716760e6407d824707aa17f45468c0705ee26a46068bd50f0602e44f68cfd2166082424a83790b7218ec98440b9991230ac6aa80b90a790796071829083bf30940d341ad9c9e2dc20a1c68713f504ce06b85bc825f2a244fd40218fbe211c5fc8b57025e2fbc36480210e7e301c17b813316e2091c6278c0d0f062e7c4248143087a0d4c1ea889b167619544bb89ef0dca2f5424a962a8287180c1d18ee31dd60fd42d2924f034e0f7451481e301d246b400a863308c904ce5cf80210e7e0bdc87c8c07025e2fbc4238bf916ae3034a3581428043211c5fc8603008e22747f6802116e104be3018739025e1a9c3fa8046825f211c45f813305ed008659d804f16ae1c0409783bd0042050c39f88bf102220943538bb3097232345f74143981a0d7417b9471026707bc39c8d2507a90086007802105ed04be3808603025e303445a813d17a904be5cf843d16ae0d7409981430d4e2fbc755946b0ede301c097873f102219e49344143872a091c1ae8143087a19544bb8d070d4e2ac45f741339186001a03fc7670ed615ac28a40478272180c4228863008e01fc18984eb0ac901fe4238139108a2e3c07785b5068901867c387fe808f04e4023860310c658a403f8589108a211c351806113ea2124422813d0fb2008497593850f6e04cc5ad82e50946140c4b8943e827b262c0774061908a04e405d85a716b60b8c039843c808f01fc2c4860310c604e44228047108e34f40d683450b6a03bc0304047a38a013c03f85830c0604e44238d3d1092011c27a84d1027a2a0c05d8c2d12b504f600f91c5108a1fcc515837f23ba191c1a24047908e47142c4884503be04f432b8047112212dc52d92f883bf471400f84a7094a1fcc51591dd06fd04f6423813d0fee30cc6c0413d8b06162409e85b5017603bc42f8658827b1ecc97c94c50a2a2a5203fc6030f5a211c09c807f2c520794422813d173a077c08786ef077a27d49d641df8b4e1eca09ec60310c604f435e86c70d5a077a09ec8450c06218c42481e50726471450786370c8e193479e8c2d05ca128c2818233088e023c04581d90d2204f43624233a70a10f460a8b47048e2f2a0f2c60310c604e411982df0d7a1b1430f86ad09f213dc246884703b221242b3856f03ca01fc29b8647190e360229bc61317390b7e301886305be013c8e6813d0d8e211c09c860310c6211429b83130acb1f6435145378272211430f807f0c062e7429b85690aca184e3b286f08a6f2e7430f865d10c61a8caaa8a4719aa52b443686f107c243d47a0801485bf180c0ef42338c06218c09c884505be13e402791cd027a01fc363861f0c9614dc42386ef173a1a8c03486f123b627d411989fc85bf019c30188630a824d6c35e8ec1027a077e7ce81d98c06211c42491ea82731cfc45f858f0c2604e40348543103504e63098139100a180c39f88bf10c6163c16f88eb0d7a04f40ec81df1f3a209400a848d025e1ed425b42df8c2604e4301873f117e2014b14858f001e2114423884901de1e1432c806503be206c36282df0f26205c997856510010b7e032881b096e44a416f801f15e2023c7ae93d319050b7e32e84a30d22022c7a0932f173e1efc16f4613a4ca22fc2c786030e7e218c4029127027a1b142b6865d0d8e04e4b148845108e21240778f770d46128c348801f011607140df9001265e1efc40082df0c261e5c8e742df8a022234b084139900a180c39f88bf10c6163c16f85bf0272449a16fc8bf0e7e212442388050c06218c2c78845094a12bc40e8825027204f42ed93190d8a0b7c40bc08f01161a4216fd32f0aca1454a498801102e0b7c3b5481da236023c2b7932e900b)) (q (ReplayFast.packedGroup 6 0x43345f783c90856055208ecd07069a0f9c1b88cd510da060c92c8531004e03e42758995023a02fc5698beb22a24a2208ec34d19aa496426e87491a0e0f9c1b880f917d633541f3886d03064964298802709d626141a68999131e238447f892f1236257408e837522f907f61de835d19aa03e4085880324b21dbc3c183e710da07f42cf853104de3c8c27589851a0e0d345478bd117d64ffc2ae86f9041227241b8818311c223fc48d895d0ac107f666a84eb01f22a3c0858803175e039c4aa89292416302c1f3886d24b22614683834d000a12341b885a3018a0dd44ca81fd078912360148cd524b21e0c1f3886d0a6209bc79184eb130a0d3447088ff00f224bc4a1895d132a086c24680b103e6547a1baccd524160f9c4369259130a0d342d180c5132a05540d484d083fb10a421581fd06e91346a7f93b70a2a07f2247c5e729fd12361f3834d078a4c7c18085e6882f1b245dc418795a62a3c60c41338e6a20c2085c01301f22f4203cc2db265a01e207cc187082e004c07c813317de33542478281180d03e60998d0710ca042c0c380130042211c07785f909a2123407c44d1802603bc3008b3b07ce043c41b82090a89061e099818687670f0c1e481a9207d042e0998d0719aa0f9c432834d108a008439d889924b221b43b7861f0df208241b880bd173e16f4461810a8267341c66a83e7069a14dc1d985f902660db405e90330b7904ce1d98133118614dc26885f9130a33541f3835d0726218c2da8427072e53fc11d829b159249649d4861f0ede1dac3b3962709d23142099c4d10a6e0ecc2fc8d0719aa0f9c1ae8b9924b221b43c1876f0c3e2e4c84a856300e61cec37c8191044604ca2b1c35d1922082437c873b2a9d134629b83b30bf2341c1f3834d117e159c2688b930e66218c1c98c9106da082405e856289a30ecc29b85671a0e0f9c1a6857f09a22d022bfc5f906ba030c0c8836d017a362c5c74567876614dc2fc8d0707ce0d344858f5f0a4e32441b68209017a362c5a38ab11792158e2fc8733145a31f2293c35d0b8642c21d9c5371a0e0f9c2b185271722159c5eb857f13920e545a4874109120eca2bfc21509be2d22293c5270acf16d429b452799aa0f9c43692590a623cdc2b1880309d626141a684dd0e92149c53f8791084e4332293ccd524b213743a483e710da14c479b85630a6e13ac4cc852714ee2e3c47f88e112ba246c2b3821509be2d1a2b3c59f130a341c1f3834d139215841b8452799aa496426e83e710da187c29b8d07069a149c46b83708a4f335492c83e710da187c4cc87490a623cdc2758985069a00a410786df11fe23844ae892f22fa053430b865d084e03dca7f80b10a4d15961cb8a611ea1158e27589851a0e33541f3925910da14c42b18281133236d45ee823b151618a447f88e112ba24bc7688427072e53fc6488ca90a4d158e66a83e710da4964298876f0a6e167c2758d07069a158c53d8bd717ba09bc001873b1bad158e42385370b6a33541f3888310da18a4275898517ca29fc5f492091e4609bc855892912aa0f9c1de950f1da2109c52480ad29fe385c941824904960a9a2b0c397023915161cb89c88a6f105c29b453d872e034229bc84709d6341c66a853717462f245e58b8f0a7a15142bf8b2a8a8b29dc5d18fed10921ccc251950d179d14f6432844d1c9d14de5e583e7069a0e1c364899509462e3c5d18bcf0a6e2d1c2f8890a8a6f341c4f7821520320dc2293c5e70a2b01dc0aa44eb95de13ac5798b130126025468385270a2a324426f8ae3042a2c0c399884909122bdc56f868301f636e4aa645278a4e02f458784eb15e62c4c6838cd507ce4964436876f0f06187c58185371922082441b8afa8a6f0e5c56f86010b79149e589807100de01b402a805100a6341c66a83e7069a0db41b882090a2a2c3c1ca8ae3108e21145808b1b070e2c0c92c873b1ca514567af839715bd13d639591e689d7167c57d8417162513461ca8ab080f31b7c03c44b7896617dc2df4363917a3f4217cc337118a078c6388477238a4cca0d6c013096e008420b81ad108e180431992d7173e0ce417c884917890be65cf80210b8a073e3a2804d079a023c35d41ad802612dc60383a917de105c31e8c0d0f0618cc5f192d7059218ec01084a904be187c54b8adb0d062cec4238bf9173e0eb419c8849178a03ec3a2875f16e20d2c1cb84d113ce286c51d8871035a0d8c1f082b52ba6073c1ee84210af218443578c3d156a25ec4b187bf05f20c9c40441cf8d2e201c40786630f92073c8fc44d19d2a385c7838cfc896f105c009848f804212362fe848192162e7a220c4a51b9a16fa211cdb9247d104e96b863f0a4d0f568a180148753004c6058b630b3e105a1c1c16918b506d62898e4103690d8e1f7862910e10d66219948d0a16574a18cccd524150c5683d81310c290c4e37b8a830f710bde39186a885c71b3c1ac8a20858f18cc53941ad835a2e2203fc01f00fd0ae6176819500d5077e3c68a152b5902ee0238021074602ec461884701de0c543f540bb8042011c05d872d01de1fac20588b713522c7c3f440bb8746011c01080bb1092077c42380ef084601042518fa5057207b411d860910c60b1c05e81a707ea11a4a8989d502890b1e0208fa50ac20b8c72442b99f4a01040108df313a6356c6588a490572) (ReplayFast.packedGroup 6 0x129405e90d3016e0ebc15888630bda116c179820906de1bac1ca8b4a8ab721140108847109200c400885b500821984a0985fd09c601a44fa83a3261238ec1bd83790c3e08942dc84a50109156664783148a8b212442380111bda181c5558f8102c60df40ca90248a7b434c1be45379092211c00888450a6e01a428592af260e05ac18a8f4f0ada150c63d85c1183602da29bc8451092211cae98433086a0054aba85112a4d1016202882f021507a66d8806a80eb1dac3b68f3f00ea07a43e34447908a111ca0c83d68a67030c7af813881b7230439f83a3108a00845128dbf242e4c24035888b034e063c06d451b8c66004228ac3f51451142630291c889d70d4c5c244d198162e145fa8beb0d9203da232cc0317ea2fac5a98c0b0f8a091c21392b2856f078c2f982b7236110de0eb8109029105be047942b0e31006e457801307420fd4666843708ca24140eb816f003612de06a837a86170c2c4a8446587ea146a225c40b1fa657ea056c3c3079605e405642b78b1e4d8c17c867684f7078c3244037806e2b4a117d0490d8900de01b8847158d00de01b8ab710922b4a09ec39f08461cdc11793090f4e3d12077c5e513e500f62da80ee806f00dc55d403ba13a08b4762403795a6004c56d827b0e0203bc15b85f90c6600dc567803915ae0e1c84c8ac2807303bc2fc88b5027900de01b8fed155d00de07785bb0726176c05e803b006e00e401e8aa114ba047c42089d112410f1e45f80ef0c66176c2fc858f11d611940c783611d810ade38080ef00262b6c13d803b007a2afc33082b713ae276c6ad89ff12fe29246818acb1c922b3c2258aa11a2210840098adb007600e401e8f1b25062aa41e3843c889718049288aae856f004c56d8abf0cc200e401e85d484f71c0401d8039007a2b4c2258ac30d92345c4fd8a0113de26fc15b8ab31576004c13d8adb2c562afc33085d488971ce456942b78b8a0ada1e4c3551bf9026615e82b502ca056c284806a8127022c223406f900635fc03740718e86479a037cbcf001e2f42036c467052e0a6412892d280ab2874640876680a718ac7d4402580a20094822804a80a3014c028805500da01bc0388b1308962c041e48b1715f61a0c07780930bf2420427584d081272c4c2258afb01de1a0c25b8af700da01bc029807100a20154580809315c62bfc04c951113c632b46ec87c5161e137c57744eb9626024c571890b15dd13464af8387161d12de4248b12891f231423a883903b6161c00a448d8c8a277a1d9c33f0765108e1178378868f01341d581e3138247bc0e181c10f2a0ce41a343b387564a4a186c3fb00be2bf443d42df8e7a4a8a0afc15f00d502663308682812b1cdc69140939626024c1d98b168127112c0498b0f00da01bc029807100a201545808afb0d0603bc1c385b51605024e577809915ce01b4037805300e2014402a844b1602024c04a8f5f10922b7c1ca8af701f6091c211409988962bbc1d1809501321cfc16f8f5f10922a344228aff15be2bdc2fe8b1b0cc203bc251830c890312942dc44558f261562225c84716250f2658983b395de037457d43b185f60c9a1d4c02118150dd62f285bc85ef427c1208d170ab612fa16dca7d0d350b460ed86b90f8e4ff200bc0171032087e15a83dc83fb0e7c6a141ad802e0bdc69241a980d64adc680410b82c60df2010c02102161a3c5cf410b908e042c5f783a917a9042e010853317aa06a46038c0d0f062fe4364884908aa042c01081ad0b7216f424a86e513da31646158a3d094a12bc10f81171e0207f403583391199087e0108455021616e42578b9f01122dc4357925908422b345c441fd8e8a0ec408b804d01ae087c03541a980421204085c5fd08a902ae2fb91b08053042c01480f9181500a607c8029173501e62fd85ef27d500a607c81fd15a60b44055802909d6261466a83e724b221b416d853106ea109ca7f81f300f2097c10a87910e9e02ac0148cd524b20f9c436853105b613ac47b810b069a0d744ca8007201e440203cccd524b20f9c4368531015600a4275834d00f206a44ca437581f207f460189851a0e0f9c432834d06ba0ef40b9862902f63cac5ef83c5072623140f184211a6d06a60558cd524b20b6c1f3886d0a6213ac01488ff12ba23ec4a088e1125e26141a6821b1b6a45f4058815500ee06a424742d183fa03e46018cd501f20b4492c83e710da14c40558029021613ac1a68b3717be3cdc1ba8079132a02ac0148cd524b20f9c436853105b613ac470892f01f226141ae83bd1da202c40aa80ad089615921bac35d04be001a168c0f9166e0b4407c83e7015608545f58d07069a36645d7839b06da02f425b42d181f22cdc1cb8cd507ce0d3407c8d07166e0db40658baf05a221bc30f80bd25710b465a981838ede1eaa08ec1e318e2161c7ad88391eba471440a40ab9a0e0d341f38371004e07f4275898519aa496443685310306047436d80ab05a223843c8892f132a1d3c1d942d1869a335408580f9130a43342138c0a8157341c1a683e706e23354436818324b2272427589850b4602ac1ba82d1219a0f240d48155125a246429e43758156168c0c18531004e238448d853c823b341c1a683e706e233544368183004e272408e85a3015614f466a83e710da4964298810b09d626141a68917123624a4470899905a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10160288790846700dc11940f5806e014407a43f180a2106a011c03700a2008a136c03704d904660288037023100fe01b803e82430144090418180a20602156c03705590f7e0288037132502a601b805101510f1e01b805122750ede0288570872b014401b83b68707014464f40e780a2039a1bec05110a50d6601b8dc8868b00dc7e5434180a230ea194c0512a190bce02883f0812f00dc04b42dd80a200dc46e42c780a200dc6dd428b806e454213ec03700a243f20a7c051006e053a13ac05104e9096e02882dc84ab014496e422b806e01446744207806e2b920f6c03704a907a60288cce83a700dc83941cf806e403a0dbc03720f906d601b905a834f00dc02890c6832301443174171806e01447dd416b806e2c1209fc0371b8103e601b8cdc801b00dc00640dd806e235206cc03711b1030e01b88d2818300dc0288c16817300dc0288906816f014401b890280fb00dc028890c80eb00dc02888fc80e700dc028807c80c30144470405b80a223fa02bc05100b5010602888fa807b014461e403980a223da01ac0371f9900c601b88d0802f014401b88f8802321244238011108a00c428d85db2c5617e400b935524ba05a401a827d05e20bbc17283d70072197c84a881f016e4d9c1034039ac560d041459583094a03b201ac849108e0044018962b0a36005c9aa85f90bb613a440f8039068204e401a4039831242545348d77016d00d64238031007221144fa8020802f211c0188039108a008401a803d002e1a3c4fa4017807a00c401a88471092146ca9180110bf258ac2ed8039108a005c51880410bbe05ac042850b00d60894030904e80832114423854300d60bc4177837907460d1200bc03d006200d442388490a36548c008962b0bb600e44228021148a01cc21e82c7002a0aec9b980410a8601ac17880172b6a310418e8ab48083211c424851b2a4600441638015057600d42ed8039108a177c0b5940321ea0d643b3850b08620ae403080b6807b211c01e40359092211c01a80c30e820f1a01ac5331092211c008962b0a36548c88d804f104900c64238849006a00c411580d88063014401a8849108e00442fe80b9006216d44228021008201d4007863d00ae03049318501287a074c96285110322434c524861712da385c32e813107160e245ca8b8d07be06745318e3480eb00d44248847002216d4422802113ea01444238849108a00442da803500822d6c1a5874500620084194819117262e445358b95171a2c9411586c901f615940fa843d0a8a1efc3e38dd9033a292470b8d5b13760e34922960e808300d44248847002216d44228021008218f44fa8849108e004402092d70062211431e8007087a0ad430f80350042181c03a87bf0f8e00cc30683e114de108491c8b9c808300d44248847002217f405c80310b6a2114010804113ea030428092c516b621144238a47172a2e4c3438170818321244238011080a07a2020c849108e00442fe85bd006a00c4422800f000e10f42a287c702d24a6c21840359092211c00885fd017200c42da884501ba00d40208007087a4bbc06085bd0a6e0df4869873f091103060188849108e00442fe80b9006a03742da88450082001c21e92ef070656d421980150a221084010861f161a4b5cb0f9593273a29143df876f113e2fdc5f681b716a9010601a80dd1092211c00885fd017200c42da88450042137c8a480412056198406092d70672073c0f680fb0aca10f497783832b6a10842198e1d002a385cac98a4922cd0306422802101ba211c42480110b6a00c426f8041205619842fe803522921d142dc85bd0a6e50f421e95130a22109c5248a47174e385c07c804d296100d64248847002217f405c8089006902e631d8d00806b211401080dd108e212400885b50bfa0e8c54680412056198405c81ed0062030421e8a59108a008442380351492385caa68399169a2d2c1c38b508183212442380110bfa0e8c54680dd0b6a0fd47718537034e493c96b85b707ba0bbc11281b501d900d642280210cc2212442392c52a2637642108ee30f7e493c69740319092211c00885fd006a04fc0608847027e212400885b500622114010825b0c3e0bca12dc849108e00442fe84e300d216e42de9355094a497405b91d705620894223413f9092211c00885b5006200d439f85fd09c62114010813f06523d7c0038b7304b60bcc30f85590b710bce26e8869171a28d4656846122f5096e39f8849108e00442fe8845011e16149e9825b1906423417984ef094a03b4158926d2b050bce2c284c30ade03b441a82ef2b0504fe01a873f1092211c00885fd09c601940348845027e0cf4460890b009e001c21e92ef0706079c19780150b0a1a8441c413f9092211c00885b50062137401a873f270a17f4422802105e628ec51a8e95195a45ec32e9391027e396a115cb9104562e3209fc4e300ca110486986170c3a139c09f85b70abe13ba179c86910d6187c1f0949b0a7a16f2018c0350062212442380110bfa16d4422802117ee4ecc5f693d1110e291c1798b6f0d0e2d544858b9c85e72e74060c3a3151900d64248847002216d424c88450042211c4248031002216d481580410cc24e945238cd5149225b474a87b3282612a42ab85fd09c601a49c2855b148a4fe40608e3b10d60d2c977861f0b7216f41be8495006a) (ReplayFast.packedGroup 6 0x337c2598b151d8a1704072879b0f5e17fc027810526961bec08988cf25d24ffa089c0e5077229440c782b921a63b141ee816f0a2e0c545e8401f8e464a8c2ff804f020a17f49a5840909662c5437d8d25003e08a4100884b08da1e7446380e50b8247140c9818d06f6044c12b81ad06160eec15f811084af095c98a8475077504169a584b30e4634940828e410abe0c1a100c72309661bec1148b151a4a4b3442f85c1176e3904042401f8e464a8c2ff804f09662c5437d8d2504024004528801f035a4b3442f846a835b1c8c95185fd269612cc69281ad09d21c742658b8089d31fb4183871509e5139e111872524ed138e2dc85bd095e2b74035417f86160f6a07cc9e7147629240bf869710d221b407c852b04b508fe3da823e89bf0d2c66044d98e6a12cc2fb858f099a13e4116804e899b17dc95b9098801f0ed400790a0898b0cfc61f44c388de209c239409b8c4e026a083c0d91359007600e810688cb1b745234423884639bc2589308887327144b48ffa883f03644ac437d988a0df20b2c16507b1090e3e682431b5d0b862a880b72b810ace3828fe0846f15ec02b89b882871b240a18dd0828f05ac34f414593f6286468c8f03046e0374834412792ae030208bc0c5019a0e9a085c4651709035e2058da906c63f4497f8cd701ae042c9cb8ec5056a4c14639845705c235b2085cfd10f36309c3d08f9101ca022422b8a6d249e478a06bc63d021657ea03fcfd10bd2107c6d4836325fe045c9cb83fb1d8a193c31e807f056a049c06b810707ae117422b8144824f17a425284c5056618c48208439024e13c208bc5e9028e045c5bc42b3899a3b820a3c3bd022e0d8c15983ab009a038461381472bf62a9465f41478c9e01fc82084c30c62051c25281068987035c2629198856736a41b1800681c3038412e41178c7a045c8f495fb0a1632fa0acc40b02b221fa03fc64f1d8a18f4159807e84bb0eac3b141bb84ba08143f087668367132c2c284f6829306cc0dd8148852f111c25f4239852a0b9c14b41b99f3a08e409881b9029105863e6816089531f2c06044a3a562222224cc01117a1124e6e784b5011112261cc8c5488d72c442e044618732553470c902288b732fc9cf444d8cba18647d24447934a02e2220c6290d3510e68aa868c80771cf43288cdf007510c604285bc883f21cc5488c268837102c52b4417a96a4ad220ac9ab01810f26072963d00d50ebe39a909c875b03840cd43a38da21f142a788871492291c7098a070e0e154c7b742af8aae0aba110c22103f90d868eb887686b706140c8434380222e6a186c4dd10d10abe21c8bfc84db30246da8bea8477007c04592d7058241ec2e091550a0e4bac0ca92ef083d0766076861a837b00d4445416d89d6288209cc7810efe00e2087c5cd29c503f64a480b881b70d6c5a940bb99a60dca010c2291c8500461e48011109200845da4047856601aa010c047108a004407e884901763e940108847178e2f2c5e980db089a2e8c6fa8b2b1ebe2f3c3e283870466221a06dc04701fa00445e980bb108a00844238bcb10923e942fe85b517920e1c5e78f5f1216149c5958b4704da091c52f8998808f00445b083a3008e19cc05d8011174603f4226884909462d8402383a3108a2f4c4238bcb1f4a3d7c06d8b2b179244543648c62808f03f40088bd3108e2f2c4228021179e0e1c5e48d590b6a011a07ec011021e0d2c1a9843d01fa2d82087c3c9001e2114424801101763e940108847116e05b408784a325fe04e40ec8557111e29245238e951c2e384c5038bb5179e155c25182af107a06f45e58bcd0ee23d8457c8f6314a9076645b813925fe003c8a541bd97ca1ac45f38601075e4f0c43187451695043e0b6800f002221140108847021e155c97f8bcf0f8a2af20b6c8b7108a00842108427061a10f2087c8451092004405d8fa5004249cc4478a491ab605b40879115176905b6423816d270a4bfc77d8ba882db22dc00880bb108e04e49f387391b0d04e60b6864f1d8a32fc3d8887a821f003c11d88b7109204e40b6861f021e2ca41d78c5e82db4cf443c410f8b3e292445b80110176043c617806700d225d2087c00f047622dc4238cdf0f5e043c3d88197032606340b683ad075e54620b6d1c5108e043c2cf8d5b1d3a2114424801101763e94352847906860ccc329873b089250ac0e085190b9e16a425c849509261bec1118112827322dc4228849002202ec7d28021108e4e147e2861f027205b41d18c9310ba309a0b6d44f17961b241198bd68273105c5dd40bb80222124423813909460f240ec800f21f228e42ab93850d1e02ec49d89ff037a2f2a05dc1d9001e04e41e4868f108a02ec008816c83b3211400883c91186008442381d9075e3d7c62f87ea83b3105412f83c90272004442280211092211c02781d9008e1faa0ecc60311861cfc2c79153104a07641b0856d08d61b1220ac3c900221a3c5a343a7818600e20c3c0b7007104e62da813882db0d2c5b04139830e05b41d385f902721cfc44e43a78e820e9c2dd41398272061a0ecc73f0b1e209476e856f03b105b60c385f9002221244238bc917962e3c5b08f5f1216149c26c8b47048e05b20c3c187079300445c74187882a004442280210b6a061c3448bd2830f211c0088bca82db1a1c0b64037806e0f22028c051030d)) (q (ReplayFast.packedGroup 6 0x18cc333866501523ac4210842d07b211f602880e908f6486407640a9908229245238e9d1c2633542d585a91a0621b423e80a88c671dfc77c86b5149a096c4f48d08864b0d2c29b85330a0a043c19291148c6313ec2bf462f8be201aa101c3dd10ee080a049ce8b0995022e04582030125187645d95a48c371b6c30cc4cd0ac21dbc1a186179176185643d88790be232fa1f2c3e50071184e2bf94db093118468168c8f2aca180a26cc5ff1a01133628d85190ee2130a1d7c51b0ee614620d0c3af03421ed49b043af89b213343d483ae8c1b146c265800f0da249ca305c34d1dd90ec6404852b10190bde2c982f686570ec41954001869e0002286c83f0a19026692580988c1301945fd44998c361262301c6170931180631d84988bfb190c24c45f98c2212620aec15d0931058e0b1849882d305a424c45078a0e12622f8c641093117b633a84988bbf19c424c45db8cde12622e6c6390931144e31b84988a2318d424c450b8c661262284c511093113be33e849888c7144c24c43958a1612621bec34d07290bde330837c8303002c17b400180020602121c42d04850d1e2ff834680db118c0364119a35e0462048c731012105be080816e823b231408e445b8ef2239a0d4c5f703510aae39b82aa822f01a422d4027804e045a049ca2901250f1e28484ee81eb34fc07a40c98e7a0322021c731008500ae01583c68b8701a4634434580560d12070c5ff01c106ce39481b28b77471435241a18bfe06822dbc5f70ed116d639e9158825b0e7c096432f80d20cba2d3c64f154916963cf91a48b47129c61b457f8c2a12622b8c619093115be34084988adb187424c454da6c212cc2ff8ad90f690ed61da85190996146c2618ef92b0a31e216bc3a909961f14299850309a216540e98963134612fc2a682d68023004485040db8022036a087c011021d09b6008826c82db00440b6410b8022042a275c01109d50146008805080f3004403c44d1802213422b3c01120c9158e0088978824b004409243a580220e922b0c01118dd157600893928ab700449be45598022515a2abc0112675154e0088a748a9f00449ff454580224e5a29ec01116a514de0088bde8a67004454745278022233a28dc01117f90ee600883b88a33004460145178022231a287c011181114160088bc08a0700445d7450180222db2274c011166d138e0088850899700445fa44c380222faa240d5b5093111b6008871681331d9c04c876488d717fc95144539a961262226c63d09310c966ad80f8854b4a9c24c420384060c9209bc1371535049e09382a4888f004c1d4443d8c7e1262009c013093110c67fe849881db03b424c42c394aa1baa068c0d106e10a3624c80110cba0a3443f82c30c2d108e21e8b8484773b1411d4413a07200e21e7c79326c10eee0068912862b041c27f42c186a2036215fc0291f5d0a4e8bb80ac85131c2438686d3097d0a1622395aa85073c0c0e742798af2433a11ac3f506fe0dec1cf823484ef09f460f425991524cfa12bc0bd1e1108ee24084e2844f1204218415f8b1e1cd441c4095867e0252099c58f0265026615d82b501320054282850f02bd080621989ea83d31e240c341d9867e0e7c23841d18f1a00f20d1c1a303a107161cf8422835b1624365419399c210c20c7c1e30bf6123498493d681cf43dc05b80e683131b9c1b2886a82df03fc0f4406380c602e20a0cfb106aa0e22089cfb1049904161d580d302810206128822309ce114c149401f8e463494259876f08124d2c95185fd0bfe007c73788b101021e6c898810515ba426c089842110960802089c1050e46349400f80812262044c3c9879d0f3612cc73792a30bfe17f49a584090df61dbc42588c702dd04163918d2501021e4c2598e410eba04120b7c18911622b7484d8193040207148e7850081031c8c95185fd0966007c58a8d2501024b3484d88b1031e2b740b78bb703b22f420c7c16f0e464a8c2ff84b3003e39bc6928b1501024b3484d90d3116239046e6810502263b1c2b583db10960f3a0b7c18f0842007c2598e6f11621c8c6928b1501024b3484d92a30bfe434c2fe934b08121dbc42591c7020a2b740358bb701be4abc2268b85035a2b540b74105803e1c8c25986fb098e041413c871c838b11cc1418474831f1c8c95185ff0966007c7378d25162a0204966909b21a617f4425818f00d62edc9578bd0831f007c3918d2509662c5404092cd213622c495185fd26961bec42f811315ba063c43e8105119e0a24142846e81031c8c95185fd01022f420c4c18d0312426a040c0810e4634943d2884b26964a8c2fe801f0f6a044c2598e6f116217fc20486fb162a1dbc2098227213619743458add031e0b04263825904762e140b781c50a06130c19f847504ee204c38e41c5835a54220b7cb6f17862ce460680fb0ac902063918d250f4a212c3da8a4f003e22c42598e6f254617fc2fe934b08122c5437d876f0842080484d8add098e39040b780810a320714113416fa856143c0b742018c3e18fc7d28c0910d206b651d8a351c2e32b444586ae822706548e2909a803f1c8c95185ff0bfa4d2c25986fb1a4a007c52787b5022608a4101884b280e05be0b785c1238a44120b7d0d305720f72089c7231a4a007c3da92a30bfa12cc8008dc717a1007e425872308124a8c2fe8d25003e) (ReplayFast.packedGroup 6 0x24281851b1106186c3b78003084604bc1d785190a1e213c010412f8152186c28d801b0012000c211884f1006140c29b85330a0a043c2c9812f0016278c0ba81bd006a1a5c848830905c105d63b7861f0c46143c30e8342801732b4510874b110d000e001861b098602a4441876f0e4a002c1d7850f0dee05d4293889482eb186c26180a90e4a1dbc00583af0dee0d5c287888302ea108c2a285410bfa01aa0bac51b001614643b7861b001202a41d7850f02ea130c39286f90eea1094280801b03e5094e026838083e7146c28c90e7149225b410485032112291c4c290550a6e14cc42785050b26310c08080ff050e0df2082c1dd020905d626183570e4a1bdc75b84210e4a129c06f840f084e0a44211400b8c36130c05483430ede002400d817508421c9421384230dee289425392ef001505d63b784c3084a1404281853702ea188c42781bd8a6e14cc282810f037905d630b850e829f1c943f38253066a1c7441a84d30ded02a6054834282071cdc3a38833063a0c5c1eb40a98ede186c26181030152053c1fd887f0bfa17c4035822d19d5053e30d84c300360024081851b0a06132c0548e070a02004429b850f0da214cc0a78a471d62496c798842d00fa02dc06089b30272482c1f780cd147628f44b690551376282c1b881d303e614920a7c77f0f0214cc66a8f85241604e401e81cf029e3ac492d8f31085a03020a7ca491c263c0a054c61b0986006c00481030022132c28185370a36108c1a18c1f148e3354054850f075e188c09e855281531b443b78c1f148e2a044c28a491376415470b84270a6e14cc30a88bb0a321ddc3ba84511da20f0c15082a3039e0364054814f0c4a05d42204451884e1dbc1f0887f0bfa17c4035822d022e0a6c1e58179015224a40e780ad04924a0a220c6650aee343a208c07d00a226cc26d410382060d0a12bc25725d10c7e282810f29c1040e18f84230a7a146c26586d100220024281801b0a6e091c2068421085e10b46658e751b96165c2ca85930cca27ec50180c1017201446838a0712fe26ac48f8525053607cc8b8850101b648fc5518102881b14f4265940d0a350c7e29e851b099602ee008954a8013186c261851b068602ec28783af0012108c00f80110996143c18f813d0a020eee0149284863f552c29e429f884e3ae2004c61b0986007c004400b8e3e0aac75b8290801302ec28783af0686186c261801b0a6e146c26580110012141408784451492385c00595631c0e13a429e81ef848e285a005c445148e33545248e130a66140479b8fe502723c0c1ac40098996143c3bf87810ede1714004829f0a79002626586d1077a167c299876f027a1cdc280831f00123adc05180ed03de2924523800b137507be4438eb10cba108430183d90c024bba005c6d10efe1e0466a8a071e6e04e403089550b3a122c243857c801314043bf87810b3e14cc3b789fb19aa3e1479b81ef027200240058914853f1714368850f0de627fc14f893a86770a6c8b8429f8b3e14cc0f7800900160a7a0f7c9ff1496221c333925b1d6227ec50386d1077a07bc093848b0eb507be36883bd0a6627ec4ff8cd5140e292c4438eb124b6197433381270eb6149427d89b30afe015c0f78f370a01049e1808126853f1b442ce83bb127226bc120909f1cea27ec3338665140e0a7c060431f895a1bda05dc3430ede02ec1fd8452858b132c28c851b278614f205dc3430a36186c261876f089a0b14265833b0a32108c43f83e1081632fc28084b50b821bdc37e80bd0e4a082406d80bb20450b1622683430c36130c441801b0ede1c0430a88bb10fe195c205840d197e103c2288467096a170416284d909d10b16280851b0f9e108c08a90d31622180c162865d1df2292470b8427072e36bc62b823d0a0a0c7c2b743578e4a3cd21aac01f09950c96427810e856317f4317425b81d2080a12bc87b0be24baa097c52b0a6214bc635917481531ddc3ba80388043200c08785050a6e0ea42a28df70c3e08ca00dc34309d602a430d84c30ede0d2c28083f50742336400d85f110fd006e1a585010c36130c05483a107ea381c3b78021096e336425586f70a7a095c2818841107e14dc28d850f075e188c00d83a9025e024a12bc0a909d6558c0e6c34b0a0102a630d84c30ede13ac1a5850101520734208850f075e07be300843d00d608c451182b12522319404241cd8152186c26184eb069614041fa835706aa13a429b851b0a661dbc699850f075e004c1d481ef039a18a409c80c308f6095c1ec84990c0615a4100425782c603b41148f890562288a0f7c65d0c061cd40b18a32839b146c3bf834b06a6210429b853301f2356c6f98505109e132c0088ef90d6a293412d89e9039a1102049c71f012502a61a5850109d607bc30d84c31c0e14f41fa85030a6e0d2c280876f1a66143c311851b0efe1e0430d835706aa0d4c27484c30a66004c1d48325109e132c00882470c6602a432e86670cca3ac4301842d08f907be28184e90c36130c275834b0a02381c29e83f50a6e146c3b785a90a1e32546b483a90a32095c42781ef0a09095e28c861f06961404420851b0996091c9e1846d13f62924658943f0be217f42d5842104ae01aa2d4c61f0a06186c1a5850106ae0d541a984e9098614dc28d85330f021dfc00983a9064a213c2658011048e))) (q (q (ReplayFast.packedGroup 6 0x143c1a18501072e13a40f1834b0a321dbc06d83930e4a0c5c0348339183a0eb411e82511112227c5248a470c3e385c66a83911e460fbc1f185010a660ea4281862b081210664278504862f44c466f811d00d6256c29c83168813164c1a580ff070a22245248a4720aa335414380c3078b09bc01c43a78b260d2c6fb8f111492291c3168d5b20aa3354143905104de03fc1d343c38a6e0d0c08e806700ca28e43dc85df0b9a0e6e284857e823b1dbc06d834307260cfc39b87a50f6a1e9c3c980130736140429b8397023a13a21cdc3a90a36036c1a1833f07261404287839709d207741d6839b09de213c26580111d621b4444f8a47065a187c01484fb0ae2058c21143ad8842109c23792ef08450e6e349810f0a0a222c6598a4707c20d9c1f38cd5145e108c434850302c6187c1d6435780d60cd60b18602864b029c18dc509062f177c2bf4311872a15fa00ed24900390ae62f9814b1a0a126420c8fc309e10aae284876484cf0ecc3a1833f06360f343f2804284b31d0c19f808f0b0a1a641e64245917a283c36342418b62125400984f120260ea2082c04d094e041406441218a16232a07ac01f007612cc299851b0006132c28c84e90a0a14f41d487c1073609641558a390a6e043c1d184451cea56345248241048a099c4928e131ac203d409042ab8622170212cc03b0a7a007c26580030a3602f412c8a390622232a12cc5190f820ea428284e90a6e043c1d184451cea56345248241048a099c4928e13023e358407a403b803e12cc458873d05220aac3fd803b213602f44518c0f0df61dbc66f87af04120ae456e83170a36132c28c85010a0a043c36887c1064a09641d493a51492291c4b68d5b140e1d4c27d8fdd06de12e442085ce864b004c293887c862f0a7c39e84b3181e0c4e280839709d10aae14f82ab062e426c869873d0966228c189853909310c5e14880130623187c1d4850b05db146c28c850f021e3c42155c73d0966303a14fc73d08d50a4639e840883e708041ec41f18a2615fa09cc0ed0c0504ce2f68996825f19742bf40f3867a029e28885cd00d5027e0ed899c812b17b42ef80148013231404a400380061dbc05383430c3228e428783af00120fd439a809f003714442e685b30035027e39a88c50152163c099883b062200542ef856b0afd002e100847280130d0c00180a70c3228e428783af118a004c1d4812f0a361dbc280834b05da002428885cd25de01ac19e801b0e3e1cdc265853d048e002c633401b918a3d6c41d820127610026280801307520d0c00180a70c3228e4287812f0a361e041d783bd0012140c299876f003609ec27485f512de27fc50580a901e61adc26586d10ef6164c28285db0c060a4404f8d030972556a079c73703e5024e2c385df0d85006e00983a9003610bc21684210a020d0c00180a70c3228e428783af118a146c299876f07c20fbc09c80b70a92024c0f19067002a02a60b485ed0c05024e4628093002a02a40ed83b908e5024e009833708e20ee40a7810280371dbc00180a70686186451c850f075e0bb4280834b00260ea4097851b0f02002428185330556006c1f083ef111236bc09c8a491c2e384c82a838b01e2024c2748aa301e607c40614093918a004c1d4851b03c6131429e840d01261adc0b485ed053d0bb628088c501b60e5c39b833f09d23d6c100853a80370d2c4628a390a1e1dfc3c0801307521dbc15585f506da13a40f1801b05da164c03c85050bb61b02176c34b20c1006e36b801a8557004c1d483bd0a6625bc4b48a0b195a30ac447838907161974078829114421b44265871f0d6e05a40ed829f886a071a148c83d0b2e16542bf84fb0eb6414c0fb841e84ef419c00a4199885a02da0bac58f1ccd04be1d78003118a137428d85330ede1efc008871f0d6e20cc418819d067a163413e806b02e604e2054c737118a0cfc0ed8d231385029e00983a9025e143c2b080a9068613ac21180090006146c3b7817503321c7c35b82770dae1b643a5874f0e3e109c60f85030a661dbc5248a471d3a26141e583c302f2219c37b8139092a030c05385ae84ef06742998843137626245248291084e0f2c1e1817904ee04e2148c9bb14921d3460f419982ea108c1d484270a3613aca2084ca82eb000c00485030b2614142ed883d08460ea4213812f0a1e1584054834309d6146c299876f0332213c265801105da15fc30184fb029a0a440ba81730272073c15183cb141a1d6a0bac42321aa05d2148c58d0a6a442437b84e90e6e0a4429e4175884e146c03581750556178c29e85ef053e122427442ed884e14442e6806b05560cf429e829f18aa12241c98c7109d10a7e4bb897b005227fc28080931b7d0a461cc829e8333140c2c985050846109c28d83e1033205340c583c5130e384c512806b05560bb414841998bb6108c287851b0c0614440cc9309083a1404176802913f60aac148cc7d03e7024c29e41758922435a097c343000602a4462876f0c2902a61a18003099a0ebc51c850e80371b64013400b884211d423881e307710026001876f001215846e284cc8013000c3b781a1075e143c3238879117a0d0a001c4470c36006c28d80090a0602a40018501025e130c192884f0ede002c24a8fe6801714142c98dfb00162712097c5370ede187c311850f10fe102c1a140038152) (ReplayFast.packedGroup 6 0x159c0978145809a1dbc08385030bfe113426c85b900d6125419c82ef1ec20a6414789ed0e6208f46448d130995041e29985930b2e1654282884f09960e8c0a289ef140e42cc37382e9041e041c8c2412f86962654510893b1d1a286452389ed141620246fb8c1f0dce1df43aa82e905f6047610789b080bb0d0c06d800b09860ea402a876f0726309c02e87a301c2140c2fe80e103ba013428c8081023a17cc22082b926221774301411d884614dc2998505021e164c66d84d101ee292452587311ab639cc914907704fe0c8407f880f101206dc2bb87cd0181034e0ee85fd0101015629b855b0e62213c282810f00a9034691589ef19aa26544cc886b200a3cdc2cc805706ca267c24f86ea8167053405940558a32143c1c385010a661dbc02a80d113de33544cc886b1b86401479b805706ca267c76940d1907a274c523843f1e6234448fa80b9070a269426085d680ab1ecc287804d0a020d2c28c876f072648ac28185ff01a22864523888719b634443df842308423e6c02a829906420ce440787bd0aea150c27c40d193de33540c440b5909e01340f18605138247bca5781c3016a4714a4a92f8816b1cc436086bf00da1624a4a87bc816322f417687b70a7e0912040c1631532066c0698463093101e60268f490906139c05a84c70b4500762f9804d088204240a58015003a0654198400b823a1b6c06d8343072614041a5839709d2004c1d4800b067e1e943da87a70f26143c0ee83ad0a3605cc27485330ede097c03c8201084600a41f39259268210ec5238cb3147606ac14e82a30542222467f896d016e03043a88917127a26ec10d81d30162034203cc1dd067e1dbc23784770a760f841fc881310d632cc2118a350cba043c21d8cad08120a6c444801522c60042005c013075214041cb84e9069604743b780db06860e4c28c80810a1e01e429b85170016075c0ee801522620ccc28d812f146a32b47988df702b619740f585bb0a7215fa097c50f10d6155c1f0820108e1002e040801300f2145c2878501023a1dbc1a18393025e291c66a802910d6108c1f0800a825f020400980790a2e14dc2878519075214041a5811d01b60d0c1c98f31025e0ccc00a815b0b7611cc0ae842708460fe497791310a72146c6fb865d07850576873888b0a3619740ae913082b71dbc210820121ce222467f84230a361f3403a80c107ce49649a0843b226224bc4ab8a3b0bce05cc4b68306825f11e423b91c505e21084100888b083a19740c5860280f3020428780130a320ea4280839709d204743b780db06860e4c0f1812f002a0ccc0ce8a4700f211bc210815a80f30e4c1a1876f0a020204009850f072e13a40f1811d025e005406d8333033a291c28c83a900f2108c213815a80f3004c04083a90ede143c1f0886b147e28d451d91c507260d0c280839709d2078c08e812f002a036c199819d148e0bd428c834b07f24bbc898853f0a72146c8738df7070a10bc32e86bf0bf617bc03c85030a0a33ec4dd90550db215c4028814d018a24220ceccd5005221ac21183e1086611ba0adc8890f8a132c3928252825f14041cb84e90686078c040850f002614641d4834b023a1dbc06d825f033a11240ad83e110d628ec51a8e17195a04bc3ce913125de062c21184270876222c87b901719fe197405c81c7129203c48bb8390825f004c04083a90ede143c0ad83e110d628d465682f1238a146428d87b91bee14e4097415b8686036c08e8501072e13a400983a90a320204287844903c60e4ca4a815b2262146c4ad846b148e3354054855688d7408c229c0a90845056e1a18501023a004c1d485190102143c224876f02b51146228850082b7056c523845199aa00a443484230c3e02a20adc451084e108c0ad83d888a3222c32e85cd02bb05743014449833a0d2c3b784210402108c01483e724b24d0421d8a471476439c67f90f712da146c03a80c1226224bc4ab81730bce0c1e81f8370810314041cb84e9023a036c1a18cdf081e112404088bd187e0ccc00a81c1138102063cd8013023a11241d483430a020e5c2748cdf03ba103c18384210a020e5c274834b01b60d0c1c9804d0e7a00ec1988503002a0424282810f0b26183404080908893004c1d4879b0a360d0c280839709d2337c0ee82af081e14643b7839308e611bc43983211e1a0a32084c10908810a368118887051a108a220c5f3090510260eb8c8502120bc4b1981c6862f013439e8b08823b004c08e42ed86720bc461f411d823a1b6c06d834307260ea418b86930a3214041a5839709d21cf4235850305da1e6c66f851b03ba1024439841f0a0a043c6ed8593188608cc5248a47050e03c407f86211d3a41547728345220d107e02684c90be63d2427b8f9d1a0a157c2b8440983ba103c047808d0db611cc210844925d2187c0cb81bd0be63d22176c73d009a16d4349876f0a1e145c3118dc3146a32b420487b905da14fc2a18db6881344c40ee840911163d44210842307f211ca204c6930cba043c2f985091e92065c2bf43c3884216ec2bf41478a0a09fc0a343178752047406d834307261464280853706960e5c27481e30786337c898850f0a360abc18b86570996177c204806b12b6160429c86bf0ae601e433d44098da21dbc0348339075a227c19683e38c3e18c218bc3a9023a44c4157851b19be)) (q (ReplayFast.packedGroup 6 0x22bc45d82590b160ea4287801d25a61d9c00883bb01230f5c211401d8e8616d42a6806b03ba0072036c06d088d023e0eb810880db023c2878501069614cc18980db06860e4c441806d00060abc04e84c30ab6159c42785050122140c06485371bb2034452340c98bfe03844278731009a078c0b989c081230c4c06d808f110602742ad884f0a0a01b42b384c3055e000c28d850f009a14041a583430726024491589bb23ee14dc51d861f03c618142ab80a923dd027603682af0006146c047850f0a320c4c06d804d06860e4c2da873d0076140c0648f111bee188c523853703c6181404e845123dd032639e85b5009a140429980c90a0a043c2c981e30c0a01e405391ef09960ca422940c98a020d2c299884f0be6132c064853703c63d2403d8197037d032636892030c46199c3328a3b113e47dc12a8e13085a0a14681409d83c6029c03dc41f003901b6047850f0626036c026800b06860e4c036865d00f6187c04e873d1a4a140c311853704fe078c30289c12622180a04ec07b0c3e01b432e808f11060c4c06d83430ab6213c08789c126ca180a03dc06d0cba023c287851911061404299831301b6097c1a1839300f6130c2ad8783109e21a4282810f146a19a433581e30c0a27046568f4901e24d9490e80bd018202e44a4809d0a06142c301409d925621a451d8e1712da3a7451a834b0b2647dc2d781b708861b84480928306e205e40ab407b80da023c005831301b60d0c1c9873d1a4a140c03d884f00f2043a03dc73d1a4a16d436d850f0a32220c02685010a660e4c26587c5293e108c03d8889084209fc28b810f0be604340ee80c900d6027408bc3952ab9043623983f9037d01ee1a58a49148e384c66a826f24161354436803900820d9c4d0899b010256ac41e81cf04921c3a036c749011e143c28c88830a020d2c299800b0626036c1a1839300da171442785f30ab6132c36d82df0f8a140c4438a49148e384c66a802904de482c26a8039008225544d0899b055614dc311856306ce0d94040883d0b2a073c124890f0e1e0aa403d84be81033a744dd96190b5d01b6047850f0a32220c18980db009a0d0c1c98505021a078c30289c123de07040e181170c3e511c35f85890292130c2ad87830e6201b4a4a806b08a2291c7a88081084505261898605011e143c28c85010a66002c06d8343072601e416f84cb0a06164c19482aa822f0c4c08680db07260d0c047850f0a32140400581170f06130c03c84cb0f8a0ae208bc08f0a1e1464005834310d238ec51a87bf0f8a32b40a484ca821b023c287851911060c4c06d804d00160d0c1c9810d0bfe0a7c261855b0f061cc41c081b9022e21a471d8a350f7e32b40a4c21b1ea2108a08bc61f033a180c0a48014821b14dc282808f0a1e14642808313022a140c2c98623007e16ac9f483671c6e21b468a81aa8123041c28c408f8686002c0868cbf10fe113400983a90a06062c2618343021a32fc06d8313001604ec29b804d0a3214041a58533072617f403583390122213c0df84cb064a07243e286c9011e199c332887b08ba45e42118c1f1492384c4dd82551a25023e06d810d0bfa01ac005834307260c4c0268339031602444278325022e082426184cb0a321f142f984370c3e04ec29b808f110e343c52485751d2a3a7470990190481023e005834311060ccc268808f174a0052048c34301b604342fe806b0672220c0c58cbf0626002c09d804d0a320e4c282810f0b260ccc700809109a20c94176cba5060d023e2fe806b011e0c1a048c04d0e620e040ce9041002a0244642418b8686043465f80db0626002c2da806b0bfa21fa086c06900ce036c0c5873101be0c4c2f880db0316213c28283690686002c09d810f0e620bb445483a9009a14641c9810d066714041a5851b0ace3efc6fb410d80d215141ca810c831717c41a182ed00ce036c189800b02760e4c0c58333021d062e2f8834305da0c4c06d800b0726062c39e88a902760d1c28283690a8a13421b4c59309b2140a1a3c0670667169c0df846910fd0c961029578837f17cc02690470881062e034806701be0d0c17685f100d2036c189800b009a0e4c914846710fd04368ef876b021a0a5209dc8bd031604ec3658589197d052e0ce8395255a12642bf81bf02950c1e15a939d040217e469542ef8a120802030c6250c420fcc030898c85db002c30a8342840f4874443820711110ae6a4f82ab84fe108a14cc33907ee0ad41b4427f83c60914100827f07ee525213fc1e3014e094c1ca92ef010201aa129d48d002a17b42bf42458a121824192421ba286492c3b2850908c60e54100801525de05920f5c7cd095107a690e8f310952221a0e3c1c70d3a343c4f289e30f9a1f2c66a8cad04de21a479881e8838f3cdc3148e7c8357487479888870f9605aa0cec7ed055501e60f1860500f10236021808d04b1062e45e8c3f11020ce450741898eca181c1ca806a82e747bc0e181c10b6e01ac1a3806d292905c6133807082bb17c42a24055885a10bc0b8400b8726036c189800b00aa0d0c19f815b809a1d0c91482ef0531052e00a92f70ff902d608080ff00a1015600980548163236c06e405581b6002c1a1839300aa181402e90f9016a156a02ec1e301621eca02ac3a90a32140400584c30ede036c1a1839300aa017428d82af1d9e) (ReplayFast.packedGroup 6 0x25cc31086250b5a2a8c10b822b004a36f2007c34300de003a032c20108e9003e1a1800f0816075400782d100f60d0c0078013073e14642e2825f005a096c427806480f7003c16880130a32171412f884f05da01961d484230986132c36487c50a0614cc2758c1f00e229245238a4b1c2626ec5408e731a363c0c2ca800d28da0b5a030c343117a0c3a007c00f068622f40a4400f802601941d4807f055e146c00185010686002c083884f0e7a01841d5800f0be616d403581dd04ba065c03d406189961b44281834b0db6097c1d485190a6613a40308423084e408c6d78a49148e09244b689bb140e073c55183d1127a0c0a030c5370752132c28184e90a3214cc43283bd045a19742b78df705ea29245238a4d12da281c4f48aa30bea0f4468482cd00c1041e12b80658a32130c1d4807f055e146c03285030ace000c2808107025d0196261807f0ace0ea428d82af0006140428c8343109e132c09785e50b4e32fc22681b9032a21fc03283ab028901fe0a1807f037f0d9c2a741438a0201fc29e84c3042a0ea428c800b0696050c28181bf0996091c36495c31a2506fe03f83470a9d050e261853d0a0214642f2884f09961f140a1407f80fe140c1d485010a32002c42784cb050a1e6c1b38423202e292474e896d04220d0c0df85b505610846281821109d10a1628c83a909961f141a585370a66130c36482ed0846109c80b8daf1492292c1248e9512da26ec73987871ed2073c209407f87520d0c142807f109e132c22681958686169c65f85e50986146439385bd10fe12540ca876f2166108c4f68cad202d095e142803a8337095c1a183fb19be21cc0ee8163033506fe1a183ab0c2a21fc2078469037d05761a183a119b21ebc0ae416b892e1a5c34d82e100b205aa1b3c79b06860c4c15885f106a501162268343050a430465f84b5072a0112108c0cb0bea2a8c1f0821086cb0d0c20583ff04b6115c1ec80e902c63c2466f82b10a89059e86082b10462059a1a9c3070a121822108d0c10412187c10884fc868f0c4c2fe8330850b1e6c451422d850a0d1c11682b0868f095c142887319d50a161a183fb050a180a19ac4b91045035692780d508c61daa199c3430816039422695fa83af075c65f95fa8663309c1a18545033a17c4183806a81a70d0c1fd80d2864315bc1904329a1ce1f0c210833b18f10ab61a183fb054a0c4c2fe85f100d60ad498283dd08ae2f62149d01723e63f841a984270525018603082ac86430e6c30181690029096e1a1840b1a86096c6b642ed86260d0c2fe85f1184e01ac15a82ec86270d0c1fd887f2bf610c42848761040245e216fc34305a2056427142d18686169c04441718b36037209dc34307f611340b883352bf501761a1813b21f2017203cc3ab00f104a6094834285170a2c2d641f9800a07e48f9428b87e203141454205840a37da160d0f906850af66fb90e70cba10842bf941f1ffd0ae6289841b0685017e1a188bd0c8e017c1b18615147243c41788fff197e184c4ee411b82361d520a7c4b9078d028622a814f014107ee00384228107188404140af8a6e14cc282810f063e13842228d5f015e29245238e9d1ab6281c7d5903707a21d4c25d81fb06290aae200887a84af4ba412b85fd19bd052628985db029109362c484b1055507e60fc824c84ff140c282859304fd08de1d8823685570e542a342978bda005211bc23710190a3e15e816483e3176c0f8428582c64bd213fd21b09d1099eaa980e91e7109861a782c084b3118c0b9423b872a1264036c06d02d21f1a0cac5b9095e065486992eb0372440c43f4195a1a609640ca8403162208ea12cd5fb1532019411d41d78c9e09040eb85bc848309042de424b893240b430142418c2618442dc420585d2197431841d7872a184a0e1c50701090326005840b019221fa0e0c1e30bf612320d8c1b1244506e63db806b1d8a16f40ca887e835b427c028414d884613ac93a400f801e22f432581ac801f146426587490006004c1d481b9148e281c7b784fb1492384c74a85f10da215fc32e800f0a02102c43f87af09861b9c689958d04c200b429e400f8be2146426587490006004c1d481b9148e281c7b784fb093205342bf865d001e0f445248e131d2a062c28186d10a3a070421185450f5e130c6b186e71a26563429e8209047a0c8402683ab051d07064c28533053a0a8c7e381cf07ca3b420dcc0130a320ea42f88df70cba15fc29c85452046108a0c5c64f09b105e628c83a912e2376a0b9c4a51c8105c6226887f2bf61e840b184310ad20804227414990f221f4178857f0c0631b4b19410d8006146c1d484cb00223be436893ed15da16443a983d10cce0bfc24282968213137429b84c30a3650046e140db8a22029c984833d0f320b4423c40d1a5fa0212064c393010e44ac29e839909d102761fa819d2286080400a816907b101b60b1808f1f0603b200ec7bf0a320abc3e2821b0995002e00e809d021e14dc00983a901b60d0c036833f0a02002c1898393009a02343a1826707660f340b88835049e22ec2ba858b0a1e03240dd80108193221c1dd8a4d084627a4977869f03920cc204ec06d0016036c3d58342811f118c3b24071885a1f5c12584a2803b036c1a1806d067e14040058313072602343a18267076601c404783cd250220d4102824f29d6)))) (q (q (q (ReplayFast.packedGroup 6 0x164c1d484cb0d92143c2998d5f00be274c4fd8a470c1e3aa405b834b0aba288451d89ed1332482cad6803880bf27bc6588cd505fa26544cc920b06a200ac37485ac80bb058c79f806c808717ac2c795a10d8e49ec33b4037909e00dc00e8342806f159c00185030a02130c01b860500ba01340d98043068501762c787290a0a164c29e8215069624ec1a18c592b521bac32e8495029e290a01bc013109e002c28083a90686007401b404587f2019201bc34b0a0614142c984e90986000c28d8567020e26548fd88852281007646287db0e52163c76e89d908b20cdc03580a703c229e40498296803305a4054908d014d003e1a180191472006415c8019001e01ec02f400f801e0b0400c400f806e130c28185010ace111c28c800f0a7a146c73689ed140a000c00c82e909f600742c981f10a09007600785210a79006600c801d008a0184274805d021e0ccc226837480c30d0c20593d680bb006400e80130686011466b83a901ae108c7a88a491c2e1cbc007810b084e14f4275839918ae1062022c019003a1cbc00c801d00260d0c2058037089a14644a9887f0006146c261856707524f5c27480450a36003c29e844d0846090423085e50a0901163e18021057a08245238d43140e115c19d8754803b0d0c00c840b008a059c00c804500260ea4281800f0a7a0d0c28d801d084600dc28c90231492384c9e184cb0e46308c06f884f00ce141408793810b263114274401d808a006400e801302ba0d92022c503001e14f41a184c300de146400983a900ba13ac211806100fe132c427810f008901fe3e286c91995011600c8503008a0d0c037801300ba108c299800f0a6e14641d4806102163d445248a4d1d3a356c4f4807f022a112c30f82b10b561a6c164817d0d2a106203fc53d09d2213c622850480c30d0c03780130752003c28c853d107a164c282884f09961f1478b901680bb011400c800f06860a9418982ad10e60ac41d08e43044a03546b640458026159c28d80030986140c29b800f0a7a14cc00c83a9006e146402284eb0846109c62e9023069215dc2bc8a49148e378482a8a81041a0c52022c343081600841048e4306f20dfc0748cf308ae2c7c13382aa8043378437395af0651006600980190042011401083a90032003c29e851b00f61464157805d089a0a3202eca491c264f0c1aa40218032003c1a1802100de04ec2a740218a02003c29e84c3042a0ea400c85370006146c2b3807b0a3239b46f089ed1bb632245028505109e043200cc01300320d0c010806f00b9008600781fb0a360ea400c85030a020d2c005801d00c20c7c26587230041018628080190752146c00e85190696003c29e800b109e132c8b785030b2a165c1a5800f0a7a146c00e85190486000c26582c5081a091c1d189fb140610bc02880b91a0e23b410588f51546377a00ec34311761e9403040198026130c28185010a6e003c29e853306860ea4056806f00fe1464282810f0a9e164c17b84e901a6309c198801d0996091c7928d13003210b421789fb097a0e0c06040ad8a061404007800b006e0ea428d8567000614f42618215069614dc2998519055e090c7c68e6d1bc2406c79888870b2e16544fb8a190cca01444b9821d22b603340da40619e2a0d0a02ec1bf001f003c01bc06f0685003e2238037001e14141a1805d0a06164c030851b055e02b426581290e4a14040058a3900430d2c28285030b26220c36d85330a3214dc0878ddb188629245238cad006a040407f80fb20aa261414384390c42189427480bd06fa108c0cd8020815b003c1a18a390da2043c0a68fe51c0e0732030c037068642dc007810f0a6e1e6c02e85030a0a04bc83b911501e213a439e8eb7020a1bda02ec257006f111c28c8061099602b428d87c10006130c00785050a66097c02e805f0a6e043c6ed8e7500e256341da8a4904920b2c70983271ac225844b28359006e3f9202ec51900c2132c056851b0f82000c26186c9001e14142818593015e02b4261851900c2132c28d87c10d92017428d8003001e0ae4280800b020d02b62238343015a03242ff80e1089a04ec0eb40c9801e0d0c1b1810f1106141427480fb089a04ec16f84230aca1402056c88300c2003c28285030b260b0408782ed09a1018622384c300c202b4001851b0ace03dc3988537001e141428c8343055e376c5248a471d2a385c6ad8a0705d21d5406483ab009a062c2ff80e1205e01ac24a83391dfa1baa064c00f021e1c042828533068613a407d8df31f1e166c2268af502b203240fb923f0a0103de00785050686111c28185930a6e14644418c4302f203ec280802d09d102b639880610686212c1d480ad01ee0eac026818b0bfe0384613806b208208e438d84f681ef14dc0078505068613a407d844d027603241598422815b018442583a9001e043c29b87010986141429983430a06164c0979077222a03fc274802d0a02002c1a582ed0846336c21380f71492291c36786cd036e385c4c280d9128e47cc49681f905fe02b2097c00f0a6e14141768d5b13c2108a030c06100bb181402e406180c2002c42583a90a02130c00782c10006146c2b382af00be041e28284e901f60d2c28180cb0b26265442191fb0236274c4b981b1084e45748ad836d059e049a03dccd706850096065834b137a210c2948cbd124e) (ReplayFast.packedGroup 6 0x28ec7b1820f00c226ea037c4cb0a0a0434261878d0f1e1b2400b86930a0200942cf850b01ee108c1a6802913f6291c7b18ea9012214f410a8ab1084e347c4b4888b00de28842e3870a8123060c00b406f821a140421183e7069a14cc0c88f2b02f625a44c18a21263e15642cc859b03ee10ac0284055829a00940578017802600061a180df0a02130c0128017021a14643c18505021e0ea429b85330b3e01bc51d8a3d146a28fc74a896d1c2e356c02a8e73195a27a4184843f069607a47658001042a09c4373836f07de20f40db813f017e051a000c43f1d9602e44a480b712c20d2c1c387830656044c407838d0af204fc07d80ff0c5200040db80d90b3247da037c10d0a320e1c3c185330b3e26648028f37007200f402b8945133e01bc5248a4b1d2a385c739834b0122258c06388091dd20c9a063c7cd03d6044c217838880df043428c89990a66401479b803d03d1005e06f8505021e0ea429b8501098604342998025018e0404211814501c2146c2b38017147628d474a8cad241a0c24443820f0fa20d2c7658a21018216640b840178986140408680250a0a0514070851b279a159c2998143200a3cdc01c80171492291c74a806f2419005e08684c3200a1404012814501c2146c9e685331e6e005c01c414580b20432080c3a9028a1402063c501021a14cc2cf84cb018e0ef40a780e10a3600442228a4719aa0402070c0e110d2187c07b414f8006053c070ca35195a03820a7c10d0f1a1e3c3bc83bd0d9214cc79b803912aa0d2c03882a9029e292452389bb06b2083c276414fa4b63b2c05b40c78a02043421180c70f9e0eea06fc0df029b213c091414984fa3d2c05b40179e62005c44388890cca06620a2c2bf0219037e01284c301be213c265400f801e28da0a1c00f04d9050600788b88277003c42f412f801e4be2094c00f1825048e007855a823b003c8944119801e145a086c00f0a1d042e007865a8213003c3dd4107801e1eca06fc00f075214dc280850f0a661c0436480df0006146c00893cd0776040451d8a3d146a3a547098a0b195a1fe43738c7707a23aa408e888682034f3436490051d4a3cdc30f805b007a2574080865d0cca199c2bf80c109f60cb463b83052c0e2822080cef91cea291c829957a81bf0ea429b859f0e92031c06ac0df00ba080427780d4818f003c36485010a1e14cc211834d00520f9c4fd8a470b223aa479780b900e6030448c895d018e040443583a50bc228ec51a85e71376260c98f81772bcd04061f3834d0f1e040479b8629146a1c4c694898302ee5112063c00f0a1e140421183e70a66031c080886b074a178451d80bf042e3a5408c41018f1e0742063c3e7069a18a4063871281ef017406f82ef093102be46280ae81c3222c21080df81ba0174562406f841e01ba06ec6010f2e08ea06bc05d07b221dc100856f01ab14242b640d38ade15b2066c61f04f5032646284c503824bba057c50b0bb646e201bc8c50f8e20c44198587006d02ae462850b015246e405585df24f60052056c65d237101862cc859b0a1603748dc81a719a101262fb87290b1e012403092b705e20bac41c899d03b608ba048c2151da502360ce83d480c7109c8f98cff0282018a037c35f06b22652032c1650029018646287290092163c85192b680bf307c3aa82cf05e501663b7806109b9012e0c286e72b760b640c840498e5217dc13d94f3009e26740d98edd006f0cdc00a40258016004c2618503004a146401b89771432291c00783a90a1e1e0c2808533069606bc90e807b0092012c51d8e951d3a015401e81190b2e014a02ac3ed042e3b9a025c99909aa00f2024c0c103d615448354037801e130c28780250a32140c280853319aa13543c18869241627bc2d08d071962017c286828a805707ac404402580160d0c01b85030026003c02584cb0a1e14dc3118501098614cc40183a9005614f43a1833f004a13a402683b307560f349408325049e53ac10492d31a3e0242012c4c30d9214dc0658025001e143c29b862306961c4c1f683e700f60ea426186c90a665774038806500de00e43a4820f22b609244aa81ff12dd00ae3648623298e0854aee802b00f6406c020803d129a27944fd8a4711ea258c4db905d092e09cc16d80c103960122015c841069e0d4402c802b138d012e009850100aa14f402584e9109e019e007850f0a6e188c0878df50a09012e025808c80cb003c28785370c46130c001851b0ace042422d91f70b2e08aa02ac00f0a1e14dc31184c3042a0d2c03d8d2907da213c007834b0752143c29b86230a66043c282859305ee00fc36e8fab13ca291c02a888a80c31f6c10d40378026002c01b404b867e0eac0ad4037806e012c2814059869e210402c920b0c5a0334032806680970ea42658501098601840e6804a80df165c0e7802b007216c465c95ac8097003c280850f00de003c287850100f6012c1a1407f8c56077a03dc3ef0c5a0334389404b801e23142f585c50b1e1b24287853300f6165c2ca85db2b4256a4362861f09d207240ef80cb007a010447989a301b20bf449189fb02460604025407b801e1b242878533132a28844bb89fb148e27b42c88ea92b5a00f40d780c080cb0fbc31680650b5501be3c7806d87da085c2f040679a3a0b1a032c9cf1d3a25cc51d83730dc621ba030c00f0a0a)) (q (ReplayFast.packedGroup 6 0x4340048505021e376452380290846005c281829f01ea228c89883f902c610f421886030a121d848aa8130802f188c119400984be02b4281801709d2043428085370c46001c065834b0e260fb403d83a90a32132c3e280010db614cc03b878909aa38ec44f8a3b0cce19942168e9d1c26002403e815120ae00c44d395ab04aa1c3a040c6230f8a01dc3c4857911c901de3e28039007a0104026899b1492384c1418080802f04342998501000e14641d485370002132c05685030696005a026cf3100ed005e03d862304be1f140268a19148e09e490e80170f160fb48a682d31a51013603d86230f8a1b6c66a826f00ca135401c80411336013403b8a491c263c0c0e7899501021b4c0134077a43a496c060404d809a1cf41d5825f00ee3cc421783411492292c6d78e171ce608f41c5880d052a03c42ba8223020a0c5a056c291000102ae1dd842281430304191823680db0fdc1838ef70271019613784d5241600f2022c0a90636005201bc075017224d447a81a314c90096335842b1115005e01e8341040e2032003c00b0026001a004c96d06de1402003c007002e002401280370685009628080170012001c0868423005225dc1d4884f0a0a55342748025068500de01b8019886a006201bc8c50e3e267401b81e1008900de462871f133a00dc022c7b5106220cc2c685b2806f23142e683f9012609da012c58f118a56a413d85ed0b9a029c4ce823e80130d0c02284cb075214040128007002e00dc00880090a0614f40368505006e146c00186db00ca13a40508977069607ba050c5930da232c45038f8519ce36743a9834f06a214b423f834480db00dc001851b0a06176c03684e9105a032c3688cb11a0e281c1e88753053613ec2bf861f0b9a029c2d587b514462104710409b8da2025e416809199aa281c43483e30ea5019646295a903c609ec2ef85ed014e0cbc00a40378f26091410080650f8e02a4288801b86a6029a004c0090e6e00dc97785cd0f6a006a036c5db118a078c88485ef0d8216342c380a725de08043364025808a001c00b85010a06108c0128342804700a45238977069a109c1dd81af1e66008a012c10d07ce0d34265806d004a141428d80030b261b442ae860b1476032c43780cd09d1009646287350b1e1e4c012817503b617b419e80a70d8501b646285db2b4201b42e687b480df1e4c036c8c50bb656840798174808b001c0d08016806f0cfc00488c525de040c3da81e101260112012c793006d001e1a1810d0a6e01b428186230752140400b8025100601bc00384230122213c0018505021e370c2c98a3b146a28fc74e8d5b195a27a46ce860f061205aa037c10d0a6e140c31185010a66005c36d806f0006370c51d8a3f1d3a27a44278505069603aa048c7db0f26086a037c7db0f26086c050903a80db009400f8016804b005c0128091000e14041d483430a0614dc08686230a7a132c036851b000600446e1889f147628f451a8e9d1c26282c656905707a2496c77c83010cce06b41a5905480db14dc0868623084614cc36d806d148e293466a831913d2370c43683e107da01ba036c4230f2614dc08686230db60d2c0368505037a02ac6ec406d80ba01b41fc92ef03120e543f080d280db025c03683370add024601283a90686140c29b810d0c46132c28080170122026c28d800300221b446e1889f147628f451a8a0b195a1d543a9925b1df20c0427d865d0cce03042b6857f069626ac0b1812920aa01ac28e84fe81370cfc29b810d0c4614cc39b86db0f260d2c04d8505021e06f401a8887015710843df806481371e4c04b83e125de34a411d82090a821bfa04bc05d00da2a64277856f037608043f0819e812314dc08686230996140400b87370846154c1a683e70052347c51d8a3d0e26291c1048a0b018a3cbc92d8d490a3600443688eb120aa10a4208406f90061d24202852b0d2e1974036406580ba534c3b387650312023c15d850907f20192036c05d0ada14240f940258686005c03780070752138c21184cb0a6e1404299810d01aa146c00180110da201b45248a471c26335450393ed1f820094a59875480db14dc08685c50a0214cc2cf806c80df0a44271406d8da20d2c92d8f311d6205242168075004a28ec51e896d1376282c8478755024e0b341f6836a804b3cdc04d802480c310f4035405582c610f412540259f8200e200bc013000b0d0c1d480170d261404261810d0a6600942cf80550a0a0014001851b00da0edc50c8a4700c214641578df7087e2024285866b05f602dc4b0832b1cda27b4502820480c3005c4628803004a167c28085330d26130c086851b076e291c4bb894d000601b42b3850b00c201bc21180a9133a024429e82152b2e17844f68c59140a28f4752835b0a461d4c3ac87d30fa2148476585990b36025c87d80508123005c4628501004a032419f872b09ea13a478f81091c3a4bbc172842122c6123a037c501021a0d3492c8a3b146a22b44dd40618a36132c0568ef8800b01541d48017004a0184091800500c7142c054831b142200541008ca6800b043426185010752015403085190f060e1c211834d050200a40028a3b12ee291c74a90f7035e018a030c061003a005a030c017118a141428084c3004a132c03780610156108a030c10d0d9214cc1a6802907ce49644fd8a470bc2) (ReplayFast.packedGroup 6 0x27c27140a18142031409f404580be02740228afd014e021c100413f80ba087c0504021818202c409c8089004203442838172824305a439492db06ee562c26380ec80c3037402e80df10ee0f7419082b500c1042e0608121086a0a3a02fc433057604ca010c10b027d0016002805e80030084000414d8652000204ec09d0001036e06d800082970f2400040d181a2000209bc1370001051e0c98000828b0764000413f846a000207cc00501f104f60c78000827308840004133a2e20002098c1d5000104b666c8000825704f40004129896e0002093c1fd0001048628a8000823b16940004113884a0002044c0890001042e342800082131c440004105825a0002081d1ed000104069a3800081ef001417940f5a2720002079cf09000103c6ab1800081d74c2400040e5a7ae0002071d3810001037e8eb800081b341d400040d79a82000206ac0e50001034e6108000819f00141ce40cd800a0862065c37f000103261bd8000818f001406740c587fa0002060c3f5000102fe2038000817308c400040b1873e0002056c3a100010286053800100ba0282055c00101c617fc8f685bf087a1804252806b2522089407685c281431264022839506c1027e00083f501ad009601280e6810f1fb42848a9480d300040438069011102661c78000809b000404c8087011200042c584af0c02013204cc00104a21aca016c02d0001024e000930927e244e4a15831d0bb102464998000801300240004049918a0122042c1c50001011e00080690ece023c927945901ca011c042406980d218040a5408d80021c8c7f383e90df1020600087291b7e289403585cd00021ca46df8a2500d6078446280790126267400a833702bd01ee394899d0d6e3b7408e8337067a01ac00a85430cfd01e646281db026501ce000802f013e44e2024c0010092021c3d5406599da0002028cd6b000101362a381c30b8100de00082292432521c0748602805300048988031096230c40144031800201ac08585a51bce180c26b84e5297500a60349131072a4ab2013c3790001008e2498000803700041d085e903c9005e00085f7044d002e00085db118a078c1d085ef01b61b02004c089000f1804552400586ba00061a1800b0026001428180010a7a008c28280070752006c1578009077a146c28c8501021a005c33586690696090c03d8030802f008c28280050a06001c1d4801b0a3614642808533004e0432002c017003e0012000c0230002005c00280070752006c157851b021a0ebc28c8501003e00a2018c593069614cc08680c1125601940ab8a3b148241544dd86d9016a02c2014c10d0696140c03d825f0a0a1a4c299807909d2032c07d8ac107da009c3358669005229244928e1709be00da014c533021a487402640279e2218ac1d34023909e005a004c0090751006e00280170002008c0138029011a006c0544029804e4bbc3cf9131014e0202011c0230a0a005c380800707521464280810d0a9e108c12f834d005225dc523802521ee10fc0398075129624bc15f8fe103f20a4c2e494268047001400086930752140408685c500da008c21140278a221e741ca824504a5005e28080070a320ea40188503002e043401383af0a36132c36885050b2614cc086834b00f63e142ae91f71fca291c51d862b0cd619a40a483c4804f14040038519075200c4281801700a2108c282859309961f1409180010d2614cc08680270a7a0d2c123824300f6332c6d786d5085e024450d8a3b1492438c032843f0141024670b8e13247e05bc38640678a22019a013c027014e019c977806b0103058c43b804480cf1e7412640518a0a132c299810d069a00a41f38a47004a43dc21f80e7147625b42ae836d0da61b540628050802f0ea400384cb0246000400b80670a7a001c28c87c5021a176c03683af0136146a036c5db006a01a4304879f08c61424100806c80cf005c2e283a9000e146426587c502460004349810d00ce0ebc28d86d10746176c0488a47110e222490e842f05b9019e0138034809b01cc060896700ca0c9c51e8e73046d00d62ed80a706220d5a018c0070246048400040278f3e0a6200bc0070752146426587c500131404055810c800314dc08680170a06188c00086db000e0ea428c85010a660024282810f0696019c0de807b006a10b421781ab038e38dc1f6813e8013213c00440178012007c00040098a6e001c1d485190a0214cc08684cb0f8a002429e80170a0a37645248a471496385c7098cd51ce6427c6b08f3704de09e401c804106b209840f689ba802f001c004854f0a7a0ea428c84cb0f8a046429b8501021a005c27480270a06188c065834b048e0ee43898daf07c2108423984711bd605fa013c017000e00242a7853d0752146426587c50232000428083b90696091c6d784210a02043400380ef096602f486987270c3e1c4c1f083db061611c200bc5c5000e00242a78519099614f41d487c500021b6c08c85370a0214cc086834b048e090c6d78421085e005c281807b048e1f140188a49148e384c66a909f1ba209bc26a86d3004e0202018c7c524b6013405c8065134a28ec7098288802f14041a580070a3214cc08680ef096642f405e861f0e260f841f783ed025604fc18588e507b61dbc1d780990dfa0b9c8b640098752001c28c84cb0f8a000436d85370a02))) (q (q (ReplayFast.packedGroup 6 0x6600281230752132c08a80ad0032017c096856f01d90066086800b0a66188c3e28387084613ac80b8d9307d601dc52480411c2e246494180a5018d001e00580050a6e132c1d487c50246014427480070a0a043c6ec80fb1492385c6ad85d1108207bc29e80230075001e002810d024612cc2658291000e179439380ef0a7a052c56c861f048e1dbc89888ef0249002e28c80058686002c00c80810009002e0098533021a002c28185370c46001400c871f10060ea40148505021e164c43a80f9242e274c4f28e9d0612183c8ba808305c100661a1803f09d2002c28180290a0a164c01b80130752001400e8567005e14f4027839900f6006421184eb084e47ea017c037000a0074039802f0f5602fc4ce8d8500f100fe01b80ad0b1e56a413d82f9012900de08685330016140c29b862300260ea4261803709d200a4282810f222a356c07c4037821a001400585030a6e188c00983a9022a02b442785050b2600fc6f880bd006a03040644035821a164c311842309d6119466d400b800a007c0098343006e002a008c10d1d2a2494906811f041200d2005c343001613a400280110052008429e83990a0a03ec087853707521ca40218a3b146a297c6ad8cad047a175419a8dd8808704342998005002200a4010810f0a6e0ea402c80e10a360ef4261900510d2050c30f862901ee0b24021806b01aa01542e04043800a1ca4005804f018212bc2c5867f09e6080438d83d907ae493c09040118686004401bc04900090046008853d0a6e108c1d4800b09d20e6401487210a0900461a1800501620132005c3430026043400580f108460ea4213813d002200a40878cb307c20392014c84f00090046002876f0c321f6c023400b800a02b4026400580260012004c0df07b2058c07480f300d500162718343021a0024002812b0a7a0ea4265800b0182027c28d800300221b4400d85370bb6026a00dc10d0a06188c6e1889f147a1084505932680170014095853d0752132c211800b0176146a006c533021a1b4428186231b86227c51e8a35141632b43aa925b05460f040d381d323ed002e0868533084600242818005025614f436d83a90996200c3a484eb048e109c00d8c1f1b5e291c1cc8cd5130a13a446f90cd001614dc6e184050a3a003200dc0050f260024095853d0752132c3df87d50fae1d9c3b2808f05360e540378533021a03ac211842709d6140c26585370c460034274848912ee25f470b8cd5130a27a407c894f0796128432e8075005224bc01b80a302a90036056809080130014057801b0a6e13a40868005025614f41d484cb001204fc28d800300221b44006889f10d2108451e8133141649e2006c10d0a661b441de86290c4e00345238cd5140e21ac3aa82cf01ed00360868ef90cba026a004c005025614f41cc84cb048e0ea421184eb084e36bc1e78010800b0d0c08685330996130c36483a9000a002428180430142146c001801100b614f474589fb13fe27bc5038a81149648343fc87530eaa083424d829b001a04cc4d984210aaa223a02dc0a101822314058833f01ea13140a2921503c2080404a87430f5635d4133857f0a220412021c0090a06001446284cb09861b241d4842309d6109c02d853d048e010c28285931996305400883930732036c13d84e88087132c12384270086146c0088c6707260e6415b84e88087130c21386c9001613a4244897b13fe37443df88c50b1e010cadb80a680b70ea4211842709d6002428184cb09861b2412f805b0a36000c008805d0a0a15742c98a09149205b408d92730ea627b414e82a3054219a41ef893f135603348c286ea80bb00142ed88c5005e5684288809280b702c400288c501b601e43e3802e8013001405784e2800b14cc08684c30752132c29b8009000a140c311805b148e09d466a8505013e0c3202dc0c100b6017404f80d30a3e141202dc10d0996146c0018011061a3ac451e842114160f5c14d83d0800b002429b83a90996016c29e80610a363a2c7098a490009018603084e2800b14cc08684c31476401450484cb0d92146c0018011061a050c314800480b700242cf80c10996130c36483a9016204e409380890192082430080dd028e034428d80030022022c09b814f01ae1974210820111160cb42a48a491d2a0b0a004c10d0a6614dc26584c30d920ea421184eb0012140c038853d048e016c5248a4704ea384c4dd8cd51ba21c2c2ca80cf0faa04d2038c5370a0600b403884e8819f04342619005007101c608685330c46130c364807100fe016c5248a47149a384c4dd8cd513d200e425081cf219602da02dc10d0a66130c364807f00e2109c797925b111602dc03e89a7007228ec70989bb04aa56ac68b4039821a14cc26188df216a00e2004c4eb084614dc26183a90996002429e824700b613a40808505021e336c2688a491c2e384c94185cb1a2d016e0868533098601c41238427073212246d789771c2e1f544f78cd51492430c802894f1e5e061a004c10d0a6613ac211853709860ea4265825f001214140878cdb03ea13445248a470b36385c66a9005216a253c01c805b0186260412491f3250603ec06740c581ca040c30080ea80db26d41344035817a032a019c06d006a031415a80330fe103b61ca879d022e476c2b68b1901d9054606f8480829f1804283857e827f) (ReplayFast.packedGroup 5 0x10d41008a990222142404c8cf7099e3f7451a8dc30a0500360098343000e00541d48423109e1414003800f001a14f4391801f00ce047428180e30b2613a41cc8c452a9a19a470b8018802b14dc1d48423000e04340078723003e213c28185051c12336a007c013001e0d0c003800500160434281801d0752130c3c1804500be027429b81410c46370c1908a3b146a28fc282810f1d3a356c65689e90b26183c18488870b56125c34d80b70fc605f449881a4801f001c00e825901560d0c0038005003a003403180c100be02740858119001e284400a81e715a2021c2848475025e1db41e98498803b0434299800b003a140c21183a909861e0c006853d0e92008c282859302c213ac21380250d2600a45248a471496385c4dd8cd5130a39cc36686cf09aa00e446f90b512aa030c01e82a701fe0f2c941838b02a609940154029821a14cc0058427001a130c3c1853d02c2164c765843f016e039c00c89b5147a28d474a8e17137639cc17186cd016a4a0c1c5826504c6203c376849d0af500962828503006a14da011c84f000d007621183a909d6007427480c506850076003810d001614cc42785050b3e130c3c1800d0a7a03ec1cc8fe1056625dc70b853713de3354524850b10d221ac60f8f511d964ae402581eb0cba02f441e81b70166180a006c013000e00340428342801b0ea41a18007021a213c282800d005a13a407d801d008a008429b85032222370a00ec007001204344278505005a13a407d84c304be108c03484eb0a06164c00e8c1f1492291c74e8d5b137633548ae85d3098226840298038803b002c28285030b2613a407d84c30f9a1f2c00c8e171ab626ec941827f01fa110a00cc00b021a14cc51d8a4900490036005810d000e1dbc3c181130985002638080078686004c00284cb0246001c27185db0012003428d801900371cf408440198016043436883a90f8a025c29e400d821a002c00485db07521f140198067084613ac0759017084e04c45248a4b113e14f470b8e730c3e201c244857508be13a2004c00b000a04341d487c50ede0ebc019806700ca03ac29e8247003a0e4c1cc802709d202e40714007821a14cc005853709960ea43e280070a06188c00680090a0a043c6ec80f90d6a38ec5268e9d1ab645a43c589e9222a1a52006c00b000a04343e283af0a361b4400684230182006a004c00b021a001429b80070a06188c26583a90f8a048c0048e3b113e19742108427084603b40a84009821a002c0028123000e140c29b84cb07521f143b7878b0f12019429e8247003213a41cc801d00be15bc19080ed0062063400482ef0ad9007621184eb2ad9)) (q (ReplayFast.packedGroup 4 0x2d42e94015800a0034003810d0a66003c00580030022140c000884f0a0a0ef41d482af1e46397c90184d5030a03dc16782d5002a1d5c3aa86d7002e292c739880b0a9630a42bd401780160ea490e843f1d96105427f4015800a0034007800b00060ea41578a0b140e292c50c843f1d9605240364001821a003c005800d000a001c00083a90846408c5238cd51e460f8400d853d0e46213c282846109d202b4046802701b204ec37a8129176e3902008c007003e00061a1800d021a000c007800b002a108c2b384c30752004428180170a7a01fc0008213003228f451a8a0b195a053200cc00f001a0014086853309863a949d4862d01ed005e00a84230022003405880c1005a049c10180e90191004600380050016000c006800f002a108c0608567020e130c1d480f109d2213c282802101f614f41cc800104120044003850b0152030406580d5004e17dc0d48017082e562c9c780950b065222008c005001a002c001800f0a0a13a415785371bb63c3c524826b00210056006810d0a66000c005800f000a159c26183a9055e408c2138a47077e227c1a48cd50916148c9d490b507d6015c4d984ff0a963b22007c00d0a35000e001800d80260ea41a18007021a008c00680c1001e0274022876f0f3a44c43cf8537021e05440b180e30842) (q (ReplayFast.packedGroup 1 0x3c00480070002213c28280110a06164c06083a9055e005451d8a3d146a356c5058cad243a10fc765888900fa10844d383d705361d5436b86d90982) (ReplayFast.packedGroup 0 0x1306860014006800b0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h122 h123 h125 h188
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3791,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1514,Z4161,Z1514,Z1514⟩,Z2265⟩,⟨⟨(R u71 Z302 71),(R Z3210 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3926,Z986,Z986⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨(R u27 Z493 27),Z3380,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1124 7),Z4000,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1879,Z2594⟩,⟨⟨(R u6 Z650 6),Z3586,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4085,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2039,Z2762⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3833,Z873,Z873⟩,Z1534,Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,(R Z1716 u36 36),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3432,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z4016,Z1163,Z1163⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨(R u7 Z691 7),Z3642,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1413,Z4113,Z1413,Z1413⟩,Z2122,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3879,Z902,Z902⟩,(R Z1581 u91 91),Z2363⟩,⟨⟨Z425,Z3308,Z425,Z425⟩,⟨(R Z1053 u69 69),Z3964,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u36 36),Z2484⟩,⟨⟨Z574,Z3491,Z574,Z574⟩,⟨Z1210,(R Z4035 u32 32),Z1210,Z1210⟩,(R u70 Z1949 70),Z2691⟩,⟨⟨(R u71 Z729 71),Z3703,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1439,(R Z4129 u60 60),Z1439,Z1439⟩,(R (R Z2168 u105 105) u122 122),Z2807⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3098,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3906,Z952,Z952⟩,Z1625,Z2388⟩,⟨⟨Z460,Z3327,Z460,Z460⟩,⟨(R u70 Z1089 70),Z3980,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1837 100),Z2551⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,⟨Z1275,(R Z4054 u45 45),Z1275,Z1275⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨Z781,Z3756,Z781,Z781⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,(R u123 Z2216 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2881 u52 52) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3805,Z845,Z845⟩,⟨Z1519,(R Z4165 u60 60),Z1519,Z1519⟩,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z991,Z3930,Z991,Z991⟩,(R u1 Z1656 1),Z2430⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,⟨(R u7 Z1130 7),Z4004,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1884,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3596,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4089,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u100 Z2048 100),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2901,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3840,Z880,Z880⟩,Z1549,Z2345⟩,⟨⟨(R u1 Z376 1),Z3294,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),Z3947,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1724,Z2465⟩,⟨⟨Z557,Z3441,Z557,Z557⟩,⟨(R Z1187 u32 32),Z4022,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1920 6),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z700 7),Z3661,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,Z4117,Z1417,Z1417⟩,(R (R Z2138 u44 44) u58 58),Z2792⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u123 (R u121 Z3028 121) 123),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z913 27),Z3883,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1586 u91 91),Z2368⟩,⟨⟨Z434,Z3312,Z434,Z434⟩,⟨Z1057,Z3968,Z1057,Z1057⟩,(R u100 Z1777 100),(R u57 Z2490 57)⟩,⟨⟨Z578,Z3501,Z578,Z578⟩,⟨Z1215,Z4040,Z1215,Z1215⟩,Z1958,Z2700⟩,⟨⟨Z739,Z3710,Z739,Z739⟩,⟨(R Z1453 u61 61),(R Z4133 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2183,Z2813⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z962,Z3912,Z962,Z962⟩,Z1629,Z2399⟩,⟨⟨Z469,Z3335,Z469,Z469⟩,⟨(R u70 Z1097 70),Z3984,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1842 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z622,Z3563,Z622,Z622⟩,⟨Z1283,Z4058,Z1283,Z1283⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z789,Z3762,Z789,Z789⟩,⟨Z1490,Z4149,Z1490,Z1490⟩,Z2253,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3817,Z856,Z856⟩,Z1525,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3242 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,(R Z3934 u60 60),Z999,Z999⟩,(R u65 Z1679 65),Z2434⟩,⟨⟨(R Z525 u91 91),Z3403,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1146 71),Z4008,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z673 70),Z3610,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4094 u32 32),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2061,Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2906,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3866,Z889,Z889⟩,(R Z1558 u32 32),(R Z2353 u45 45)⟩,⟨⟨(R u1 Z386 1),Z3300,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,(R Z3954 u32 32),Z1035,Z1035⟩,(R u100 Z1731 100),Z2470⟩,⟨⟨Z563,Z3469,Z563,Z563⟩,⟨Z1193,Z4026,Z1193,Z1193⟩,(R u6 Z1925 6),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z706 7),Z3668,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1421,Z4121,Z1421,Z1421⟩,(R (R Z2143 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 (R Z3050 u91 91) 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3896,Z928,Z928⟩,Z1617,Z2374⟩,⟨⟨Z443,Z3317,Z443,Z443⟩,⟨(R u6 Z1067 6),Z3972,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨Z586,Z3512,Z586,Z586⟩,⟨(R u57 Z1226 57),Z4044,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2713⟩,⟨⟨(R Z763 u32 32),Z3716,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1462,(R (R Z4137 u45 45) u60 60),Z1462,Z1462⟩,(R (R Z2193 u44 44) u59 59),Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3184 u58 58) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z975 u52 52),Z3918,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1635,Z2410⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R u70 Z1103 70),(R Z3990 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1847 100),Z2580⟩,⟨⟨(R Z630 u69 69),Z3569,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1294 u58 58),Z4062,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),Z2754⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1502 u32 32),Z4153,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u100 Z2257 100),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2890,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3827,Z866,Z866⟩,Z1530,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3254 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3938,Z1003,Z1003⟩,Z1699,(R Z2457 u44 44)⟩,⟨⟨Z529,Z3415,Z529,Z529⟩,⟨(R u71 Z1153 71),Z4012,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨(R u70 Z679 70),Z3633,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1383 27),(R Z4098 u32 32),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2078 57),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3875,Z896,Z896⟩,Z1569,Z2359⟩,⟨⟨(R u65 Z405 65),Z3304,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3960,Z1043,Z1043⟩,Z1746,Z2476⟩,⟨⟨Z567,Z3479,Z567,Z567⟩,⟨Z1200,Z4030,Z1200,Z1200⟩,(R u70 Z1941 70),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1425 u91 91),Z4125,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R (R Z2164 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3087 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u91 91),Z3902,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1621,Z2380⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u6 Z1074 6),Z3976,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1830 100),(R u57 Z2506 57)⟩,⟨⟨Z607,Z3521,Z607,Z607⟩,⟨(R u57 Z1234 57),Z4049,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨Z772,Z3722,Z772,Z772⟩,⟨(R (R Z1477 u89 89) u125 125),Z4141,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u123 Z2202 123),Z2829⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3205 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,(R Z3922 u45 45),Z980,Z980⟩,Z1639,Z2414⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u7 Z1116 7),Z3996,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1851 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4081 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2025,Z2758⟩,⟨⟨(R u1 Z808 1),Z3784,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1510,Z4157,Z1510,Z1510⟩,Z2261,Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1516,(R Z4162 u60 60),Z1516,Z1516⟩,(R u100 Z2266 100)⟩,⟨⟨(R u71 Z303 71),Z3211,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z3927,Z988,Z988⟩,(R u1 Z1650 1),Z2422⟩,⟨⟨Z496,Z3382,Z496,Z496⟩,⟨(R u7 Z1126 7),Z4001,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1880,Z2606⟩,⟨⟨(R u6 Z651 6),Z3589,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1325 27),Z4086,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u100 Z2042 100),Z2764⟩⟩,⟨⟨⟨Z35,Z2898,Z35,Z35⟩,⟨Z875,Z3835,Z875,Z875⟩,(R u27 Z1545 27),Z2341⟩,⟨⟨Z368,Z3291,Z368,Z368⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,(R u100 Z1720 100),Z2462⟩,⟨⟨(R Z553 u44 44),Z3433,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1170,Z4018,Z1170,Z1170⟩,(R u6 Z1914 6),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z694 7),Z3644,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1414,(R Z4114 u45 45),Z1414,Z1414⟩,Z2124,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z903 27),Z3880,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1582 u91 91),Z2365⟩,⟨⟨Z428,Z3309,Z428,Z428⟩,⟨(R Z1054 u69 69),Z3965,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1773 100),Z2485⟩,⟨⟨Z575,Z3495,Z575,Z575⟩,⟨Z1212,Z4037,Z1212,Z1212⟩,(R u70 Z1950 70),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z730 71),Z3706,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u61 61),Z4130,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2169 u122 122),Z2808⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3104 u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z3907,Z953,Z953⟩,Z1626,Z2389⟩,⟨⟨Z463,Z3328,Z463,Z463⟩,⟨(R u70 Z1091 70),Z3981,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1838 100),Z2560⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,⟨Z1277,Z4055,Z1277,Z1277⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨Z784,Z3758,Z784,Z784⟩,⟨Z1486,Z4146,Z1486,Z1486⟩,(R Z2218 u105 105),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2883 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3806,Z847,Z847⟩,⟨Z1520,(R Z4166 u60 60),Z1520,Z1520⟩,Z2272⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3931,Z994,Z994⟩,(R u1 Z1658 1),Z2431⟩,⟨⟨Z513,Z3388,Z513,Z513⟩,⟨(R u71 Z1139 71),Z4005,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3598,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4091 u32 32),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u100 Z2049 100),Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2902,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3841,Z882,Z882⟩,Z1550,Z2346⟩,⟨⟨(R u1 Z377 1),Z3297,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z3948,Z1031,Z1031⟩,Z1725,Z2467⟩,⟨⟨Z559,Z3443,Z559,Z559⟩,⟨(R Z1189 u32 32),(R Z4023 u45 45),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1921 6),Z2680⟩,⟨⟨(R u7 Z701 7),Z3663,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,Z4118,Z1418,Z1418⟩,(R (R Z2140 u44 44) u58 58),Z2793⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u123 (R u121 Z3036 121) 123),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z916 27),Z3884,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1614,Z2369⟩,⟨⟨Z437,Z3313,Z437,Z437⟩,⟨(R u6 Z1060 6),Z3969,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1778 100),(R u57 Z2493 57)⟩,⟨⟨Z579,Z3505,Z579,Z579⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4041,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1962 7),Z2701⟩,⟨⟨Z746,Z3712,Z746,Z746⟩,⟨(R Z1454 u61 61),(R Z4134 u45 45),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2185,Z2814⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,(R Z3913 u32 32),Z963,Z963⟩,Z1630,Z2401⟩,⟨⟨Z471,Z3337,Z471,Z471⟩,⟨(R u70 Z1099 70),Z3987,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1843 100),(R Z2566 u58 58)⟩,⟨⟨Z625,Z3564,Z625,Z625⟩,⟨(R Z1291 u58 58),Z4059,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z790,Z3763,Z790,Z790⟩,⟨Z1491,(R Z4150 u60 60),Z1491,Z1491⟩,(R u100 Z2254 100),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2887,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3823,Z858,Z858⟩,Z1526,Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 Z3243 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3935,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2435⟩,⟨⟨(R Z526 u91 91),Z3408,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1148 71),(R Z4009 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z674 70),Z3613,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,(R Z4095 u32 32),Z1375,Z1375⟩,(R u57 Z2067 57),Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2907,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3868,Z892,Z892⟩,Z1562,Z2356⟩,⟨⟨Z391,Z3301,Z391,Z391⟩,⟨Z1037,Z3957,Z1037,Z1037⟩,(R u100 Z1733 100),Z2471⟩,⟨⟨Z564,Z3470,Z564,Z564⟩,⟨Z1194,Z4027,Z1194,Z1194⟩,(R u70 Z1935 70),Z2684⟩,⟨⟨(R u71 Z714 71),Z3670,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1422 u91 91),Z4122,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2154,Z2800⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 Z3083 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3897,Z931,Z931⟩,Z1618,Z2376⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨(R u6 Z1069 6),(R Z3973 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1826 100),(R u57 Z2502 57)⟩,⟨⟨Z592,Z3515,Z592,Z592⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4045 u60 60),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨Z768,Z3718,Z768,Z768⟩,⟨Z1468,(R Z4138 u45 45),Z1468,Z1468⟩,(R (R Z2194 u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3198,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z977 u52 52),Z3919,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1636,Z2411⟩,⟨⟨(R u27 Z477 27),Z3352,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1105,Z3993,Z1105,Z1105⟩,(R u100 Z1848 100),Z2583⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,⟨(R Z1295 u58 58),(R Z4077 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,Z2755⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1505 u32 32),Z4154,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u100 Z2258 100),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3828,Z868,Z868⟩,Z1531,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 Z3255 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1701,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z549 u44 44),Z3417,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1155 71),Z4013,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1903 u69 69),(R u123 Z2640 123)⟩,⟨⟨Z682,Z3635,Z682,Z682⟩,⟨Z1389,(R (R Z4099 u32 32) u60 60),Z1389,Z1389⟩,(R u57 Z2080 57),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2911,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3876,Z897,Z897⟩,Z1570,Z2360⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3305,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1045,(R Z3961 u45 45),Z1045,Z1045⟩,Z1760,Z2481⟩,⟨⟨Z569,Z3483,Z569,Z569⟩,⟨Z1202,Z4031,Z1202,Z1202⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u71 Z723 71),Z3697,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1426 u91 91),Z4126,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R Z2165 u105 105),Z2804⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3088 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u91 91),Z3903,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1622,Z2381⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u6 Z1076 6),Z3977,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1831 100),Z2541⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,⟨(R u57 Z1235 57),(R Z4050 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨Z775,Z3724,Z775,Z775⟩,⟨(R Z1478 u125 125),Z4142,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u123 Z2206 123),Z2833⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3206 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3923,Z981,Z981⟩,Z1640,Z2415⟩,⟨⟨(R u27 Z484 27),Z3375,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1118 7),(R Z3997 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3577,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4082,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2033 u36 36),Z2759⟩,⟨⟨(R u1 Z809 1),Z3786,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1511,Z4158,Z1511,Z1511⟩,Z2262,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3801,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1517,Z4163,Z1517,Z1517⟩,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z308 71),Z3231,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z989,Z3928,Z989,Z989⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4002,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1881,Z2610⟩,⟨⟨(R u6 Z653 6),Z3591,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1328 27),(R Z4087 u60 60),(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u100 Z2043 100),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2899,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3837,Z876,Z876⟩,(R u27 Z1546 27),Z2342⟩,⟨⟨(R u1 Z370 1),Z3292,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3945,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1721 100),Z2463⟩,⟨⟨Z554,Z3434,Z554,Z554⟩,⟨Z1176,(R Z4019 u32 32),Z1176,Z1176⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u7 Z695 7),Z3645,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,Z2126,Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3026 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3881,Z905,Z905⟩,(R Z1583 u91 91),Z2366⟩,⟨⟨Z431,Z3310,Z431,Z431⟩,⟨(R Z1055 u69 69),Z3966,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1774 100),Z2486⟩,⟨⟨Z576,Z3498,Z576,Z576⟩,⟨Z1213,Z4038,Z1213,Z1213⟩,(R u70 Z1951 70),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z732 71),Z3707,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1451 u61 61),Z4131,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2170,Z2811⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z956,Z3908,Z956,Z956⟩,Z1627,Z2390⟩,⟨⟨Z466,Z3331,Z466,Z466⟩,⟨(R u70 Z1093 70),Z3982,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1839 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z618,Z3547,Z618,Z618⟩,⟨Z1280,Z4056,Z1280,Z1280⟩,(R u71 Z1994 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z786,Z3759,Z786,Z786⟩,⟨Z1487,Z4147,Z1487,Z1487⟩,(R u100 Z2251 100),Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2884 u52 52) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3809,Z849,Z849⟩,⟨Z1522,Z4167,Z1522,Z1522⟩,Z2304⟩,⟨⟨(R u71 Z312 71),(R (R Z3236 u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z3932,Z995,Z995⟩,(R u65 Z1670 65),Z2432⟩,⟨⟨(R Z521 u91 91),Z3390,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1142 71),Z4006,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3602,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4092 u32 32),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2051,Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2903,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3854,Z884,Z884⟩,(R u27 Z1552 27),Z2348⟩,⟨⟨(R u1 Z379 1),Z3298,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3951,Z1032,Z1032⟩,Z1727,Z2468⟩,⟨⟨Z560,Z3445,Z560,Z560⟩,⟨Z1190,Z4024,Z1190,Z1190⟩,(R u6 Z1923 6),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z703 7),Z3665,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4119,Z1419,Z1419⟩,(R (R Z2141 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u123 (R u121 Z3037 121) 123),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z921,Z3885,Z921,Z921⟩,Z1615,Z2371⟩,⟨⟨Z440,Z3314,Z440,Z440⟩,⟨(R u6 Z1063 6),Z3970,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨Z580,Z3509,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4042,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨Z752,Z3713,Z752,Z752⟩,⟨Z1456,(R Z4135 u45 45),Z1456,Z1456⟩,Z2188,Z2815⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u52 52),(R Z3914 u32 32),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1633,(R Z2404 u45 45)⟩,⟨⟨Z472,Z3339,Z472,Z472⟩,⟨(R u70 Z1100 70),Z3988,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1845 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3566,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),(R Z4060 u60 60),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z791,Z3775,Z791,Z791⟩,⟨Z1499,Z4151,Z1499,Z1499⟩,Z2255,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2888,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3824,Z860,Z860⟩,Z1528,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u123 Z3244 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3936,Z1001,Z1001⟩,Z1693,Z2437⟩,⟨⟨Z527,Z3410,Z527,Z527⟩,⟨(R u71 Z1150 71),(R Z4010 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),(R u123 Z2637 123)⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1377 27),(R Z4096 u32 32),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2072 57),Z2781⟩⟩,⟨⟨⟨Z88,Z2908,Z88,Z88⟩,⟨Z894,Z3873,Z894,Z894⟩,Z1563,Z2357⟩,⟨⟨(R u65 Z396 65),Z3302,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z3958,Z1039,Z1039⟩,Z1736,Z2473⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,(R u70 Z1938 70),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z717 71),Z3689,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1423 u91 91),(R Z4123 u45 45),(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2156,Z2801⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3084 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3900,Z937,Z937⟩,Z1619,Z2377⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨(R u6 Z1071 6),(R Z3974 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1827 100),(R u57 Z2503 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3517,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4046,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨Z769,Z3719,Z769,Z769⟩,⟨(R Z1475 u89 89),(R Z4139 u45 45),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2195 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3200,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z978,Z3920,Z978,Z978⟩,Z1637,Z2412⟩,⟨⟨Z478,Z3353,Z478,Z478⟩,⟨Z1110,Z3994,Z1110,Z1110⟩,(R u100 Z1849 100),Z2586⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4079,Z1307,Z1307⟩,Z2011,Z2756⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1508,(R Z4155 u60 60),Z1508,Z1508⟩,Z2259,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2893,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3829,Z870,Z870⟩,Z1532,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u123 Z3256 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3941,Z1013,Z1013⟩,Z1710,(R Z2459 u64 64)⟩,⟨⟨(R Z550 u44 44),Z3424,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z4014,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R Z2643 u113 113)⟩,⟨⟨Z686,Z3639,Z686,Z686⟩,⟨(R (R Z1401 u32 32) u60 60),(R Z4100 u32 32),(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R Z2086 u45 45),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3877,Z898,Z898⟩,Z1575,Z2361⟩,⟨⟨Z421,Z3306,Z421,Z421⟩,⟨Z1048,(R Z3962 u45 45),Z1048,Z1048⟩,Z1763,Z2482⟩,⟨⟨Z570,Z3488,Z570,Z570⟩,⟨Z1204,Z4032,Z1204,Z1204⟩,(R u70 Z1946 70),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z726 71),Z3699,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1428,Z4127,Z1428,Z1428⟩,(R (R Z2166 u105 105) u122 122),Z2805⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3095,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u91 91),Z3904,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1623,Z2382⟩,⟨⟨Z457,Z3324,Z457,Z457⟩,⟨(R u6 Z1077 6),Z3978,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1833 100),Z2547⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨Z777,Z3746,Z777,Z777⟩,⟨(R (R Z1479 u89 89) u125 125),Z4143,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2214,Z2834⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3924,Z984,Z984⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,⟨(R u7 Z1120 7),(R Z3998 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1864,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3578,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4083,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2034 u36 36),Z2760⟩,⟨⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1512,(R Z4159 u60 60),Z1512,Z1512⟩,(R u100 Z2263 100),Z2856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2880 u52 52) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3803,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1518,Z4164,Z1518,Z1518⟩,Z2268⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3929,Z990,Z990⟩,(R u1 Z1655 1),Z2429⟩,⟨⟨Z504,Z3385,Z504,Z504⟩,⟨(R u7 Z1129 7),Z4003,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1883,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1333 27),Z4088,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2045,Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2900,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3839,Z878,Z878⟩,(R u27 Z1547 27),Z2343⟩,⟨⟨(R u1 Z373 1),Z3293,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3946,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1722 100),Z2464⟩,⟨⟨Z555,Z3437,Z555,Z555⟩,⟨(R Z1184 u32 32),Z4021,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u7 Z697 7),Z3651,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4116,Z1416,Z1416⟩,Z2135,Z2791⟩⟩,⟨⟨⟨Z141,(R u123 (R u121 Z3027 121) 123),Z141,Z141⟩,⟨(R u27 Z907 27),Z3882,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1585 u91 91),Z2367⟩,⟨⟨Z433,Z3311,Z433,Z433⟩,⟨(R Z1056 u69 69),Z3967,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1775 100),Z2487⟩,⟨⟨Z577,Z3500,Z577,Z577⟩,⟨Z1214,(R Z4039 u45 45),Z1214,Z1214⟩,Z1952,Z2695⟩,⟨⟨Z735,Z3708,Z735,Z735⟩,⟨(R Z1452 u61 61),(R Z4132 u45 45),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2181,Z2812⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3178,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3911,Z957,Z957⟩,Z1628,Z2392⟩,⟨⟨Z468,Z3333,Z468,Z468⟩,⟨(R u70 Z1095 70),Z3983,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1841 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,⟨Z1281,Z4057,Z1281,Z1281⟩,(R u71 Z1997 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z787,Z3760,Z787,Z787⟩,⟨Z1488,Z4148,Z1488,Z1488⟩,Z2252,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2885 u52 52) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3816,Z854,Z854⟩,Z1523,Z2306⟩,⟨⟨(R u71 Z313 71),(R (R Z3237 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,(R Z3933 u60 60),Z998,Z998⟩,(R u65 Z1673 65),Z2433⟩,⟨⟨(R Z524 u91 91),Z3401,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1144 71),Z4007,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3603,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1347 27) u59 59),(R (R Z4093 u32 32) u45 45),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u100 Z2054 100),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2905,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3861,Z886,Z886⟩,(R u27 Z1553 27),(R Z2351 u45 45)⟩,⟨⟨(R u1 Z382 1),Z3299,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,(R Z3953 u32 32),Z1034,Z1034⟩,(R u100 Z1730 100),Z2469⟩,⟨⟨Z561,Z3446,Z561,Z561⟩,⟨Z1191,Z4025,Z1191,Z1191⟩,(R u6 Z1924 6),Z2682⟩,⟨⟨(R u7 Z704 7),Z3666,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1420,(R Z4120 u60 60),Z1420,Z1420⟩,(R Z2142 u58 58),Z2796⟩⟩,⟨⟨⟨Z188,(R u123 (R u121 Z3039 121) 123),Z188,Z188⟩,⟨Z925,Z3886,Z925,Z925⟩,Z1616,Z2372⟩,⟨⟨Z442,Z3315,Z442,Z442⟩,⟨(R u6 Z1065 6),Z3971,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨Z583,Z3510,Z583,Z583⟩,⟨(R u57 Z1225 57),Z4043,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2707⟩,⟨⟨(R Z760 u32 32),Z3715,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1457,(R Z4136 u45 45),Z1457,Z1457⟩,(R (R Z2191 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3183 u58 58) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z974 u52 52),Z3917,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1634,Z2409⟩,⟨⟨Z473,Z3341,Z473,Z473⟩,⟨(R u70 Z1102 70),(R Z3989 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1846 100),Z2579⟩,⟨⟨(R Z628 u69 69),Z3568,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4061,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,⟨Z1500,Z4152,Z1500,Z1500⟩,Z2256,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2889,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3826,Z863,Z863⟩,Z1529,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3247,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3937,Z1002,Z1002⟩,Z1698,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z528,Z3412,Z528,Z528⟩,⟨(R u71 Z1152 71),Z4011,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),(R u123 Z2638 123)⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1378 27),(R Z4097 u32 32),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u57 Z2074 57),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3874,Z895,Z895⟩,Z1564,Z2358⟩,⟨⟨(R u65 Z399 65),Z3303,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z3959,Z1041,Z1041⟩,Z1744,Z2475⟩,⟨⟨Z566,Z3475,Z566,Z566⟩,⟨Z1198,(R Z4029 u60 60),Z1198,Z1198⟩,(R u70 Z1940 70),Z2686⟩,⟨⟨(R u71 Z720 71),Z3690,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1424 u91 91),Z4124,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2161,Z2802⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3085 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),Z3901,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1620,Z2378⟩,⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R u6 Z1073 6),Z3975,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1828 100),(R u57 Z2505 57)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3519,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4047,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨Z771,Z3721,Z771,Z771⟩,⟨(R (R Z1476 u89 89) u125 125),Z4140,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2196 u59 59),Z2824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3204,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,(R Z3921 u45 45),Z979,Z979⟩,Z1638,Z2413⟩,⟨⟨(R u27 Z480 27),Z3372,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1113 7),Z3995,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1850 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4080,Z1312,Z1312⟩,Z2019,Z2757⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1509,Z4156,Z1509,Z1509⟩,(R u100 Z2260 100),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3830,Z872,Z872⟩,Z1533,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3257,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1017,Z3942,Z1017,Z1017⟩,(R Z1715 u36 36),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3425,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,Z4015,Z1158,Z1158⟩,(R u6 Z1909 6),Z2674⟩,⟨⟨(R u7 Z688 7),Z3641,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1412,(R Z4101 u32 32),Z1412,Z1412⟩,Z2117,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z900 27),Z3878,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1576,Z2362⟩,⟨⟨Z424,Z3307,Z424,Z424⟩,⟨(R Z1051 u69 69),Z3963,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1768 u36 36),Z2483⟩,⟨⟨Z572,Z3489,Z572,Z572⟩,⟨Z1207,Z4034,Z1207,Z1207⟩,(R u70 Z1947 70),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z727 71),Z3701,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1433,Z4128,Z1433,Z1433⟩,(R (R Z2167 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3096,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3905,Z951,Z951⟩,Z1624,Z2387⟩,⟨⟨Z459,Z3325,Z459,Z459⟩,⟨(R u70 Z1086 70),Z3979,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1836 100),Z2548⟩,⟨⟨Z612,Z3525,Z612,Z612⟩,⟨Z1274,Z4053,Z1274,Z1274⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨Z778,Z3754,Z778,Z778⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4144 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u123 Z2215 123),Z2835⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3209 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3925,Z985,Z985⟩,(R u1 Z1647 1),Z2420⟩,⟨⟨(R u27 Z490 27),Z3378,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1122 7),Z3999,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1874 u5 5) u45 45),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3579,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4084,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u100 Z2038 100),Z2761⟩,⟨⟨Z814,Z3789,Z814,Z814⟩,⟨Z1513,Z4160,Z1513,Z1513⟩,(R u100 Z2264 100),Z2857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
