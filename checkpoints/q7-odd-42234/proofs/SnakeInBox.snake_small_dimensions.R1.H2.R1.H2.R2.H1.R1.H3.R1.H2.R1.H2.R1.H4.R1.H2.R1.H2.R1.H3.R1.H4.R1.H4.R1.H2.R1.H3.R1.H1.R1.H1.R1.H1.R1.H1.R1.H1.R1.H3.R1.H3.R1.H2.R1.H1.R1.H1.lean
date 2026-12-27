import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2455914 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 7315267629) (lf 5167996997) (lf 1062978719843958954)) (node (node (lf 954862087519273109) (lf 139650057355316) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824083) (lf 51132995624981) (lf 132507192074449)) (node (lf 14832378013) (lf 499765) (lf 53332555767837) (lf 141304291852528)) (node (lf 810742502202319010) (lf 47833655337027) (lf 1859683) (lf 3424565))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 15906480325) (lf 62129856929895)) (node (node (lf 1253401) (lf 128656283091016) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 1540282755446358086) (lf 9445818464106941382832)) (node (lf 10805829787) (lf 516127) (lf 69825498701911) (lf 3514795)) (node (lf 127005338427555) (lf 127008023060679) (lf 1612345298024710182) (lf 3473729))) (node (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 16040714443) (lf 140203907735787)) (node (node (lf 101715631349897) (lf 131955757547606) (lf 101715631349897) (lf 101715631349897)) (lf 136351858458792) (lf 123709622509769) (lf 141303956054201)) (node (lf 6509830169) (lf 4228358177) (lf 17114587351) (lf 3326223)) (node (lf 101716705222821) (lf 1477224663142137864) (lf 132506789404873) (lf 3342667))) (node (node (node (lf 10182836931263069331474) (lf 1376296) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 97318457409704) (lf 132505178595529) (lf 9372026984762366017710)) (node (node (lf 12550627475) (lf 136354877866086) (lf 12550627475) (lf 12550627475)) (lf 102816351084699) (lf 9150593986187843240136) (lf 210015244632158)) (node (lf 11476967587) (lf 15235375299) (lf 141302345490649) (lf 3211553)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 61030211084331) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 7315529805) (lf 7315742797)) (node (node (lf 5838675991) (lf 123157785346106) (lf 5838675991) (lf 5838675991)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 132507191877809)) (node (lf 8117414157133615939732) (lf 4094074909) (lf 6241820701) (lf 3162371)) (node (lf 98967590600869) (lf 56630687899719) (lf 7181459523) (lf 3424567))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (lf 3154468903) (lf 5436465223) (lf 69826572574823)) (node (node (lf 1261025489527685128) (lf 117661971955796) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3422871575) (lf 122610110881991) (lf 679987)) (node (lf 10671579287) (lf 8523341883) (lf 69825364418639) (lf 3227913)) (node (lf 126455515504802) (lf 127008023109831) (lf 128108608643271) (lf 3178821))) (node (node (node (lf 10403094675) (lf 1245208) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455804051482) (lf 119311441666201) (lf 140754200232120)) (node (lf 88521290514584) (lf 175926021685280) (lf 140202699579599) (lf 3227925)) (node (lf 101716705222793) (lf 119311039013063) (lf 128108608430249) (lf 3391829))) (node (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 132506252353737) (lf 9372022478413690945710)) (node (node (lf 2214830101) (lf 139653681234026) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 14967087307) (lf 141304358887615)) (node (lf 12013854883) (lf 46734412128323) (lf 141302345474265) (lf 3211559)) (node (lf 129204361715875) (lf 8560262142083443769480) (lf 13355938164705535475754) (lf 3490145)))) (node (node (node (node (lf 145138219417609) (lf 3424627) (lf 145138219417609) (lf 145138219417609)) (lf 11879686309) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 87421443301523) (lf 131953878499386) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 121510330671253) (lf 141303419347121)) (node (lf 4228128799) (lf 103916332548252) (lf 15101304989) (lf 3227907)) (node (lf 56628003282983) (lf 12027664488512367419458) (lf 15504007331) (lf 3359035))) (node (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 7449731143) (lf 69826438324327)) (node (node (lf 101715631349911) (lf 128657088397396) (lf 101715631349911) (lf 101715631349911)) (lf 170427658059798) (lf 999917878962077846) (lf 2039929)) (node (lf 14966579351) (lf 8523341855) (lf 12913288357382309134366) (lf 3260685)) (node (lf 1333091880732508196) (lf 1035945575865450695) (lf 131407143297191) (lf 3162439))) (node (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 62127843418185) (lf 140203773485287)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 105016045559987) (lf 123709622493337) (lf 884828)) (node (lf 1335331) (lf 4765294659) (lf 53332690051153) (lf 3227927)) (node (lf 8560118005452542083208) (lf 128106595147913) (lf 136904835670185) (lf 3408215))) (node (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 483379) (lf 1080987069898670280) (lf 1657386792662171696)) (node (lf 6241361941) (lf 499771) (lf 14899970250) (lf 140754603065534)) (node (lf 8338730055520019054755) (lf 117111747289283) (lf 141302345474209) (lf 3162411)) (node (lf 1053937981860438178) (lf 13893214411) (lf 130307900137643) (lf 3424615)))) (node (node (node (node (lf 13423149193) (lf 3375481) (lf 13423149193) (lf 13423149193)) (lf 15906218149) (lf 14027432133) (lf 131957302050988)) (node (node (lf 86871620378770) (lf 117661166649416) (lf 86871620378770) (lf 86871620378770)) (lf 101716973625493) (lf 118761551593620) (lf 9445818464107210014928)) (node (lf 6375596059) (lf 516155) (lf 123709890928797) (lf 3350935)) (node (lf 10847144907794660253730) (lf 118210990497987) (lf 1892455) (lf 3350935))) (node (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14966989007) (lf 69826438324271)) (node (node (lf 119307817394325) (lf 123159664394326) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 123709622509781) (lf 3080313)) (node (lf 2214846489) (lf 139650796044462) (lf 15101321375) (lf 3211535)) (node (lf 101716705222823) (lf 40136939708425) (lf 1044962122311188646) (lf 3424585))) (node (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 12396716465226540220488) (lf 140203773485231)) (node (node (lf 12550643867) (lf 2031736) (lf 12550643867) (lf 12550643867)) (lf 103916399583387) (lf 136904298930377) (lf 7248511036)) (node (lf 3422871587) (lf 13624713411) (lf 1585320401457348640) (lf 3522841)) (node (lf 10994520702001000833058) (lf 128107668906181) (lf 1117020816129196200) (lf 3539287))) (node (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 5704933395) (lf 141303419363565)) (node (lf 12684861595) (lf 4094124077) (lf 14899822746) (lf 141304358969585)) (node (lf 95119098552483) (lf 116561655931074) (lf 9445746397716005191840) (lf 3309867)) (node (lf 4094009387) (lf 15772278987) (lf 129207851638955) (lf 3457387))))) (node (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (lf 4094009381) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 51132995510293) (lf 132507192074417)) (node (lf 12684861589) (lf 499757) (lf 6510321741) (lf 141304291852512)) (node (lf 94569275629730) (lf 56629748359235) (lf 7181492323) (lf 3506485))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 15906611405) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 131954818023496) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 1540282755446358038) (lf 9445818463007429755056)) (node (lf 10805829783) (lf 1040447) (lf 53332690001951) (lf 3547567)) (node (lf 95668787273890) (lf 118211393151171) (lf 1612349146650951718) (lf 3506497))) (node (node (node (lf 5570224147) (lf 116558433779736) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 14966972615) (lf 132507192090831)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 136351858360472) (lf 136904298930391) (lf 136904835801273)) (node (lf 10625756950164884652056) (lf 4228259873) (lf 14967038111) (lf 3424531)) (node (lf 128104984289445) (lf 114912455614661) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 10182981046451145187346) (lf 126455112319016) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 131953275027628) (lf 132506252353743) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 8265118743802991411352) (lf 210015244632126)) (node (lf 12013838499) (lf 1017924579749298371) (lf 141302345490641) (lf 3277089)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 59930565173291) (lf 3342687)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 6241755205) (lf 7315742765)) (node (node (lf 5838659603) (lf 1523770) (lf 5838659603) (lf 5838659603)) (lf 1387141674136010772) (lf 121510599237829) (lf 141303419347177)) (node (lf 1302559) (lf 103916399665325) (lf 12839366271999003951132) (lf 3187075)) (node (lf 1368103) (lf 47834057990211) (lf 7181459491) (lf 3473719))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 7449468971) (lf 6376005711) (lf 62129856897103)) (node (node (lf 1261025489527668744) (lf 123159530176596) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228177943) (lf 122610110881943) (lf 203416228479026)) (node (lf 12819095707) (lf 69823216705583) (lf 69825364418591) (lf 3178765)) (node (lf 1384489) (lf 963883583378350274) (lf 128108608643239) (lf 3195205))) (node (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 1712209) (lf 132507192058031)) (node (node (lf 7969822186296669536392) (lf 128657893703776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 136903762043033) (lf 136904768684216)) (node (lf 123156108132508) (lf 175926021586976) (lf 140202699579551) (lf 3277077)) (node (lf 128105521225897) (lf 114912455614601) (lf 136905372803273) (lf 3424597))) (node (node (node (lf 117108257235091) (lf 139649252048936) (lf 117108257235091) (lf 117108257235091)) (lf 434227) (lf 1008921229322191048) (lf 1974385)) (node (node (lf 4093911069) (lf 136355548954736) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 14967087259) (lf 141304358756543)) (node (lf 15235080355) (lf 46734412161093) (lf 123709890961569) (lf 3309863)) (node (lf 129205167055019) (lf 8560262142083443753096) (lf 13355938164155175485482) (lf 3514795)))) (node (node (node (node (lf 110512261243017) (lf 3473779) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 13758980293) (lf 132507057873101)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995733) (lf 120960776315076) (lf 141303419314385)) (node (lf 6375612447) (lf 103916332482716) (lf 14832804045) (lf 3260675)) (node (lf 6912548903) (lf 12027736546106405347394) (lf 15772442819) (lf 3391803))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 7449862223) (lf 61030076833871)) (node (node (lf 119307280507017) (lf 131955623329876) (lf 119307280507017) (lf 119307280507017)) (lf 170428463366166) (lf 122060287959190) (lf 3080313)) (node (lf 14966841503) (lf 140200551866543) (lf 15101321431) (lf 3293453)) (node (lf 1333091880732508168) (lf 1035945575865442498) (lf 1071984270166999238) (lf 3227975))) (node (node (node (lf 801725406134829203) (lf 139648178307096) (lf 801725406134829203) (lf 801725406134829203)) (lf 7583703085) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 1270031589472165906) (lf 1884262) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105016045559979) (lf 136903762026697) (lf 884796)) (node (lf 2617548835) (lf 5033730115) (lf 53332690051105) (lf 3375385)) (node (lf 8560118009301034123400) (lf 119311039013061) (lf 1117024664621465800) (lf 3424599))) (node (node (node (lf 99516339658901) (lf 117659824472116) (lf 99516339658901) (lf 99516339658901)) (lf 417827) (lf 1080987069898653896) (lf 1657386792661942320)) (node (lf 6241624093) (lf 33539064504365) (lf 14899970202) (lf 140754602934462)) (node (lf 29139809902627) (lf 117111747322053) (lf 141302345375905) (lf 3195179)) (node (lf 1053944578930204834) (lf 13758980291) (lf 131407411962059) (lf 3457383)))) (node (node (node (node (lf 368669) (lf 3408249) (lf 368669) (lf 368669)) (lf 15906349229) (lf 14832771277) (lf 130307833036972)) (node (node (lf 117657945956498) (lf 123158724870216) (lf 117657945956498) (lf 117657945956498)) (lf 103915996881045) (lf 120960574849172) (lf 9445818464107210014896)) (node (lf 4228112407) (lf 4228341791) (lf 1008927826794610844) (lf 3416479)) (node (lf 96218610196643) (lf 127007083520195) (lf 61029808365607) (lf 3375425))) (node (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 16040730831) (lf 69826438291535)) (node (node (lf 101715094446217) (lf 1753174) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 119311441764553) (lf 3080313)) (node (lf 6509830175) (lf 139650796044446) (lf 140202833862871) (lf 3244303)) (node (lf 101716168335497) (lf 1477224663142154308) (lf 1071984270166769830) (lf 3457353))) (node (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849709) (lf 12396716473473078771788) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 2080894) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276715) (lf 123709622395033) (lf 7248511036)) (node (lf 3422904355) (lf 15235326147) (lf 1585320401457250336) (lf 3162395)) (node (lf 10994736874783114616866) (lf 119310502109321) (lf 1117024664621220008) (lf 3277149))) (node (node (node (lf 810733705035423890) (lf 128654940913716) (lf 810733705035423890) (lf 810733705035423890)) (lf 12148170915) (lf 5839151171) (lf 132507192107217)) (node (lf 14832345243) (lf 4094124061) (lf 1810525) (lf 141304358969569)) (node (lf 99517145063587) (lf 116561924366530) (lf 9445746397716005126304) (lf 3211569)) (node (lf 7315234859) (lf 15772246211) (lf 1071986469458690250) (lf 3195245))))) (node (node (node (node (node (lf 141841429446674) (lf 3408241) (lf 141841429446674) (lf 141841429446674)) (lf 7315234853) (lf 5436448837) (lf 1941613)) (node (node (lf 1677910035) (lf 116560715481146) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 1531274456545771588) (lf 141303419363537)) (node (lf 14832345237) (lf 499741) (lf 6510321693) (lf 141304291786976)) (node (lf 98967322140834) (lf 47834058006599) (lf 6913024067) (lf 3359031))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 1261025489527685140) (lf 136352864600136) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 1540278906820018198) (lf 811091)) (node (lf 12819112095) (lf 8523341871) (lf 69825498701903) (lf 3383707)) (node (lf 126455112851618) (lf 127007486173379) (lf 13208364209366475784230) (lf 3522881))) (node (node (node (lf 82814444134824463330082835) (lf 117657945423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 16040714439) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 139652339056726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 123709622509721) (lf 140754200363224)) (node (lf 123705863954585) (lf 4094042145) (lf 17114587343) (lf 3178773)) (node (lf 128105521160357) (lf 128106595147973) (lf 136904835915977) (lf 3342673))) (node (node (node (lf 10182981059645553156114) (lf 128654135607336) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 131953275027624) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 2214830107) (lf 131957099724906) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 9150593986187843240088) (lf 210015244501054)) (node (lf 15235063971) (lf 1613893) (lf 141302345490593) (lf 3309861)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 61030076801067) (lf 3375457)))) (node (node (node (node (lf 13020446866) (lf 3359091) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 7315497029) (lf 7584194637)) (node (node (lf 5838725143) (lf 126456320278586) (lf 5838725143) (lf 5838725143)) (lf 103916265447603) (lf 121510599237781) (lf 132507057856721)) (node (lf 2214846491) (lf 103916399665309) (lf 15101305045) (lf 3195139)) (node (lf 2751782947) (lf 56630687883331) (lf 15772475619) (lf 3506487))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 4228243495) (lf 7449747535) (lf 69826572574799)) (node (node (lf 101715094462613) (lf 1736788) (lf 101715094462613) (lf 101715094462613)) (lf 170428463464486) (lf 122609976533143) (lf 1859763)) (node (lf 14966579355) (lf 69823216705567) (lf 12913153249393488019486) (lf 3195149)) (node (lf 26940786663461) (lf 1035941177416278210) (lf 131407277777095) (lf 3227973))) (node (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 7583703087) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584825526706189451290) (lf 123709622493385) (lf 1153058409375531192)) (node (lf 123156108132504) (lf 175925887369248) (lf 9371954918370892693662) (lf 3162391)) (node (lf 6789194545579406164104) (lf 128107668906183) (lf 136905372803241) (lf 3490133))) (node (node (node (lf 99516339626131) (lf 102266661453876) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1080978823360118984) (lf 62129856946257)) (node (node (lf 6241394717) (lf 139654083887216) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 14832722075) (lf 140203773386943)) (node (lf 12013887651) (lf 1459208065542299714) (lf 141302345474257) (lf 3375401)) (node (lf 129205167022243) (lf 1663051) (lf 131407546245323) (lf 3359079)))) (node (node (node (node (lf 11275534473) (lf 3539315) (lf 11275534473) (lf 11275534473)) (lf 15906250925) (lf 14832738507) (lf 132507057873069)) (node (node (lf 118208171548823) (lf 139650460008506) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 990910679573102740) (lf 141303419314353)) (node (lf 2080595991) (lf 103915929829532) (lf 14832803997) (lf 3285391)) (node (lf 6912532515) (lf 12027736550504854511682) (lf 15772442787) (lf 3440955))) (node (node (node (lf 13825851550) (lf 3473791) (lf 13825851550) (lf 13825851550)) (lf 11879702695) (lf 14027448523) (lf 61030076833839)) (node (node (lf 119309428007063) (lf 136353669906516) (lf 119309428007063) (lf 119309428007063)) (lf 1396149972701069334) (lf 118761685827734) (lf 3080313)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 15101321423) (lf 3326221)) (node (lf 1333091880732491784) (lf 1646665) (lf 1071984270166999206) (lf 3342663))) (node (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 7583703081) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 10671595675) (lf 1917034) (lf 10671595675) (lf 10671595675)) (lf 105016045559963) (lf 119311307448473) (lf 753724)) (node (lf 2885984291) (lf 6644359235) (lf 53332555735073) (lf 3424537)) (node (lf 8560118009301034107016) (lf 128107132035269) (lf 1117024664621465768) (lf 3473751))) (node (node (node (lf 117108525703317) (lf 123157382692916) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 5839167571) (lf 1657386792527724592)) (node (lf 10805813403) (lf 33539064504349) (lf 122060556288154) (lf 1153061708313116862)) (node (lf 29140078370853) (lf 954875284611965122) (lf 9445746397716005191888) (lf 3244331)) (node (lf 1417261) (lf 15772262603) (lf 131407411962027) (lf 3539303)))) (node (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 15906513101) (lf 131957301805228)) (node (node (lf 117658348617879) (lf 1638472) (lf 117658348617879) (lf 117658348617879)) (lf 846777897163571364) (lf 1761367) (lf 8892402629997261095088)) (node (lf 6375596055) (lf 8523341883) (lf 1826911) (lf 3449251)) (node (lf 127004935774371) (lf 118211393167559) (lf 1612349146651181126) (lf 3408193))) (node (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 13893198023) (lf 69826438291503)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 136901614182553) (lf 136903762043093) (lf 141303956185305)) (node (lf 2214830105) (lf 139650795946142) (lf 140202833862815) (lf 3260687)) (node (lf 128105521160359) (lf 1477220814650114056) (lf 1071983720075411622) (lf 3195211))) (node (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 132505178595533) (lf 140203773452463)) (node (node (lf 10671579283) (lf 128658296356966) (lf 10671579283) (lf 10671579283)) (lf 105015911276699) (lf 136904298930329) (lf 2089087)) (node (lf 6644129827) (lf 13624729795) (lf 1585320401323032608) (lf 3244315)) (node (lf 102816082665643) (lf 128106595131529) (lf 1925227) (lf 3162463))) (node (node (node (lf 954848893111279762) (lf 131953475846196) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170899) (lf 5839151123) (lf 132507192107185)) (node (lf 10805813397) (lf 4094074925) (lf 53332555767885) (lf 141304358904033)) (node (lf 99517413499043) (lf 116561924391109) (lf 9445746397715736690848) (lf 3375413)) (node (lf 3288703013) (lf 1053955576194228418) (lf 1071986469458690218) (lf 3309933))))) (node (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 6241787981) (lf 7584194667)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125476) (lf 1531274456545771540) (lf 141303419363505)) (node (lf 14832607389) (lf 4094074925) (lf 6241820749) (lf 141303889133792)) (node (lf 98967590576290) (lf 56630151028807) (lf 6913024035) (lf 3408183))) (node (node (node (lf 13691617436) (lf 3187075) (lf 13691617436) (lf 13691617436)) (lf 7449485359) (lf 1695823) (lf 62129856929839)) (node (node (lf 1261021641035644936) (lf 139651399532616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228276247) (lf 1540282755446259734) (lf 811059)) (node (lf 14966595743) (lf 8523341855) (lf 69825498701855) (lf 3211529)) (node (lf 126455515512999) (lf 127008023044291) (lf 131407277777123) (lf 3547567))) (node (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 16040845519) (lf 140203907735783)) (node (node (lf 7969714099905612644488) (lf 1835104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 136903762043081) (lf 140754200363192)) (node (lf 123705863938201) (lf 175926021685296) (lf 17114587295) (lf 3195157)) (node (lf 128104447385737) (lf 110514274869385) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 10182981059645553180693) (lf 131952670539816) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 131953275011240) (lf 132506252353741) (lf 9372026984762097385646)) (node (node (lf 6241361947) (lf 136355146301546) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 9150593986187843141784) (lf 141304358887647)) (node (lf 11476983971) (lf 46734143692867) (lf 123709890961617) (lf 3162407)) (node (lf 102816082649251) (lf 8560262138234951729288) (lf 13355938164705535475786) (lf 3440993)))) (node (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 7315628109) (lf 7584194605)) (node (node (lf 10256777031044749778962) (lf 128655343566906) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 101716973740181) (lf 119311307415701) (lf 132507057856689)) (node (lf 2214846487) (lf 103916332548268) (lf 15101305037) (lf 3219847)) (node (lf 56627600613411) (lf 56630687948871) (lf 15504007363) (lf 3522871))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 6375989319) (lf 69826572574767)) (node (node (lf 119307280507029) (lf 126458065109076) (lf 119307280507029) (lf 119307280507029)) (lf 170428463464470) (lf 122060287959238) (lf 1851570)) (node (lf 12819095703) (lf 8523341871) (lf 12913288357932668928030) (lf 3244301)) (node (lf 26940786663433) (lf 1035945575462789314) (lf 128108608413863) (lf 3342661))) (node (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (lf 3288703017) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 7969822190145161560200) (lf 136354475212896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834533905444192282) (lf 136904298930389) (lf 7315628093)) (node (lf 123156108116120) (lf 1597507) (lf 1843297) (lf 3211543)) (node (lf 8560081976655523119240) (lf 119310502125705) (lf 132506789159081) (lf 3359063))) (node (node (node (lf 117108525670547) (lf 109963242962996) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 1080987069898670284) (lf 1657386792662171728)) (node (node (lf 4093878293) (lf 139654620758136) (lf 4093878293) (lf 4093878293)) (lf 4094124085) (lf 14966939803) (lf 140754603065566)) (node (lf 15235113123) (lf 117111478853827) (lf 123709890896033) (lf 3457321)) (node (lf 837765199746654370) (lf 1486230763086635074) (lf 131407546245291) (lf 3408231)))) (node (node (node (node (lf 13423018121) (lf 3252619) (lf 13423018121) (lf 13423018121)) (lf 12684992677) (lf 15906480331) (lf 131957302051020)) (node (node (lf 118208171532435) (lf 116561655005256) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 120960776315028) (lf 132506789224625)) (node (lf 4228112411) (lf 1564735) (lf 123709890928845) (lf 3326211)) (node (lf 6912598055) (lf 113812943986883) (lf 1053968771877191842) (lf 3522875))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14027448519) (lf 69826438324303)) (node (node (lf 88520954912905) (lf 139652204838996) (lf 88520954912905) (lf 88520954912905)) (lf 101716973658265) (lf 122060220711062) (lf 3080313)) (node (lf 1318945) (lf 105015844126878) (lf 17114603743) (lf 3162383)) (node (lf 128104447402149) (lf 44535120453701) (lf 8781695141208057757862) (lf 3375433))) (node (node (node (lf 29138736029715) (lf 102265856147496) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914795126824) (lf 12396644407632502292552) (lf 140203773485263)) (node (node (lf 10537361555) (lf 1966192) (lf 10537361555) (lf 10537361555)) (lf 103916399648923) (lf 136903762026649) (lf 7248511036)) (node (lf 2886000675) (lf 13356277955) (lf 1585320401457348688) (lf 3490073)) (node (lf 1400875) (lf 114912455598217) (lf 1080992019110232232) (lf 3490135))) (node (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 5704933443) (lf 132507192107241)) (node (lf 10537361557) (lf 4094124085) (lf 14765605018) (lf 140203706269886)) (node (lf 1315075283132653602) (lf 112163609419970) (lf 8302034753247350751392) (lf 3260715)) (node (lf 3020251173) (lf 13893198019) (lf 131407411765419) (lf 3391851)))) (node (node (node (node (lf 147339658756124) (lf 3449251) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 14832738501) (lf 1957999)) (node (node (lf 117658348609682) (lf 126457259802696) (lf 117658348609682) (lf 117658348609682)) (lf 846777897163571348) (lf 47834326425623) (lf 9445818464107209818288)) (node (lf 6375858207) (lf 516143) (lf 53332690001999) (lf 3482023)) (node (lf 127005338443943) (lf 127007486189767) (lf 1612349146651181094) (lf 3440961))) (node (node (node (lf 5570207763) (lf 102264782405656) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 14966972619) (lf 132507192090855)) (node (node (lf 119309428007061) (lf 128657222615126) (lf 119309428007061) (lf 119309428007061)) (lf 101716906541208) (lf 119311441764505) (lf 141303956185273)) (node (lf 6509830173) (lf 1144019321196232862) (lf 14967038159) (lf 3293455)) (node (lf 128104447402121) (lf 1477224663142154248) (lf 136905372803303) (lf 3244363))) (node (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 123709085573321) (lf 9372026984762366017742)) (node (node (lf 12550660251) (lf 131956831289446) (lf 12550660251) (lf 12550660251)) (lf 105015911211163) (lf 136903761928345) (lf 69826438225983)) (node (lf 11208532131) (lf 15235342531) (lf 123710025179345) (lf 3277083)) (node (lf 129204361732267) (lf 128107668971721) (lf 61030211084387) (lf 3277151))) (node (node (node (lf 954862087519248530) (lf 136351522422836) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550824099) (lf 1744981) (lf 141303419363561)) (node (lf 12684894365) (lf 4094074909) (lf 6510321749) (lf 141303956250849)) (node (lf 99517413531813) (lf 1630279) (lf 9445746396616225063072) (lf 3391797)) (node (lf 4094042157) (lf 1679437) (lf 1071986469458493610) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p2455914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12da55cc5f905d52ade02880e2956b0c041444ab38c522076359881d103e2ac641989f0955f12842ce8aad8fe61f52555c2830d5d2aa63f886e0954f06742da4aa58c3e1b8a404c80b1011260613e86ae8f9b1f344c082888e371c6c2424aa38c520e244b0c9610dc12a860448a4f06462a7e53382ae85570aac2d14a9d855e24e4156473b8e7600b254dc38909492a664e485588fd31fac3f44a9793e60ba254ac00901c2291a549c3010db52a463028a8f89f61b42546c3fb123e0b8427c4a8b85da2a2627d86d4950f0bdc36a4a8584f21aba3f2c9e10fc920be30286d0905b19bc4168803905e200a541c6670bf52a0603b80ce94ff18842c1859c9307020c4c14a7d84d60a1a53dc071054529e61a0855894ef0b0403b82c28beb17d41754a75899627ba38eca710e3a1aca392c7250fc929ce1d085c5098e0fa2538c4550aad29be19189e3055a29b64198789903e1e223f8c8330e43207c3f846b98e421ae2535c58d0bf529a635b88190e4b1c9441689e28f9f0e2422a84a10f9e1c943f2855694cf1f5c3f5878c901b1c9440686aa94cb001c00485968fa31f44415880e94c7050435b85590e3b1c7440e4a618112050425187cf0e4a1f942ac4a5188ea01745288a4a94bf05042ac4a5d8576033a489c4751226128a52dc9e11031294652887c694ab29541444a5984aa19c252bc475090929564f0877c94a7188c3704a518e4a1f3c527c0890945293615c86c6949711d424348fb88ea1aac47d86b894930ff42784a4787fa13e2522c0070012165c35747a590720d24391c7230f49290e1fe84f6948318c42ce4a3f8a421b8236cc4ff0db128f60c9859e947711543374a3988aa19d251bc6310b3d28d627d849a946711ec3844a31811228be18c82ae8daf0bb436b4a2d89fe1b42515c1930b41246648c82ae8f0b1e14417875294530bb4369497192e21d524afc2ad12be1e221dcc4a50772029a386c8290e19289e0a0834c9247248c0164a25840607f60fe834694470224252490f871211543378803105e243a510c321011a17a613582ae880717ac2f4840307dd287e31889f0943b04ec190834a922324443f64a1b85de0d22395c48d05451c2e395801e8e131c2c3844a1987121282390c8230e42121a50bc3010da9285602e82889427181c368431186b2104c1bd430f862200841874a11809e0262507c64b034216d24fdc3a913f50dd620f8374941b002c1d38a0b8b6616e432581a29413107c1bd4a078c961a82502c00f0155280e46284bd116d280626d857c93ff0e7c2d949fd8e3612223ddc80b0f7527ee32485b293f30dfc2de49f783160ab24fac329139d27ce17686d493e30c8c37149ef85761b224f6c2bb0d8d27ae320894693d30c041a349e78a42278a4f2c30109fe1b524f1c3230dc925864b084a08fa7207c3e949e1905e1f3a4efc583137f0e242ce47df80e2038402947dd885626fa3a0c8270fb91c6601687190e811c5639e87150fbe14b24eec2f70591276e35685fc93b3038427c49d786ae0eb24eac0e105d5274e31d86e093a3181436949cf8a421b924e6c65b0ddd272e1d085b2939325dc3f249c7848200d238ec71d0fcd27162df86c493871dfc3ce49c18a4a156c4dfc42d0dc11dfe415877e937b25a437049bb8a6612ca4dcc8230eaf1fac3ab495f92be1b8a29dc53b0de526de2e586c4936b0dcc24949b38f0a20bc3cd49b18e3a20723adc8270eb526be1768348935b1e7c4d5c71d103a1ad24d4c5d112f9269e099833c934b1b9421986e2934709e417249798d6e25e437249a1894210c4370499f8c5a1b824cec7f30b3d1dbe17886d48e3f1c7c3b7499b8a7e26661fc84f8932f0dc424949958c8e1bc24c9c4bd0d95264625e86c8931f245c3be498d8a3a12ca4c5c543096d26261fd84f8930f143427947c98986256a38dc7c90e36261640d86b68e431c843e6498386fe12d24c0c7eb0f0525fe41587c892fb0ae4365497b8c521aec3718979903225de417882c92eb1aec2ce897392ae20624b8c81f100d25be2a084b692db0e1c2ce496b8f76202c4104969922220b24b3c2c70f231c943c84965874225724b1c38f094210cc2ce49618fa6257e40f88328f67205c3d9495d897612d249dc6b912761dfa4adc6ff0d891dde3af88010eed256613682f7050d255e41787ec92ab1bec26e86c892a712f425940a384d620b441987250e3a1df43cd878905120d2405182ae92a311144a4494f8cba111401a494d83da180a4a5c63f0c0525261228034928f1be43774945882e083c0134943882e13da4a0c2d709e524fe0ee82e6927b1644357493b9056206a49cc08d011624da3c5c78b0fe7202c3f94937832a065c47fc8ff000924d602a848692670cd42a586f692630384279492f81120aba496c4230bf524ae38d877f051124a62c686ae924f17f4301821b082e009a492c24102e1248e39c870f803e1c3c39649218c42167a384c7090009247e2c983fb0c012476002801f0e12209c395491b8d720ab448cc819122f20bc3c249158942244e3e789118e4a2064359490f8fda1672486c3f912171514278490986521b8a483c3010da524161d084ae92070e5c480c3f706c523fe016870d10521ce247ec739005923ee406882f103123e61ad83590bf523de0ce85b891eb05ec15048f380ee1262478c0f7004d) (ReplayFast.packedGroup 6 0x259c3be4bdb84da017c144805b01a52f663f98734934314a44d04431886212825ebc4ff150d2efe2928bbe979b1cdc5e688fc97ab21f4314887897a717044e54bd188ee1c6a5e7c039055d2f3638583690e192f2e31888ca88ef11dc23c870c97931cdc47e873b0e221c2c27e8368978f059c0f7498d8f0e20c415786e5010626324e1c2ef13852f1623a88c4978713241d084b4845708ac491436988ee0da42424bc193621e525c9c2af04622e4c0474bbf8fba155a5dec0d109e52eee2c685fc9773131c1db477781a61ddc0ed4bb789be0eda5dac4770b121cf24e1c05d15be270c1444bb38b2a078c2fe4bb188ea128a5d7c2ef02760d225d6c0891075017e13682f500be0a225d5c00f03652ea600783c081cb20e439188310f2620cc39c826d063a0bbc0724ba7887e2b925d2c50105911d6631f85b28a031d6441c44fd8a0213f438742f384da0bca5d1c47708f21c225d0c51d0106254a1cac35107292e7e25e86c4973b0bbc144444f889e155a179c2f3173705d41434b9991ca1154450435588ea20cc41b87cb0fa60d5439e4b978e4620e23aec255068d039614482c915be0d24072803b021a034c03187490eb92e5619482ae8fd711141d5432d865a0cac49147138e261d2a3dac5bf0d8d1ec613887b48f531d2439743b78b8a1b121aac7e909420d542ab439384aa1faa1aac3550852121c242805b076e10141b687a90f621c242c3839297271d4439d47b58f2e20c2002c0050f692e464188b6a933b20840c9899c971f09c41564b8d83be17fa5c5c49906ae12d22a5c5490a9600d25c4c43908860fa25c3c1ed0c312e1618c82c887a70f4c1ec869c9707022425341b5801e06d25c0c23f048605c25bfc1a10b792df60f68b310bf92dee59885fa96f300cc21f8b778c061fec0f74b75888610fc1b14b73826202725b8c443076528de2c18a3696df18842f34b6d825a038a5a9cb5311ad2dae19486e496d3111c3338b67805e15325b2c59516c709ec3574b618cfe1a2c2fd4b5f8b261aba5aec36f07c52d6e098809e96b3163c2d94b5784f61abc0b2829c96ab0a7c152827b03052d4e30388d496a3038c27b4b4f8b262d362ca800c969712640828492904f144c4134b49841217f25a3c35906e220a240fc00704fa207a5a2ca8710ed2d062da85bd079a176a506c02301c520ae0c987970b42127e24f82b0905317ec3fd861c830305840c0482789d214543fd8026903f01c440bc2a1053e085c0c1481587f60fd427483770925204e26988118b8a1b2a407c319068d20061fd83628ff717ec10786028303082c0c047eb84e20c640c982ad0fc326cc1a347d78b1e28323ccc2331681007e3cc801e800b1e64002402d8fc200b2398c8010e611c5e40087168e2720043894711902e1c423a8c8170ea11d2640b87488e53205c39447bd90521fea3d3c8290f791dce41487728e8f20a43a34771904e1dc23b3c8270ecd1d36413874c8e7b207c39e4045903e01123cbc82b101d1e4e41587928eb31e9c3cb47438f4e1d6239fc7eb0fad1aae40a86aa8e7b2044355473590261aaa022c743008900b639f802c8e631cf4016401f8e6a007a397c72f003d1c5e398801e800b1c5c00247138e260012388c711000925362ca894c948b01445224b438c42277a58bc2bd162d283e2c88a0e929716344a54b1b84162c6a572c41315c92d061048262967f041c28d8b3d804a0c5259dc3f909e12ce634d843b0d452cde1fc858d0ca617ea4e4c3f90891202e4e4855a8ff3202c3fc4b35865e1b8a3fbc013019d1e062f884f68e73207c3c0472d90561fda183cb2d0c6e00b439c88290e5a0c1c3058609003d2cce09682e49663184c30a80268e6f1cdc0164b2f841e07c2582c38916092cb628283090da90c1e36986d106120c1c281801e846308c411782ac96570cc429386e4965303c414447158e2a00b2399c01f0fc21cca4d5c9ab100d2c9e30386d2883b1a6c20e86a0905b11544168a3e964b140c368470d8e1a00124edc9db05c51eb640b87ac964718a451f4b218d52293a3d5c8290f552c7e2e886c6963b012407b807e963705840c34b1982d2059c1714b178026137c0664b1589be1b2a589c20b05c52c4632886f6961f06542c3859e961b07b41714b0b873212d2584c399095d2c1e2a086f6960b2c142ce48038cde1fb640187ec960b1a94252461985d60b8c07c89268c2f185c01286188f63209c3d84b0384e20ca41644a9f953e288a19dc12f0266254a19cc33b005e0ce2580c3890d66296c2534ac38fce141456186d495ff0cc429586e4957b1a9c55e86e295fb0eac21b84450d392bee21484a095f3115431086070cdd2bde150829d020601f257ac2f1111d2bce20e846a95e309c4577c31905592bb62e68a4c901f203c3554aeb876e155a574c64f06661bc24dbc4c7136d2b9e25e8496955700240058aaa8e6f209c39b4ae586b20ff23e8c6ab0fa21282571c7070ddd2b86136828695bf05041a44add8df21b1256dc82f0d392b6612a867495af064c2d147cb903e1f2a56ac2e10d5d2b4e32886ee95a305043928558959f13ec5094755903e1d5255ecabd10692b3627d8a1695970afc3654ac98bf213e23dcc81f0f712b1e25d8904958b187c4f84ac381d61562560c5830c6228f255fc789055d1e3e3d3878e957b1fcc2ce4abb8106)) (q (ReplayFast.packedGroup 6 0x54e0ac8153050d088e1118346997f09d423c8796997b10a422d491d8072247265dc53709e532e637c89c4996f037c2794b9b8dfe271217ec2fd173532d619982e283fb0bf40fe828699671bcc37b86470e0d32c63208706935f1c8c4d74caf897e1262394c729002132b6217859c9957091419e4ca983d60ccc1754beb89f615e20d6c301064609ac41988390e721e243918287055a06b44f443858a520e142504a1b8632286a091c123013d1e0e2e386ca8913147c5f543b980ba11d424482890efa1e0c4f087570771329e191898c994b068c2de46378c6e1cda651c43d0b790cc619882af023a1b9252dc6b714b612921f7c5070da108a6114873686a70d4c1f74ca18f1e0ac264fc08d094532762a384f0993727cc1514c99897e02625d7c31b175d03a664b834901da03a45254c9781e603bc52541198a52046264ac5370de5324e17886d2865f0bdc369405b80b60a22118c32f04621b8a648c1eb0bf9323e19182ac991b04cc09682e6935b26b41a44c8b819e032c04a814a97bf09540c98bdf0b3d322615e86c8990f15ec35e857694ab11d402e8a55149d321606780cb0246052a3e7c4750f9d30761f38c1d07d5320e2e283aa9903191c63fcb530da131f60a5812118ee13ca63dc43f09ed31e6095833698ef049c0a54c7581161c423eac077053d1d0e01180210c350d0e0c980890712003c51187d50fb21c7c3a1878f036602a41a182b298e7172c1f548ff871a0e3c47f47cd81b213da244c47500ba1f342444c7186ae0eca637c51f170531b60448852925724ac3c34c6b86322252634c2eb041a0c52633c26b15693196172820d05d5318e4358c6185e20e4a4d5c9ab0cdd317e090857683b308a40ab81d898bb0c1409e834c98b70abc5bb83210e6d316636986d1060a0c0c2038456988b31542868c0b09e6205427b457f8aea15fc09381488eb316343ac4be3897a12ba5efc7ed0ce12f6e094809897af163c5dac59100192e96217811f11f92dde157822d05610e0623d83810949015e02b826f051124862c18920957f1ab45bb4967896a110c4eb496180aa24ea195c03b10c107de0aa81f703b50466316838512c100ee072803b06560ca408c432b86520cac17b8a870da6141c28489670e661ff4308826d0f221ce45da82890fb7016c5f147918f2a20cc62c432b8a9e1f6a01dcc4505ee09b42a783290dca20cc4188793150e1b4c60082c901ce103c39987fd0e5e1ce417b826d12b20a24308817300761c445da850a82330bdc136854f150e1b4c3ed860d0a121e443be832b023204741648abf0f290cae17b826d17b62f7c5d2832a8f230bdc136879112ee0b2419589a517ad316616385e10dc5315e1e2835706ed3156286849698a70d7421e83aa98a31c843e98c42989f11d45274c4d8dc2294c31488dc98972024337432b8656312631786e2988f160c3cb445788ae007c3e24c45863a1d745cb86e4920b130448240e581ca21da621c3891883167435284a0987f16fc3654c3d85f20bec38585030c1a1b4217dc50505f61b5217cc2f91877183c3694c3982820d2a61bc193171d30d62c3818f0b3d30ce1ac8c3188260dda617c4f3185b302c24d4c2b863a2b7a072c0e511b530a61c483ba984f095440747298e521cba229c453081a19ba611c38118452fc625d849297cf00e40474bdd897e125a072c0e5118d2f5e08c8bdc82bb05745f3422b8e720a22072cbf101ca2f5c42d40e597e20bdc115826d0652039437289cf0a3a21744a98083055e285c48b85530f360d22612c45510b12fc61948bf0984711ec25040e588fe0392610c4750941204626f8810983f131c482475d85de1d7260ec43708dd306e5b684f6981f302c5734bef981e13c2115c22b119e2fbc5eb88b497df233c5f788688457231c4b483290dca269429386b5165a0bdc54386d30a0608aa5f7cb2d08fe0ca45f74c198ee2076a60bc2ef15bd30562ca86ae93f3062c4fc4c13825a014a608cc0b09ed303e09684f6981b156c2038558981703dc024807a98131e4c3ce4b29801e0e561df839507810bd613682f51651301e207870e980b0ca44e1c26d1385300e0eb85fc98030be436981fb058d2e561388b9497ff0c745fc4bfd80de042248dc19312352fee208846a97f30bc456f4bf78202033a5fac7170ebe0abc08ac1150082034a5f9c11b022202a2570c44d07751f6e13682f7150e1b4c20789670a16039c07882c905121ce43ca450b8a161c5c3ed493b92760a22115c26d103620643bf879312ee2b8416386e3040a08aa5f7c26d05ee2a1c369850312ce2fbc3728833106220dc3aa87390f261fa4570828905920b1c387870b0e2e05cc01d8bdf0f861dc43a5802900560454086806303b6181c2ad80a9001e11625f8cb2d04da0bdc5f786e5106620c439c87890f260abc54382c9022a140c5ef4bef8a4a149c13682f7150e1b4c28189670e1e1ccc47e87fd17de1b8c41988310e721e4c5ef82c897df18e4317861092cf09b44b3444f8a06113a5f6c03908fa128a5f5c44d0ab52fa625e84d710892f9e2f181da97cb125c45a4be395c20bcc0b9891c97c311f402084a297bf09b417982890e2e00ec3af80d297b709b417b8bdd134a20cc41887390f26017c1798a870592141c5ed875b0e152f7613682f70e6e2a1c36985070a121c2c4b3c2f303f6) (ReplayFast.packedGroup 6 0x103c48e4aa98c622aa451b4e5b84aa30e272cc17b05391fae2da87eb0b7107a60f480349caf19743784e558d2615e2729c29d1ca329dc1514d47840e351a727c1e105c5393637886f3047e392e22380349c930b7c7004e478c86191401a4b4f969e17ec300823f0c8600d2722c06b1b11390e1cf85ba9c83145428980269c7f01dc71ec101092d38ee10b81869c73163c0064e3784320a8a71ac5451c67151c01a4e318842108c24d4e2f895a2dca716c79f1b4138ae19182ae9c5315e42be841b08d926de37f89b69c4f085c08383129c4b086c10c82a49c471adc710c3191831387e25784b70992026233dc6790cf538762208e1b89f225bc2788e1981f6370a70bc4b31c2b011c04c4e1386660b8c11f86f6966704cc5994e118d5a16e45ac8e0f8486068a706c497093613341bb45178a2e14640134e0b99f61cba704c51309ed381e30085fb047e07ba701c5fb1c0617fa3a7c7470e9d38163208b7b0bfe1bc4701c5951c0308f40f74dff820a0a7a591c7f3106a2c8a556c38916862ab42534c138d5a04c46094dfd87ea009c2888dfb81aa13ca6fcc5c70b6937de1408df584fe00326f9c65d0ded370e0948dc29be303f40a44def8c0e21ea6f6c1331bc537ae077870e9bd303641744de7873a12ba6f2c63110f5378e09584f28e271c4c0304de1811a296a129c30304a60d1a60cc8250e46206448b881b0f260bc4138876f19260be45c782c9058e103c07386070e1605640ab8c189bbf19343774ddd812e00326edc12f00a535ee6bd81c9839200526ecc43517f5375e194827105693756048800c9ba71a6c6e8c20904c1373e0ce81d083b7130c257415b82b6076a6e6c27110d9372e20a83fc99e721b41788cf29b9304bc19b4dc789f213c407d80e29b8b008428d4dc3809a038a68fc6f31a3e1bba6e0c83d1b0e21b26dfc435082211ba6dec31109f213c407d841f0a352f665ec8a7e9b77040c18a4db98a9236de32b86ee9b6b0914331492b925624ba6d9c3e707d210641bd4db19a6623526d7c6050bf62d4a68fc12f12a129561218034807706ac01d432b8dba0caa330c26b14a9197e32f80330cc133ee3538cfa80771b7401d432b850a0caa5a3c35b168d2de62238b789483160c5204d038c96340a5bfc59116fd33762ca8d1e83f7194466e415d83f605725e3c23b178d0eb621e83ac99c705846714bdb809a2f6a6d6c3e7086e0faa4ffc9ff006936ae03580529b5309fc357426f84de018a6d3c1af0565369657284f090071154310880316850a5614a849a9b471b0c0634295852a1aba6d0c2f1184d367e1ae84f09b3b14944e94d9b80ee366615b82a091ef0eac47b4d9789ae365615e86ca9b270a0435741ff864633e20d8c20303fe06c26c8c169034532866c281a28feb32843fa4d8f82d206a26c6c1610305362e03b82a29b13135424b4d8786322fe2637c737071e31ba6c2c1690d5d0ac613582b09b0709e44944d8184d624ba6bfc00900f535f626b8c3e9af731cc63883e89af30804103834c9aef103c204855c9aeb057c0c143ad86ba0eb26b9c70513dd35c602586ae9adf03b41a44d6d81e2142a6b5c50b01e235a60768cd682371b9408d84a29acf0c146b2c5090da9358e0a183030d6e1b4c41282010e460d326b0c50706d612126afc1ad13c533be0a1834a849b09346774d5d88ea1c6a6adc9370b41356602e830104d624ac6a74b358c5e2cd261dc3031875021e043852b0945355e30786d303fe19c2218c433086126864f0897713413556192863d0dc5354e18183469aa309e4151442b885610cc3374d4f864624ba6a6c3fb09e1352e1af83ac9a930d7c1d94d4784020d1a6a2c0e105d1350e2498d41893601ac2734d3f80e2126a69ec7f3106a28fa54cc141153134ee1ad837a9a7318145164d3781c213da69ac1a9039d34ce27f8a129a631fa45384d2f86b60dda696c35b19d534ae139818d191d34a647e83030e1d349e06680cf008e027a692c077092d348e1f48c7107d5127e354849e986323e46184d21912a2b04447480f863209c44078c09058d347e0f686009a330a8414e81031a31347613c829d1a370c2c18680269a33086c01349258b2a17b410c89250c31345e19986590ded34560f582e3048a17f2112c2251891344e2e3897c9883255c4f08c409a230ae415d80149a1f150c06e84f29a1b12f42494d0b8846041c0134d09874225945e98b591a0f024c5da4d0588d213342ba4d038b8634060cf85b499ff09ec13e800c99fb1b8c4d28111044e23f267dccbf04e61c423ffc01f0ffe184263dcc7b09e533e613582ac99ef040c03d4cf5986e0ab415781930112212a679c85510f221f41c9886c986f22f461b888686eb0f641ba4cf18d860732677c253124533b608380fb05cd24464888b4299d710841bb4ce989aa01ea673c4d5018d339607c80e299c7082c0f74ce192d2287a66fc29f05460ae40c14cdd8b1a16f266dc62313e116de2c6863f0b6d3366252842f0945335e04480a499a7172c6694cd58b1a19546484cbd8ca21bc21dec00f175232f41de467b8cf615ea669c4d90d89334629489d2999f18c43714ccd8896332e124869c8fbb1f7422d4cc9899e1bec3644cc7864e248a662c4ff14ad330e2788cc1888e17ea089c6570a8a1bda088c11102261b92111c6f70cfe1bca0acc22d0445))) (q (q (ReplayFast.packedGroup 6 0x181c4484f159db2221c527883e867f0cfc1438f151d353d16381869f0ba53d0e1ac800c9e733ce427a4de59bca21e27a0cc3309e10cfe19f83389e7f01c40064f3d878a3bea79dc891065e21f279ccf1b092d3cd679a84969e6f157c2b0869e9e6b3c6c74d4f279116236c46388491e0b3c145b54efb86ae0eaa748cf270d3e1af4381433f867e0a1c74d812b1df614742a286ed0dd614dc2a089c71e4e00d40958f1b046e1a7c748835706de0d6c2de85d3092e135c798cf311e67227446a88d311762ab44244f3196a63cbe64988909d2300340288e91092e291436185c7102e3caa748c0511e56260424b8a450b520f642738e911e5b0ddc77e8f289e5721dc4458b53065d3ca615b829e9e4f0f5420c846a9df70cfc74d812b1e3613c420983591df53c9634a85cf030a0c3c10e4f238b8e3292790c2dd0d5d3c7e130869e9e3b064c490433f867e3c66188828709ee3c5607082dd001a0d6c357433f9e2a0c44775833f0622242c01a4f15862213c478a8f189e3701247734f19862213c419c8f178a6e3c3a78ac237048a3bfc34f86eb06713c3e5a98ec89e172d4c3694a0d86f20df40048a0c9dff0f5420c837c9dfb008c012831296a30f141ab8378850f0a1c6f680351dfe3bf41438b511bda00d41998e9b05aa036413f8237047a091418b8f0b127a3c3c77bcef70b9a3aaa789c6d31e230c0443b4f0f927a002c7868f0f1cb2175c1b9802702fa0872787c5cb0d3e10641bb4f0d8d7e2d5a785cefd050e37b401a833315ca3b5c2784efd850e37b477e8034955b02245564f0989520eaa783c7050d913c165cb8bfe9e071b4c780c88b05ee21da77ecefd1dff16547764efd805e2d4400580071d36038c77380231df73b941bb4ef983ce05c277ac3331de30cd401a4b5196a20a1c005831706220de466e84f1026600d41998ef11dea174477bceef11b53bd6099803506663b5e18b8ed69de725e446d4ef18a3a171476a4eef90c2234c46a8ccf0fe22b0275fc6e50dc63afc3148ec09ddb091411e85fc96a3002c1bd831100462d44775c133025613d25a8c00716a13ba6072888a9dcf03dc0714ee587b2125a4eec26d13b92be63f68af89dc721e4439887b168621ba6c2cd850b790a1e1438ee1806600c419b4edf8196033407e807e9dbb160c2cf4edb916611d44604ed9910e11d44424ecb87b20f142574ec98da23ab675688ac850f0a1c0058ec90b960ddc2098eca9d9f1c84766c8d51176234c44e838914813b267668287062e3b3c7648ed78a3a3b5646d897911b13b261438ecd1d9e002c27883f107f20ddc2e0831711b63b24769c8d50c62234a767cc7b01b200c4005854512160fc421e843506ee0f641ee85cf095e3b3c768c6fd0ae93b3e013814b092e29dc6938c0b02fa347275bc8ef116e3adc4684ecd86223b2e4858eb29d931b8c41989b1180d3b1e13087030d3d396615c8e58989b235c46d8c4d10661c8446a88bb11a62d0c44e4ec585720a72761ceaf11753b06464852111793afe47688c10a422332554c8ed11be2aa44724ebd91be0e244514ebb91aa160c4694eb991d6239c45a8d33119d3ade27f871a850f0a1c7594eb5918614844674eb380663ac6018833c9d5f14844634ead89fe231a72fc29d05460adc03e42878a8a0a1c13f8c7b05be0b5406c84f10d5e0fc422081651a5e1bbc2e88e5e923709ac48d4287850e0b5463d4287850e151427884410ddd3aae43b8df196a6241a143c54509e21c1c2a2827f0062002c18b83f1086a0c441bb8c7b099a315416f86af0aee37c4478807702ca04dc10e824910ee1604143834a9d5309e46054b7b804e0fd45bd4ea784f217f43098b311bd3346c6f44ea5825e04a41754ea384820cf2026c129009a027a750c51515cd3a7e14082ea8fdf1cb43f74e9d832218d42cf4bd98b062f6274dcc7b1d332b9427b496192c2126a6e7c17b1b9d28062348a009d2f1ab41504e95897e3492394c13f02821ca2749c077195d3a462ed85ba9cdb0e847364d098b823422747c09300a53a3630389069d170bdc5934de78976379a744c499169601ea721c65b1c853a1e1fd85fa9d0b0e9c0064e8386020d22740ca550b7139fe2c88e790b7939f61d385bc9cf708dc34f4367888e04cc4a440658e120d9c0324e798c92192c01a4e778d421a6410a82609ceb0fec7034e7385e22c9a738c3a9006903fe07f81489cdf1c1c3794bbd8ede0b2427d8bbc9373074c0e8821104c5029e00786bb1372029a736c5c90b7539ae21b83aa9cd3134428b84969bfb14e46fe4e6784ba1a72732c16902c6073a731c4750fa118de31c86369cc311d452d4a798a4213fc36a86b71032208c4bb87e914f2273a72fc033004e0fe472e82650c2e087272ec6950d16087267ecae71a1a040c21080268f4713cc27880d909130fd4013428784d60c043cf87390512015414387a30fd226c43c48723120e285c10284fb081e03c4397870b0e921aac240803f00c61224603c6b711b112264568ae7092e22ec26784d30112231c44e8c5b028212220a9c3230b3616140a949e986021e7c41989e90692241c50b820119fa03b46034beb86021e7c1a48a17026e2faa4f6c7890e7a161454e491d93da27bc26f85d683fb134c2e58adc82a70c0413586e3106620e439c87890e460ab41578a17120e07f4144815301e2) (ReplayFast.packedGroup 6 0x373435a8819122e28bc4454f2589e623c40248bc197660032570cae107b20a1c2d586410de22f043568b610bfa0c440b68497009600325e0c2870b56088c2a386410de22b842e783d90d5e16547e88fd917820dcc24b80271e363c942fc84f697830c442ff84f703ae03445e04fd99faa3f5e79f84969fab0dec18880251dfa13dc0c18fd39e360a8a7e8c02306f6125c7e7c06f00192b8614385ab1f9e19041b28c3306ee0de47e085d90bf617fc27b8c9d0a3a14dc2a085810d5a075c0688f1b092e139c77e8f291b9a3f4c44988a5119e2384461838906323f443e8879508f61e243dc8ae115393f4e359881b0f2637344458fd186320b3a6e6c26b1b993f3e2e0858d197a30cc5b04f35917e232c79a89ce9f7704b478d45ab8b563eec7e5c51d11b623647e586b49f9b27f423a88ba9f9720644bb8fc30dc93f267e18ed48247033c40f812301953eee7dd8fbf09e23dcc1884fc78f260bc45814fc5897226ea7e1c31d11153f066198377083e13c279ac31d111d16ae2d583d907aa3f041e28f971e693f0629b86fd0aea3efe2868a089e6b3eec2a38fbd1ee23cd27dec36517c93eee6de8f711ee713c4618803115c9392e2cb816f006a05ac32786f10d2a091a5e0c88b11b221dc13682f10d662f041664be591b222b445d8ead1ab916ae14385ab18660ddc1bc8023083e382464e8a4501c51a0e34189d98632222a341c68313621acc5f246838f2a1e7c1ba89dd111516ae2e0864718660ddc1bc86f10dee008c0128e090d2a151c2a280e3156e001c01a81f3048e16ac35743759b8221d2168c2d10c52188c46e42d191be18c447242879ee62764725828709f631fc7b9837513b20d6c1438fbb1c82392c7b2835706b21a0c19e85cd046e1abc7d782d08d070ccc3418fab128e10ec01a4fbb9ee627647258375050e107c1be85cb1f713d7e29a844893b33eec143841f06ea3edc7b984fb18ae0dec1bb8e4107aa17140f28fbd1f261ab42ca89d909da2a5a4ecc5ff048a3d7c22389d900193ef619983351f413ec67d88be29f770a1c20f83751f6e3ee627d8c7e9f5f09e47d74fb78b960dda374cfab0dd2112276bc23d046e08721bacf7306ea3b5c725c35b06b2180477688f905be13e40998e4a9f6b3c6445d4ed79ee60dd47b2835b06b2246c76b8fab86663d327caca1710ed301e0f2860092373c8427c468386660cd401a85450c9a11221bac2871f2a246c20f86831f660dd462b83770b92143427d8c7f1f560c5c603881912ee3afc46d4fab9c823eac1228b8d09d212ba7d9c5cf06ed3ec629f80349ecb04cc7b24683850e3dcc27d86830baa31fc2c68fa99bee1aba341c287083e0ddc1ea891b1f2a3904248850d1ee61c0c73d8fa9067a04bc06f81331eca3eb435786831f5f09fc0c24fad8d5a16547ba468383ca1abc2fe868305a13eae19e812f026612c27d4ce411f4f09e468d833f041605f47cf4fa591ce284c4754fa38a823e5c4a886ee92370a1c7ca850d1ee6145419a814b066639042488375083e13ec18b8c5706ee0f741ea8f971f4a085c1058fa30b9e246c13c829f05d20b0c0268ce69f4b0cd41998317067e246c7d1cc7f1f4300d44e4c5450cae27227cfc2e91f3b03840064f9b8bfe0fe401a491b8b82173c48d8f99942e21fa48dc8d310c2246c43b4f978a8212ba19fc279067d3e5650482869f273bb40f285fd0c020fe43334f9189f63e2e50b8f8a85b73a3443f42d185b60b4410e4f4b9e9623127c7c4e90bf6111c333437589160dd251fca3f110d306600483fb18313e3628880269eff1dbc7bf4f479f1a3d1c3684f8d950e3e2e43e8a1310f53e26082810705453e1e4438089107d3e16771887c9f0709143774f81913630a44644f7f910a3b6438d4f7d82e200327bdc885116e0cac4384f7993023dde5b2800c9eeb014c0064f73850e3dc627d8f6f8ede222a73dc2451cf53db62588dc309f13dae2c085bd1d7532966c28ca49ecb00c40958ae509f13c664568d5d11b13bce35988b514ae230a60cc4f906cf03ec09580e2867f346c15142879e3237b460c8f651de63d6c19f828706ce3da61b7800c86cf30cc1b38f5c9e9b151401a4ef39eca147478c8ded18320cfc143831700660914199823d1dda3d347ae86ad01c20fd461982e907b20f141ea8e451a36125c70a806f12ba15342bf8ef30ba2236c3728877035a21827b3c867035a21f2779c7010b9e3bcc477887f1abe21a27b2cc19067e0a1c7b1cd4d1ec324c40064f199e3230627afc5cb0b8a199a7aec5ff05be13da7a6c24511f20032775cb3b006930666f68c19066d30c627884f318663c6c7724c19850e0cfc7758ded048a3d7447c8c3107ea00341ec83d5092e3c6c279833900e208dc11e8245062e1bac34f8f4d030a174446c86b31116306446b4eeb86223bac7ae803509e22de42238d3b004a380a7aec245171a380a7adc035087e34da7acc9311e8613c27abc06b092d29ee13e8a7a9eab1b5427f88b1164e22ca7a9c4b7095e132c5ed4e8b903225dc3728e8a9ea323a445b88ed1a662342690c88d1a42215a745c89511d223b47458880986f30dc42e4f4f912621fc13682c89e9b01c4037830f043a009a7a5c887065621ca557c8e9114e23b446288e3071211d42c18621155d3d2647788e7114a230c4708ccf07121fc45204f47911e)) (q (ReplayFast.packedGroup 6 0xf74504837b0622416466f8b44a0b332547564cdf9dfa008c82880250d5e3f6c151816519bd415e62f88aea0ab13fc466505385460a7415d807ca0a313dc5f78ab6992b1bec64a4af183262bc280ac27d202928c61388a30a09f1b543688af50c0e41363b78890a0972e5c48450498c3e2422823c089172941162688d24a04322fc4658cc5116125ae359896b175123be81088eea08714cc27850418c0e19c2529cb6b14a6223a81fc055054540f616889bca0772244195887ca0731b4c6f7cdef10f940de0728888a06b222427f88849d6f2f1475b5033863a223275aceb511dd40c609484b6978b2f1445b5007a00e1b82529ca53112140be06b84f2947f242451f8888a05b14e42798a6b024219fc340857aa05712fc5ed84b699870fe4661502983d23df2813c1e902e133061fc8cc0a04b22242908886a0470bd42855021912a388c4764fef80623fbc2a184f2a03f0fe429a84f09efb17f452a8f7ca03b13cc27b854515c9045e16682c7022e034a80dc31913b900e649d83bb055a00e41c38383126d080633982010cdd406606a8026993b151c0188c9d09e6104c572864114d5405e16080c4a02b0b0413d800c970b1e4c1388b84a0270e245154c37910e0c6461b501181ae0032807c89310d2238463088eaa01b388c444500b9c462212804c8b909fe22a27fccae51fbe151437a4fe584aa21827e7c2710f2d3de601a8b7f0019381e1618816993714e47e44c5f89fe23221eecc9b1f7e0f7429c8fc109e60f641ea8c5e87bb0f7464d8f792012381c46c851d1ff13a2e2fd823f0c01381e7458c9b201214d41ee8fbf1c0e3f942ed83d906e600d42c686550b5617f40ef8fcf092d402664d8fbf09e230c41884fe79212222a7bccfbf0a6e3f0427884f307b20f541888577024230c264dce8b07ba3de47f28fe70a3a326c46c8ff98d6620647fc897711b6401e803862916d62242803cb6b11193fe640c89770dc2236a7faca0906f60c44011802509ee2fbc6e18b6d000e12d45b4854d1c9b17fc01981ee99373a2c7bc8fe507ba174c1e28fe70a8e0f544e482871c9a236464d86ad1fea39047f580349feb0f747458f791fca174c1ec8fe7078a0f544e482871c9a23641b98547092e3fd47fc4fff865e21fa64dc3dd1d163de47f285d3050e0f647f383c507aa272472683730a8e326c7ff900589f62d12801c65917193ffe1ee8e8b1ef23f942e983d9078a0f544e48fe70a8e0a1c72683731936125c7fcc0551ff2009c7ff8984a003066c0b84fff850e1dfc01a865904b2077c12381b7043a37341768ffd851221da7fdc28910f93fe603780350cb23fde2d5800c99373fd427d8491193639027fac49700e201e401380350cb22f02726c547062200d432c85ff0e0e39327f3c3dd1d163de47f28fe70ba636f41b983d91e4a13ec2488e41168a33fc64d4ff382f205c27f8c14b19cd3fbe017866714d53c9627883f9092e30c4792802f0ccd326e0bf8c9a9fdb2244543887c9fd719640ef85fc9fd303740064b45968a222a7f3c3dd050e39ba7f2c5c9166e16347038c3306ee3f042fd8e090caa04b401a4f799d160f7414385db0baa0f147bc8fe39fc62c427bcc5d51dd216347bc4fe38b1a2cdc65e85470dce07ec2fe823b0069381e2c68b3714120dec18880250c022fbc0f48e069f9313d42bb812101c53ece32e819f0b793dce37b8fdf09e13c5e1b2831109e214dc5f24e8b87ba0a1c7d98fb91e2e3f247b98e9b1f76147409683d9091e0ddc0118ab71d16236a7e5c533095d3a2e46c8fcb0d663f0c7454fd5865e21d27e5cefd053e07141514fc99f963c5e7dc8f171ee63f1c29b83d91c6a3e6c2e94f1794120c4478b84f09f670f742ed83d9078a3ecc7ea8fbb1f7e236c7ec84af0a3a3f227eccfd911b53f8613d893c9f773dcc74d8fbb092d3f7e2208ae49fbb08341514fd99d863f227eaca091f970c447e584f09fa314e429a80349f670f742ed83d9050e3ecc7dc8fc79ee63a6c24b85471e353ece2ea8a09062213c429b8e351f371974763c7070de13a4617b82cc95c312d453bc047001916ae2ca81e90bf90f7657085ab07ba107c50484911c823efc1bb8fb307aa29dc748861f1d8e17cc7bc8ee89d8f3b1c00680dd09f214740988fe304fa014a763c59503c61802748ca770e0629ac34f82090422084c2fe86ad1f5a0a8c04180e51fb2224a53bc7031c8e1a7c104825b1f350f7657085ab07ba3ecc2e78023004a104c1bc8fc109ee3f6c5f78b6d000e391c2ff81ef092e00cc12e8f371d2129ae06a80dd1fb90f7657085ab14d60f741ec8fc71d8e187c5f783110be6125c53b8fd10a3a14e47bc8fe29fa313cc07b80491b8604840668f7900f53b1e7e385ab14d60f541ec8ae11d8e0dcc7ef84969d8f00bc1bd8311004a13c429c8ec69f8f16ac72385ab14d6170457083c507b20a1c7e38373092e3f6c1fc8fe10b2a17e47e88035034a009c12d82469f8f0dec188802309e213dc2fd851d01a22adc6e185810b2a12d47ea88db1b9a278c41988310e7a3f1c76c4fe381ca224c4de88949fbf3c9429c8fdf1dd13f862fe81e91f9e077c01a4fcf9f9e009a7efc07900e23f765e080269fb713c47dd84f694d730cc2ec863f14d52b862d58ae1083e315c1bb83d5139219045048e411fb6151c2748b8d00693f6e14382229fb3) (ReplayFast.packedGroup 6 0x425e140800c85b313dc16c8600891f09fc24750938262014a7bec547050203846548f5a969b2d440f78287126213c427987a307f207945a68df505c52d360f280df1262250410b8b4d1ef9420e46d906b91b2418e35988210fe63b325a8d06b20c6420c5a85063a0c6420c8358fc120eb173c83d5063a106174c0f79093050e418c5d384f717de036413f83651e160bb417181e103ce009c01a837320e9425616886e0a0d741ac0f7909307ba0a1c84a901d01b209fc71a864f03ce0b8c18a825b048e05ac3575095850e3dca835c1ef21260a1c13f901d01be418c2a2906b0069418e13f908d03c2418a849c1ef21233d645d39084a11f036418a508d89e213cc20980d9004d422616889f0a10707bc1439083166e3354844827f03da422e01a80df05d5422684181ef0b1a421e6c9800ca10b34dc00643078c7221dc18388c6a10707bc74d80e1210341e4006507f8886111c2de50798b2236a277cc27f1df141d629f853517c93be62c88ef9034200d27a5c8e310d6229c462834310a53b460db8246962741544594a099d1a237a2bfc1411095123e0f682ea87bb07bc143827907ba123c20f84911c82346c589833e891f0f740f78279141215fc1ec848f0d8630cc15086af1a6e0594006457f83de0f7413c849700e23b441ee849700e2003450481ef07ba15fc14384971e963f04619907519ba41e483ec5cd20f7236c777c3231ddd41e62eb82b91e0d41d65f7849700e209e42a286af001a09e466e816f1c96418a799cf3311ad3d2e03c827906e6346c01382e30d5e07840f285969da324f4006457f87ba28242678c5500e201e4143904503de41d461983771f822fbc20c8535001a09e466e803503ce0b8c176857f0dfe3c2a504c1ef07ba28241ec848f18660ddc7e08d3708323b447a582790bb241e40bd800ca0f3176428e82a11b32072c27385411e8a236c83bc61f137a2362768ca0907b23f0429b88db0a6e14747684a0987ba125c0f78a0900e23d2a76ac8db1da30c8c76a4a0987ba125c038800d03de0f741438d25092e01e40388a09082613c428e8373002e17645f7907720f23374485853f11b629a47684a0984f2282283cc27902f600d40f3819b04ba0b8c14b81cca0eb09e483a507784f2174c83ac3731413346c01382e303c200321eeca0907ba0f641bc5073854602fc14e43dd83de0a1c1888d3706f60de401183dd0b96003466e8ff504f20b8c0b09052a0e313fc458506b83ce418e1718ff585da3c2a7e6ca2d118d0f761ee81ef062234dc7a5c00d04f224f279acb37193b335401a43dd83de0c4469b800d19ba0f742788b518a3a236c5a7c8d91da626f21eec28703de0c4469b83dd001a33744858c9d1c962a121eec3dd03de0c4469b800d19ba3c3a1eec1ef1dfe0de41888d3706ca410c7a483dd0b9e3b045a78ebb11b2234c456886111b6003445d88d51e6a3b4c0a886b3104226f447d87f30a5600f474e88ff14810f760f7828706223d245a88eff1a6e09e41ee800d19ba2d4c32f8f5f006a079c51482e29e93037c29c84f49e6b23647e688ac9df33be401a4ed186463d22760c5371da139363208b7a993717ec745866687bb14dc27843c59f863bba0f7c5a707ba326c7a581ef0b8e3ba42e28c3306ee008c20f90510b8e3c9424786c3127a205a0f7cf4b07ba326c2d383c50b963edc6198023004a107c79284bd09e213dc5f78b6d0a9a001c52280330c8607ba5b3c03316cd34866908a3f1e6a278c3188ec0878b3d2c1ee8c9b0b4e0f1461983770046009420f8e4c989b236c7618c4c9c9b3c9425e84f109ee2fbc5b48b6d0a9a001c7268a4483df07bc2ff4f259fb6125a1e2c3dd0ba2169c7a58ee91ee20f6464d8497078a41b2690c8330e42337c69043c599360dcc1ec849700f2009c03883c51e96169c7928ff516ca2b827fac00d16d22eca7a5c3dd19363efc2678c551e9617147bd4f4b87ba326c2678c551f7e3d2c2e58f7a9e970f7464d84cf18aa3efc7a58f7b98663f6a7a5c3dd1936133c62a8fbf20da169c1ee85d11e96236c64d8373099e3efc792851d13c620cc3c4906311153d2e1ee8c9b099e31540388fbf1eee41b264dc5a707ba0de42e88c9b1dd2326c1ee83790b8a17442e583111412169c8358dcd11b62a0c7bd90430b023d2c27884750a3a1cf47e4c83313c5326e1ee83790b8a172c1ec837b00462d441888a090b4e326c27884f71fea29145b64cdf86523bba64dc3dd06f217142e885cb07b20dec012802306223bfc50485a7050e3bf464d8cdf02ca060a64dca0906220dec01280231dfa099c66f818302c2057c003860119363f2432f8535048e00d2557caaf116d41be0d689f0a0d7318c835832b05e221f443c839310a941b67ed8e9b15ca00c478d506b912221b4746888ea0c70cac43c8af110a92a0e7458cc31505318e44a88e318c623b266fd0511fb60a8a2d3c3dd050e337c2e28c3306ee0de4011841f20a23f6c35784970b4e41aa66fc28707ba337c8318c3306ee3f04011841f1c12151c2a28fdb16da00d424b8a450cb241ae35e86f0a0c70f741439062a0d32a4c43650638ba2418c833c88b11a6419663088d6a0c71be411190618de2151c2a2905f8c9e00d2630cc6110c1417624b905b96ca3cfa556c883111a2ab444850598cb200d2556c887107e2ab44474cdf850e)))) (q (q (q (ReplayFast.packedGroup 6 0x13a427d8e4f0b4e0024005835b06de00d435785d720060a0c15c817f1a620a92727cc650d5a301c01a81dd05ce34c61768cc396a61b6a589c127060e06dc20f8b1316ce330c69d837d0b8a3e3c7874cc396262d9c0db841f18ae049c1838e411a62002c1ad8cc31c9e3f4c7914e4f836e390469884fb123e07947b74cc3962606dc7208d3106de049c5b48cc3189934c60db84eb050e10e2661c1b709d223e42ff81e503dd2c4e09381b709d213ec7df835b1fa229767458c7e88732d340f74127860e06dc275841f09f60a1c2e585cd1f6e315c697837d00320024005848b0a2a1244720850d1626049c2a18fb117161abc21c8283013231dc52e4b138df24182093c3070b9616fc093851d0aff393c46d4127836e0c1c20f85cb06fa143472084910916173400c8d2f1f6e16fc28e84fb11f2247c660861f03ca15340988127018e236c51f8833106e1e243e987210fd230dc529857f14a1294e441885915e2227a2bfcc430afe1562528c76f111123be11f823b0b790dee2a285471cae00d2183c30711de0dec0db84eb0a3a107c27d828706ca294428d810719862c4c2a090ad06b60d5c7a88d3114a620cc4d886b51f4934c6173823b047e16f481e8eb896273ae458986b3103625fc5099020998706dc20f830711de1474661854106fa236c2e08b4e99870c1c7de8a51860e06dc27d83650a663ed2183c1b71ee206dc47784fb18fe06dc245837b06ae14741838f971da90c1e14381b709d6390427d83071c6a10e60ee89f305cd0c1e1bd836f11de0d6c1ab800b0a3a236c183802f2106170c2ec81a320ee16f2183c1b70a1a39042a6830704261c0c5284307888e10e40db828709d6390463282790a2a0dec1b788ef083e0b9c1048cc30b860c1a477c37b06b606dc274836511f23304745861f1fa242b401a88ef0a8e147427d8eb70dc220cc3e589b11de523be1bd81b709d20d6c7458cc1006a151c7e888f90c3e247c28e84fb06de39040f28fc711de278c4de8837119e229469888ea9f8f0dec0db84e906b63a2c66080350a8e247c72081e5215a0dbc47c861f0a3a13ec31f8b6d96da3cc63b7889496db278c4de8833114a238462888c286f706dc14381ef083e0dec2758e41169b0b6484b8c6485b309fc0f082ea836f0b641ac81b709e1283626785d2836f2d3416c835906b6104c0db8009050e3f245068c950a8a151c01a8b6d06de3c3a5b6d01d16da008c2a0851d06fa3f1c26b86bd1cae3cc2506cfc9169a0b641ac835b082628340db4ea180fa205a506cea121560d6450685d120e128360178a0c9d430d64004836f1d42133c7dd50ab9fa242ac78750ad8a7e150c01a50ab9fa20d64004836f1d4142a62a18fb09fa7111c3324ea189ee2fbc7ed8fbb16da339475086c300423f4c5aa8ee8a14b14e401a50718b8a41ea828d07111953f4e2e38c4c9f930b641ac835b08262d341ad8faf8d5e09e47554f1793c6236a77bc8d51d1a21da690c23921492d3616c835906b6104c77b8b4d036e172c2e6800b001234841be8023004a3bf48288b6d030640748298ee89a430a1c16c8359036e0d6c2098b4d1dee16fc2e68f17097a1af48308d2111b53c5e16c835906b6104c77b8fba9837008c60d4ef7836e0b641ac8bef1e2e0d6c20985bf11b62a141918ef69e2f151472ad09300690b5e16b8faf0439393e7678fc8941b283427b4b4d85b214e429a8035036e0d64143835b1d1632542df907c836f0b641ac81b709e11a0e6728fd28ba739542bb41bf843a397434b857a836f0b641ac828717de2d342a285410a6e00d40db87071cae174c1b78f16836f2d3429b854505b20d645f780350a82002c1ad84131c9e002427b8b6d004207cc07a802319ca3f6c1ab828706ca06dc1b78be4836f193c068837d08fe42a412e8247036e06f40df82a5009a03142738682a15317642de818b11b21acc40c89170d5e09a4853c9d90559429611a85bc9c9f0b641ac835b17de0d5c5a685450a8200d47278f1706de174c851cfb30bb5393e16c835909ee03641ad8b4d0a8214dc5f78545006a0d5c14383650c9e393c2de823b17ca170c4ca835909ee03641ad8371004e428c84fd09f1cb9393e1b28be50c9e0d6c1b783710bb2009c12c8e4f21470b5c35750a19a360b8a84fcfaf05c52c4e4598b131aba2302183c00b030a1474013821d03ba00d429f853511b62364359881912ee1b8446a88bb15fe0c1a84ec4751431393e0ee8ed10439330e29a8f44969b147476a4a518872111c34f441397de330c745803487bb21f446088b31626294442742d985b22d3472782ed07ba13c42098fb71e15426e45d88d711b63b3459188c6a13328f443050938df22ba21eece4f169a0bb47858b4d03de0f7416c8e4f174e13dc06c8b3d1f6d393e5a681ef050e424c7ac908d04fe393a849cba7210a09fc171902982de1aba5a8c63512452d360f78b4d16a224c427884f30f46250406f821707f200342ca902896a30a1c0f7909f210a0a1c0f7909f1572421a5a6c1ef050e2c347b0828703de2c3484c4ad595aa180216ccb5103de0a1c5a6909f2136427416c84132125427e66e84ef091d42768428ab98d5a13bc55c509b96a207bc143909b161b09fc586509b969a07bc1439099a10a13bc84b82e4a1270b64277848f212e0bac0f281eb004e040c00690931eb5) (ReplayFast.packedGroup 6 0x1572258c593100110ce292852711fa1c3c1c8c505060a1b5215ac1e5004d06460f28bb3023f247c00640598c260fd42878424803b209439183051ade1b52001cce10bb2234c001886080372bc444540038d6620644bb88ad1036208440c897f0fe6245c00186a51aaa006c4638ead0a4a149c51686d5090a121c47e8207081a37aa00dcd550b0e1614352801d003610cc56b401d8d4e047c08e86e30b360ad200dc54f115a0ed438a873b0e620e443d687110ec6006c00e836d13fa01646b1400390421fcc45685dd076a19ac0c888c71d5a14842928527145a1b54103899d0c7a00b439d88fd0ffa1ecc3088003081a2f420c8c3b5115a153c0c886e30c7a26944128723103612c436f83908f570fd421246df849e354a258c51d11761304258439192fe22b41c885071e3211de20686d0832320843f9881b12fe1b7c08f8c350b3e16740c8842f174a1c543d5847711fe0e343cb803d1496430c4fe43098612359256bc42f15ad3cf62668f3ca18b082c6c64cc79ace331a670cce111a912c640c891710421fcc0c985a105660dfc04184b0872314ac47e870f031f142464b86d48007000c0c783910b41338667088d2a187141c1b650c1824242fe07a81489a0b143468250a9a152206a85ec8e511962e6433750bb8a7213ca3fcc7f9106942e626a88f2a16f16142ce50b58c0a324a1e6c4b7079a12ca155c38905562c12859d0771c8230b27e4c0791f9142c617b826d058d42be2869044a1570b4437150a98e5a179a850c8330e42241c7c2508380e60b0a83aca6920e941de72084f2a0eb241c440507196022ec4457506f87fa34da830c363001940f644b84ff11353d6e7ad8930a0430a1c1754ed59daa242a80bc5451bbd3fce17284eb04453f8e13f82eb048e0f626a2c2811a893f661fd83630bf6111464d4fd399ba07b40b883f90bfa090c3334fc99c82126a56ac27901c22b544984fc787320d8a7dec4f309e203641f980269f6f13ec1f684f09f6b03844988c6505ca13e47208f7f020e105428d428781b20a1a7d2ce4119d3126c67484929207240c00643df8af60f7c2bc4a9b88ea2a6a7c6cf7f0f4532463228c909eff143c7c64f6d967e0b9a7a8c3ad096d3d2e1fc86430bf53cf628684929e63124c24d807709cd3bce6328e409dab0fdc0064eb587ee00d26e2c0251b89393e42f8ac11195386e45b88d118af27944404b4d8c6241ba56ac4f9082a346c554c9a305d208f40f84869895e131404c4287842e0c520dbc4f901c207840ee800d07460d62093c1b7024e3dc20f7c6651e45049e10681ef036e107c2e28d2f1866049c27c85bf09f62b520f7c287041a049c0f78b110dee3f7c32d85ad0de6088c6f981b709f60d6470d88690a1a1c1a434c3651c9d0f6606f803486b300d406f84f883df049c0db83d903de107c62b835909f203ec6e1800901c6262c27d8eb50a1a3f621ecc1b7024e0a1c1ec8e4110d213b4554486987b2083409381b71c8213ec27c80e110d22d341ad8bb490d30f64093820d036e107c62b848b095e14341438e4109222d3c2e188db1d6e21a446788c310fe06b44f34eb78d6620644bb8d3b9d86278a1ecc1b7083e083409384fb062234ec1be85c11d6d0f161e288da841b08347b881b6841b08340db841f07b20c1c69d8311024e13ec75bcdbd0a22009c5a6cc0718fd0f6614381b7083e08340938dbd18ae0f645a684fb1d6b0d947da4d178c9e1bd21ecc1b7083e08340938dbd0a220c441be83d918ae13ec1b28d171eda393e7bf88d89a630c0443f4d17836e107c1068d3b0622049c6de8511004e301c1be84fb20ea31fa5e2c0fb09f12db600c9016969b14ec2b48f9694bb2f147a548f99a3609e482945a78326216a106c127036e13ec14385150922390447c8a5d0de6088c37b86bf169a169c004835909f2038c018802f0cc6247c106820b054a2d125a6c127036e107c62b8a5d050e088c72084fb16da0f541b78b4d01c2345c5a98df50d5e165c0f086d705c5345e06f8d171f412db66198d2f09f22b5656a8c7e962705fc1504a5d91f2049c0db841f18ae2f8c2868b130a2a29740f7800906b20d6c1b784f901c600c464d8c4c94bb06dc58984fb050e31fc7208a5d03ca247a589c8f90b9a2c4c83d4b4f867e09e410590a0962723e42e58c33036e107c6978e4109f6301c7b748f991f206dc0938287162614347374b13850e23e40938222947f066c7f948f9836e122c093841f11f2315c25748f9836e143472084fb16260dbc841835b06b223e4603861f16da3ad435b881912ee28fc7984b13836e143414381ef14ba236c7618b4e955313e416c8c6505023d0a52ece4103ca297435685951f3a319252ece410c0213b45a644398b8a0df2183c5cb06f9049e18381b709d613a428e841f050e049c58985330a8214fc21c8d310ba2171469d8c9b1c9e29741e28aa89c9f13ec28d81071c9d34c621c81b7083e0df2554c8e310d623a444a8f1d0f162bc252ec86711be064c5544439836e13ac1438e4114ba0dbc21c4a5d836e0c1c589812709d2107c27d8c571a5e29748544b139626151c2a28287060e325409381b709d613a420f84fb1a62146c0838d3b006a3a2c8278e4f85ca09e47c54d319626151479e8287024e06dc27d8d311fc631fa698c127162606dc7208491060e151c2a2828709d6)) (q (ReplayFast.packedGroup 6 0x405c01a4313822638cc11141c39b8a0adc0e1832d062604140838101054a05ec0e380cf018a1384663c09300190c4e6e2832d1c9a0c4c356859521ae3ca20e1c279038604140838f28838709e415b8dc50c82393428d85950b260fd420d85ff0386435c6cc41c38386071c34f8e4904462c1c2a38c7709c2349a272d0d31b8a000c32085cf202a331c2728105020e3e242fe8d8d05860a92272cdc50006146c2728e0587ea3812663c5cf1b8a000c13b8f1f09ca008c1618cc689cb1a4c2e780151b8a049c00186411c9a146c2ca859307ea17fc7248223160e2dc427283e2a02b173c869800321aa3714196864121b204140838b551f1217f46c6901505453e26356859503063e2286ccdc5065a393418986ad0b2a060c15190d780d2003286ac00321a6173c6e2827721aa3c7e13c8f891b8a190428d846515d23c7a86ac5cf21a6371413b827909f6000c3208f891c9a146c2ca83f50bfe39244f98ff29c931bac72484f8a1a7000c868c6fd0c82433e29b86eea19b01d46c450cb9fb6126a54ec321153943266058e9aa18f07946a250c389aa124a243c6a9090d41261fd800c8f0303643c08a268fef136c15b8073028e1fda817c7fb0aa507e6070828103f1000e00188daa05b38947204fcd83da05c27e3c8770d6626c47dac32313d1000e00188d296132c2467f40038006236455988d697f7065438444598d3e2fec2ff442994c6050428185050ab61c3c3e18459085a10a27a2c4d51a49166e3098b8684ef060c0b2816119c1045e385870f0e6e1f0c09d859a8007000c46d4001800209dc0aa81169e6f2cc41844f1983d63512773c27f05d13b96119869e9d1f08f41724e87824e109273ac78f056537fe0ee82e29b2711a41ef85750242136c0a44ba5966219145c6440394ca364a0ecc1d9080529a6387877b11fa095c50e4a4182820182001c00311b11f36273849285fb093c17e800d0c2a2cc41fd8e410f991e9e352877392721682398c50d0926126c03c8b31004e267412f8f368007000c534461187122e0a217c4670e61000e00188d88707181419741f980d63a3a0dec6150c21000e00185cf037a3aec4698ed3113a2354359881b1042206439687f312ee28dc5208ccf045a10bc5d283830ee61e9c201832903b2182c0fc86d29bd30c2c0bf827905392a967de800c8e8f24c40108279061605fc72f41bd8a3a000c2e781bd0c0a1a2c346861516622a9445687471f992a96720907709e203dc619849a8e8f3dfc2bd80f509e506f63a3851d037a0cb45528e411bd241da552c747037a14745524de989e20fd401380d501ae376e184800c954b0cb45528ad79d5a3dba552c12700b23dfc0138aa5205e0032552cdfb061316547a58309006907160828f89038a0a7a196c00b0b2639d2184c6450b5506f609387470bba1474001866b03ea222c0de88c70a4a1acc40c897705f62b5c1848877150e0cbc28187fe8613222c01281f51ede13ec281899d065a2a920dec88b03ea17743358ddb115a1acc40c8977037a21dc543832f0612141c3ff41bd91163dc46a681bd1bd137ae4448a8710e9376e012850d130e35348168f1b1c192b5e6e28d4d0006097c01285cf1bb613cc27880dd07f2391c56b4ddb9bb640d46f4c00d20922eca6edc9f3001a35be0bc81e3043906f60bf825f09e6407c02480dd006a391c0ef85fd1d2e06f419c82469acb164c1fd87fa9ac71dbc44647bd8ede220a3a3c51d0e8e185430286d109f61e8a3a3c51d000632443a385530c2221dc50b84fb126213cc2788d6300191d1e001851d0d6620644bb874710ee1ef47568a16970f0fd466e47bd9922285c27d893109e6407c00680df0f791d1e28e8c910c221d1c7568ec30daa0bb43d18b8703da07ac00680e109f2266c6a983f5020a009a6b1c0df07f21ef26a9c2811f6a376c01a4ce1944e18061fa86009923164c1fd8f4b19220d62663c0271a3604141524bff9bfe009a5c3c279144e0b8c1fa8317154a17fa56bc46b1e89289e13c8de9004d1ef62ca8c9100691d1e093874700b3119c02c47478e8e070c0e58d1c8c230c2c12f86108e8f09e439d8d1b0c22009c7bf80d905d208f46f1833c8c2307940bf821c864b324c44940038006236217ec24f001a0b2e2c98e86851703841408fb513360bac2a1826f83d600d2127c59504fe2e1a0c8c2811f6905d61928cc682b70b2c0ad82c880071764670800302ea181430a8b3117a23c4a0bac86111a6000c23f8ce10bba19ac56b88c717fe21dc35a881b103220943bf89770e462cb40c889bd13a61b9431e832711fa241c1808a170e8e1ef4281861102ea093c17e828b144e09ba2a9ce410f4506465ff88770d6a2094391881912ee000c56b80e51116231c0c88907142e0c942a985031af210ca61ac59307f63f1a5ffcce100062b5c09385d921721acc4128723103225dc42488c713fa2ffc445873b062e06443724bd19c823f2403c8ee495af049c79e85d893fb184c1fa846506e6144c212499d89e6353469f849b14d63b9a0c8cce100061474371861f032213ec72081e50bfa1ab44f987fc832324c40c887a28ffb39040f287fd0bfd2006035800c8007000c5344429885216723fec4ed05d11eb61fa846508490cb617d832c8ec708cc2ff473b9a3609e415ac2e505c6036415a47318c26049c02c459b88b2) (ReplayFast.packedGroup 6 0x208c3ab8f9502fe37a419f82b71c2f01546c9c8c71176376c4244b858a26390427d85d9000624cc7ca8e9302fe0cfc2468e1693b7234c456909d117510a6469889d137e22ea1efc0310066193419b86f485e714dc1ef84f301ea364a0b9c00302e614dc7b784fb09e61acc40d80d111160bc45c2420d84e20b220b9cad70d6608341da89db0a3a000c2148c4301963aec335882110461fcc3f48f6f02e613ec7a282f2841b276c28e80030852310c0658f6f02e613ec798820d1c03181427049db800610a462189db0d66173c40c891711a6006e00d886093b71acc40d877f1ede13ec2788c331e62276a621c5411c06405c111864f006a30c62a0812f0256047c27c442980061bf456b80031862150428e80cb0d16049c37e8ebb0cd63dbc27d81731e620ed485c86b31042208c3f987e905e7234c44588c711aa2124649860b085105ce7b78ebb1886173c35a881b10321dfc4f088611116231c45d887705e60bbc4ac8b2d0a0609b414481730e161e5c5f68a3298873dbc35988211032209478187f313c21c8c207889d11a6222c46388bb10ee23545d78b2d1886182c38786330c6a23f2618c0030dfa2b5c7b88c3100061a2c093873109e634fc071812b0445376e0a08cd69863000c34581270dfa1acc40d877f1ee2276c56b4ac985de09b44b049db9ede126c02a8f031b9a1b3c7fe411f879a3d42065c003023e1a2c0658ae90c8238d437747ad8de20ccc01a44e58666093c00640cb823e18140658f0289c3324c44542b5986209be4ed84f2823f0ad400180cb023e139456484e10a8e14dc2a2826f0c82049c6ed85cf006a0c240c2830f062600347248e010f59392618786411dae1bc26edc5d908d61a7c12e80349593000c20984e5823e049c06580030c821a4c15a830f1bb6176427285450a8e1bac18484e106261eac01a800d1592009c6f1c06f09352b2634a8de303be3b42272c2b50d26047c09380030c8213946a684f30f562b226edc00301960ad418786fd023e049c2e78ddb0a8a151c184818509c20c4c01a89fd001a378c0138e0181ae01bc24a810909aa05326f1c1df1cb913862a3854509c239026edc11f13fa0ad409380030c8213946a684f3159329ac4edcf1b0935139606582b520090cb6189800c856b047c00184e51c821e8c7be83130a8e376a137c023004a1eb208fc0030c820ad408f826f0b9e0cb420985450a8e00d412e869f08b211ac0ef80230f59104e32086ee865b000c32090cf056b047c06582b500050c4e2c983fb0825047e06580030c820c4c32086fd023e2b244ed832d01b22f440f58e350f45276e3208b3f13b607ac71a8641049e32446c6c19100192b2637e8333066a1bac1848c9115923d6c0064ac9967e267600682810d5e1ff60708ac91a8909be13780030c821ff4377853715ad1ff600180cb04de0ad637e8ead168909be06587fd0006190415a832d01b226742a289c9000626742a385450c821bac1378bd18bfa1ab417542b5800619047bf8b3f056a0c4a4e4cef50de10ad60018641056a008c1fa8b871c9a17fc3568e491fe50ad6001802701b2267437584e9056a1ab45b0499d8006088c4cc8ef48ffb000c27286411766061418787fd202e1bbc37885471dae00d23fec00321a23714272830f0c822ecc0c28e5d03be38d41118de31dd51e0637e86ee89cb000c08fc64103ca17f42ff83f91dea2ae411140cb80061904065811f0d162cc430a86130a2a1cc45e887811a5a30cc1bb860300163804378411f8196049c08f84e50e6300847e444e58b9e049c00184e5004a0fd4289832d219513963208027037a1cc42728f310a822672272c25f037a190427d89f302fe2ecc10e81df03521394151827d20922afa272c07700e2005c00681cd051e2d7a08fc0cb0bb227f408f81c597a2009a08fc0030196176409389fd0c822ecc08f87fd038a1bbc80b84e48ffb126c69f8f88838b000c3208bb3024e0714089822309cb151c270c4e9200600d20e2c5d92172000c3758c19001a0b0c40f411f976609e439d8d1b218e1ff419983351daa00d2065c00321a6190408f868b1c061acc40c89e10c261854598868d0c0a36342e784e1038a3c7c7ae86d305da032c005827b02f616541d789c90de21bbc2a389c7204d032e80a8e0309ca1bc43778e010a3a151c83880830196053408484ef01ae0a9630185930019032e15b82a5019540560368f89a0923f6a7aed03d0f793c7e30a8b310d16190478f86f10dde405c2a384e90c0607a470042a5838e0a920e2c27901b21cec65481c49b1b434c08f86051b1a38163688c932069380e2a086ee9b1b184c30a8b3104f20c345138d8d1a32420c15147ad9c0a009a272d0090ede221a0e1c2ed1d5a1b5208fc11f21a62b5a08fc1c30006190413c811f0046008406c873b144e32a419a8f5d03da3d6c824411f8386000c19681bd023d0cb60938641004e0fd43d58f5d0d261bc208fc1c3024e000c32085d90f5a009c68d8bb303ca431c08f431395d21bc40e2d0171de1070e8698dc5000613942ec81c306260cb470181071f1209ec0e24bf991722fe44434f89820e003413e81c49e3f041c35681c49c073714359881913c213ec320851b07ea380c1118b070a3a1dbc78a431384f20c4c08381c4862737143208e4d0a3616541fa85ff03d60c4c19a8e491b33))) (q (q (ReplayFast.packedGroup 6 0x22b44458861117611d473a887704da0bdc7e189e90f961ce439e8d610512017c2c287da9ceb22b445d84750b9622741c485cd10c21bfc19481930fb2436442447d99446022473a87d8a1b313744f750d582be003284fd09f09651cd639a8bc50b9a0f1284ec953213a2f8a506ca8f1a1918ce2868987099e28343198496a1a70ca444250d1898626ec84fc4af213b0eb470c4de59bca220244bced311b51cd65e286f90de61bbc33b81270e6a20ae7b882f28e6b2f1437c86ef188617342e5861f1176234c75d873504e2222a39ac73508ea20ac76c47358e6a1aac3f9878f137e294a415c8971056216a84cc6ef21321bca725ce4b0de9426670e8db49c3313c470c84f88ebb09b43ae87230d55420e7708b06978b2f1446c507188820ff2817c8df204f2bc4433501580460ff27f9c8bf125e21327e7c8cb028221327e4cdb50de53e5e44488871bb620fa7c4c38f14fd3df6018800907ee038c27c40f9842e03e40134f5d87ea13c23bbc3cd1eba025c01a410d868e0d24110810d0eed3d7661a800c9e5f3bf41fe4f1f888a11048304ef3806200bc3314ed184360a8a726c88d1122220c4438911111d392e28682f299333264724cf7f09e137f67bf8dfd09e138762228e1c969730d425d83cd0d5e12645a58cff006a0254027807a9c1740142794b6f8b062dba64cc3f90ff52f965f286f298bf237c711888c98070fe44144bfb9ee213ca5f2c2451862254470e8034978b01945c24ba3824a04bc0664b8591ae388c4454b2d9db63f3a496c3f51259291e289851509760f347cb8dc30732291a534c72d0da62bd42f386211e5d28f678d849493b7160c3c548ff8b0620ae1c4878b95e21e2c5154773866a36323a3c8af18be358a33fc121006918ce0908f1a8bb32234178820c89470fc4013449f882a13e217ec8850b4e2e3a179c4f3093604ac78d41c59c6a193c19982fd1efa06fe140836a82e70fe40b98bc5121906561fc902e82e72cc47a5406580ca236208bc4fb09e5032e178879319260b1c3028c02816711ec23e8bfa80cb032c75d800300ca310c0598117032a234c45688bb0d6623ec40d882110321fcc6b38b2d0b9e0bcc43084fb1efe064c36881f50b4218241c68e0a822f065408b85cf076a02cc35988230fd220843f980cb1d7619ac4698861115a231c84c8e9d09fe18cc36a86d11ace081c4154117838a02ce08b806502e6000c05985370a1a261c682904509e2037c06c85d9029215ec346868108221bd468d802705be05fc0df40b38006019462180cb1d76065433f851d0166173c359881b104220643f9891713c2234c43088bb03263a742d0849f188e128c13982750e8d02ce359882110321fcc4f080b28cff06540018065022e310c0658ebb0cd619fc2e786b31036208440c88d310c222ec3f989171d3a064c51e85a10c3e127c37a8c47062e09cc13a82b30e8f023447f467f800617640d586b3104220943f9872311a6227446388bb13be187c31a86330dea0c5c00e867f09f63d04798467f8daa1b44103860914d1065606588d4822f000c0328117032a0bcc218c4fb1f29045e08b81c58006019462180cb1d761acc41088190fe62cb20cac11f022f21dc50b8301120e13ec302812704d62582032c17301963aec33580030dfa019428e8541032a071435988211032208c3f989e10fd210c41da85cf11aa234c43088ad118e2f9445d8ead1d3a11d46b385570daa1b444b18405040e045a218c6b3103227844ed889c838b09e400186eb0a82151c2a2868b024e1a4c37e86af1c960d8401a836b1e6210942e781c51a36077484f436b89d63bca0d8c90710e1065600180650a8214740658ebb0d66206c41088190fe6245c0d885cf032906c640c89e110421fcc75d88d50167234c44e88bb137e0e246118b010c661dca032c0030cfe1bf40b980cb1d7619ac03283b50b9e02cc1b586b310422064411871f0fe627843f4874711aa234c43088ad118e22ec75690991d3a064c23a86d50da210c40d88d671057182408b474792662c1c1998035073a387c00389311b8a2b521b5c2790b9e19fc34581270dfa1acc85c882305861d5c40f836b1c2e126c40b82a102fa39021b5c93301320f32059c0650b9e000c0b9867f0dfa032c08f86b51032245c41087f310363aec059819591a6218445d887704d620aa059cb071bce3bd2032c00302e619fc34581270d2a1bf40658ebb0bb201940ca80b30d661d1c41088190fe60dac596c9e111a6227445688bb071211d454d85a1055220321b5c933160e13cc278833305be00d41f88a268167000c0598f30832b000c37e8195023f3ab47ca40b3926224cc58384f309e20ccc16e83ad023e00d435784af01323b5405a80b302ca05ac0e64195800605cc35a8819122e20843f9806512621bf40658ebb09e613c406f83ad032a2354469889d118e22ec43b89bf1442285c4838b2d0c6a18cc39b85030c161c2a0cac11f193212ba032c0030cfe1bf40658ebb09f62e14359881b104220643f989e11f2a0a1446a806511a6227445688c717ca22ec4ed86d51ace0dac4df85230a3e1b441038b5080cb245c4bf8b07062e234c44e88ad0daa359c65f86d1040e1824385872f0e9201943548ba3032a0ab2032c80d0d7212141398064970b13ec2ec868b024e19fc00186fd02e639042898b850d66) (ReplayFast.packedGroup 6 0x5ca5a7c025169d39d6248906c9cb3160c74e4e1180163842714c26b145d389628a90cc974b00845d244e58cb213926ebc26d1d2136d625c8fca983330646a64d0b82663eaa67ec27b1cb12df610d8cfc935b16545be478d8a661e32200c4431e110d4e200835288a7086c685436d88a60db218dc31b027626b26bdc523027615626b0c635032e3b72280c31d121214044ee4cc386c2165a5a5c6a3167211aa4e1c9c310e528ce37786f3202e193c5a5492b88fa28ca02ec05d1255280626e8a0098e713644d448ff909a210447f883a98c3137415d86cc97d739cc46f4b178af642fc27a4af189ba1b12500c2bd0d991e2e18e878a8f9f3b8437b473f821204940a6415d936628c20adcad702ba1e3439f888b11a6235c45682f111b6276c7e1876f1926242427d85090a0e18145a986070c1e20c46a6901f0f9e1ccc3c98fef006a13cc3bc821f01a2056a3c6c4c30966076c37d8d1e82bb2b5c45688d3117611d40ae888b04e2276439a415d88ea234c44582f10e7e235c56b878d0df6236c4ed8fc30dc6324c3b788331062183430785090f261c5c399875f0ef204563c4827116061cf4163811502ba065c6eb478d8e7e235c4698ad700be1b344458c6104e2276415e82b9109221dc497878917d515b62b68d7b07d50c4627884f30622013426c8013162e15cc1f5478b85e209b457c473f95ae1bfc02f873f09861b1239fc88b11a62b5c66188ad00be22ec18c827108ea1cd439f82bb057a280443b8861113a2bc41c487890f1627a475d89eb11b51cfe45d84750e6a2124044892f0f0e1e343cb873f1d7612944f583891ac2227239ac4d909ba1cd444e4a018dfe11a45008575018231cc6bdc3e906ae3efa6b0c6ff08d215f42ba81011efe0524018802f1af6337e35186a10c2a19a2661cad700be1bfc3634c059ac2396a5ecc9e510f12f164f288769697131c01a812b025e3d4427c4b238e7a27a257cc05d045708ac4f440f9948e0a7c1508efd01f11ec63d88b6a948f012407b807c93db132c6ca493584d21aa449a829e9387221c45488b9138621124a4ca4507a91f8652c88548be71b2406284e287ab002483884f8878b222c43b88db115a231c6028848877321dc1c1c32b11b5017e02f88d284cf21f443a886f1f0a2be443d4229a00a124a08cc7e119f1017e133805f178a08a408c84bd12a62f8c1dc85f30ba23b2c6f38399092612645238a7719e639042ca8b4b11160e0c7f543b9978a08a413383c50ba20ee477443c5978a08a484e811980be2f141e281188773143479e83d5190e261c09082b482332f14114811904ce21dc7b783b909f61af427982b502561bca1dcc88b1ede0cbc27d8605024e124a08cc2671b9a017c4458229178a0ee446b889d11b622ec4ed88c706522c8c08c86a5137d0ee62868777056a30cc5f7422980be2f1411483b9078a17ce2f98bc48773017c1dc8bc5078b174473a43b980be099c6e68229178a235c456888b113a21dc45d838905ee11d45ec88d515ae325437d8ee10dde196419b81251c5213744248089077108a65e283c50ba2252402f8bc5186208a208ccfe7106604644f64c3189e613c41d68f528453235c456889d11b622ec23a8389154604642958228962740ec4764abd848206a24edc8d70c52236a4a4c4fb04ce2d121e6c4230c390f1602f826718c6318481d43679122230447288671d7a276a133c267178a017c1b385d105722af458983c509260bcc35e86f2878b017c1338367157a2f142e882b916263ee45e28b6505720f342e8873112920f140064abd978a0d9c2e8826700be2af430b81270eee427484d4abd978a0ae42e8805f157a2c4e6198fc1024e13c41b8861d0922389255ecbc50ba2427415c8731078a3ddc4a4cd3f04fa01c45898e40878b12c47be83b086cf099c5e2805f0bae134c1e283cd1292185c09387310eee42e42498499002a13ec289807119860bb41b3800d1e1a168e2d186f286cf3df423783e31a920d7435784f906ce2adc77986f692932d944a4812706e60dbc30e821b04322a7e53d800c9293134c7b88492878b099c1e2805f0bae2524093837306de187410d821914f63dda4a4c05f178a175c269849900e21ddc5b2800d16be0a3c78347778a1a133c249439395ea3d5446542678726222c5e282670ba24344756876e84cf017c1e688db04ce337a1e6cbc500be0f342e885f3a13e1af437990990dde30c46dc8948879b2f1402f85d7098e0f342578b091c320e741cc8d1f0d5e1afc2f985951e5e3c322f9ca77102d099e2eb8bc5098e12bc1cc839d16120f347658b650d5e38643bb81a514ee17cc2fc8339048e099c4aac21104260a8a2d1c6ef1dc236d21c9cad7178a017c46b88ad111622ec23a85a3192a0c5c1788271072621842e882b9113a255439ac3891092022454f45a3917611d4445805f11ae2f1446d86290e6a174444e81191fce0ca413889ed106508a6314888b1f860bc464989090ede2af4307860d106620c428487210f261c2c2d18229058d39d646b8c6198c2222a3e7c3f50a1e13c239ac88b00be4192319c89d11ae22b44638ead1d861f3c45d405f91a62f1439a89eb11b61cd45e289eb0b96173400c805f0c6642744458ec301ca048c7934d6193662bc23edc5211e09048e03b82bb09ae048a02fcbc50b962b5c86885cd113a)) (q (ReplayFast.packedGroup 6 0x2f64457413785fa09dc7ca84fb20a230c4318851d026e1b824cec2770b9a27b417e899d0a3a04dc4f1499d84ee30c427d8b3f0da21814648899d14fb09fc60a4a25830e335a4a1c3d10a3a278c17e8137906e1fa419180a309fe04da051c84310e20c0405143d1895e12cc78c839d1b650f1625784b3075a2a0a17ec8ab108e21d4191826b15f104de2ac8141142e20f200dc943078a04dc463801b112a31ac47188ed10d63014429401b878a04dc4a1815b0a3a401c41988390f121c8c1e8801b05f914061f483e7083211ba17ec8c92066218c72d884a826f236c17e827709960f144a1815b0a3a401c41987891dd20aec365813707a340bc4484137a00e20e439188330f12006c8198863111a09545ca834b010604dc25a83d101990bf61e2894318c609dc2658d7312860f140ad851d200e20cc3c48a53106e1fa4589903705fa13fc53842fd915e434c17e43c5928609dc28084c71352202c1e24a1b90da30ac41e480b8ba227b2280c8db04ee250c0ad851d0a02202c46345018e0a132c4f788c71e1e177428088da9017234c4ed88d7109222747f3814108aa202a2f4c5e910e1140646988d71b9a222c5b58833106220e439c87890e421e4c3918877063a18a41778501058e286c7148a7d161e04fc0208a2502192d3645788b110b62d344384dcb83e20b9a4a1c9431e1d36ce5ed8b9989f2372c279455b91963f3c5cc855a86b70f9c1ad8db29e3312bc259835d15072f6c27c494384ee2a0c13c8b650d5e2d7c006828b01c21f1c4cd8543006a32ac0f58d451a360c2c1fa89430bfd2a0e4568277118e13fc54185930b2a003478c87fd167e24c278cc0e11336150c36a803505da3c6278ec219031134e625783ad09e12a0e7d488c71a722a0a753c21b062936c610d894299c310841be4cc18ba21b1264dd0c505c52ae606c851a84ef09dc45d49358866278a13bc8ad15722b5c3b8811f04ee231c49a82bb11b63b0c530884895db1be4576493588ea3aec46d84ff12691b6636c88c6957322b413b8ab896eb24c45524b6984ea1c4255cc8d71b62231a319c29b05d109de56b811f04ee166c3b886328b3709e42ca81ed0c323a9c321803501be0ba42cd8d1a8c67047c56b82791e3a0f343e38b6715ae047c13c8f1d079a2ae4070863295731f1c13c8b3302660bb455c8a891a6d1f1e07087fd17fe13e2319c33d1eb62a2c172409181c20cf401a8f5b05ca114c7a5406980d2024402946198c8a07ac75343cd96be003213bcad7213a09da14ed09f006909de56b811f04f209dc2c98595118e1c1400688ad01c20a7448e82d309fe0f3430c87fd13462d9c599833c8c33038413c8d1b052e0fd40298b7309f10f3623a8e971a3a01541fa8a4b09f21f1c28e897713c2278c79342d3a18a060c10b8d44853b2c7c46d863311a509de56b811f04f20a740f682771fa605c416981a70482090c30c42d395ae09e4762830b061a114c4938b690f4509de56b811f053a07b40bd817d04ee289c30283cd082e25345b484f501be32ac5148b0c853b2b5c08f827905a6326c14e82a30576291c17489a303ca07ac19e8b75006200346f6866700da24b40134c9b9a360c2c1fa8b75001a03844a184f91982326a169cad704f20b4c0c190c50432085c7c982e285a72b5c13c82b902fe2dd400680e1128633841698cc10a9a326c5998bff87ea346a4a1c61d079a250a169c0e104f21e8c0c884f905a60fd45ff4b7587f62a0c30e83cd084235345f78b750a992a0e1fd8a831fb23a2c7c78dbca1a3151c3b947ed8c421fb278ecad7150a047a530c47509fe2982554cd1b004e0364554493593ce24d441847ed9e3a1fb452c50cf89ca044c84c8034a19b31940f850b7871a42da0a9c26b02a62c8a85fc547066a1bca2d3c26b142907fe2d381fea16b3bd401a85470de53afe1918ebea13f0cd484c509d9fe2426e77a9099195300d4272c4e505020384654509981be123c836c02f0a8e41943b944df89be36562e88d94a0cb0fec1ac44e58cb207ac272859320770fec3014ff18a8a044c1fc8657121613e46e283cd05be17fa7f7cdc507993efe1fc864316be25340064ef185022ccc6328dbb00a52c8e135832316451dc684986f9202e38cc3b847b1805e037c27984f9082a2cfc6e2851b05d204146a987b107fa002c0f847b187f607b400647718df2424c284cef10de5045644588d31176056c29b88ad0a3a11d43d886a711b60bc43b78c93063a2dac2838509106620c43c98c010e161d6c3b881148f6322b423a815b0a6e14743d888da99af07540e8823503511e160a08a310f0a335a7ddca6d13c52c7e15c8b1e94cf299c4244fad92722482533ca4f14ce28c249ac97f0f2e27cc49a4b158b962c527d5c2371ea342d434d4aa38d4a2a8c45d46618cc2214a551c8d71546227202dc50700b5054e0a98c8e9e5f0afc3664f0984ba3c22579c6a115e61a6a793ca4f10a53c3637c864f0de1120624082889e13173434d4f079066242202dc70b00b61c2208ac32902292be61808af88dd30fdc3744edd80263fc275fc6dd1d7d0176135805c924b09fc4924ecb8b263eb25bec45316f93af632886fb219d3a767dd84929aa703846a946e9866a1ba2133c59904cd3a460108f8c8adb15a42b64aa984f22aa26c2c5911b0924960f6892480770a1401d41738a8a) (q (ReplayFast.packedGroup 6 0x2cc21bcc67b038e006c7e8819100b21bfc06f8379057e026c09a89af0d910de600d84dd028a10c42e940598cf6071c00d86ff0aca190c19e803101be1cd433484810b360de46f6800d00b23dfc68d90c68e6b09e473b84671a360ba46e9820f0e69190e00d81c70dfe159463082790cf60644541873b13da00d42318b390c86217c3a18f7f00fa2d3a39dc279083a1a6c68d873b0c361d0c10c90528acb19ec0e3801b0dfe1eac0e3856500352a0e130820904260b8a4f6c031090a19a233dc1c700361bfc2e68a01002e19ec29a8539006a09744f682b90d9a074c2af82430d4127b60e3801b0dfe1734500867b0a6a14e401a825d002e27b46558a4f8d42157c36249ed84ba14e429a85cd0dfe1b142af86a10d46295414381cf04fe279610c81868cf7006c0e386ff0b9a280400b89e5005e097433d82b903a60754751819b02fe0644527493f9efe3ef233dc1c713ca0974017801b0dfe173450080170cf632ac7518f09083a073c10c87359efe1e8c30d467b838e279412e802f0066006c37f85cd1402005c362893f01b2430439a8b311d4e27b452a867b039e08647bf49ed8d42159c3e582e3048e09a40c588ad11b63aec45d84750f2e1e1c647473584ba006c37f85cd1402005c784828704d2236c45d88ad08ea0c8c39a493f93da13cc7bf8453127d27b612e85cd0dfe3c24351823f050e159c4a082e6850f00bc019823f14aa0bac1718287039d279600d81c70dfe173450089e504f20ae436689ed067a064457b817f02f6293e7bf8aa493db00c406f84f31efe159c12f8cde93cb006c0e386ff0b9a280400b89e5067a00d4231885f0a223dfc12f8b39041e086475381cf1b1e0b8a4f2c1c70b9a006c37f803101be279409289ed0cd228dc527857b0d321a8410a8f7e949f159c85d4a378b9a256a519c20f1d4e0ba24f6c01b038e27b430a8dfc93db006c0e386ff0b9a1b144f6825f1bf927b600d80df0dfe1a8c2b384f28e6b1cd443c8af91095279606f86ff0b9a28040c8809b026a1b144d7c56b2175250e11b86a08cc322dc46286611101217e2bd885ba18213ca3e5c93103ce077455247ab857e1b1a2b2c6ff15e1071e00d811500361f2c29c85350a3a071c27d84eb006a236c36a885f05da09e405141c780361f2c29a85390a3a1eac5578035115a2d4c45d909510b61b4c23a883304f20bb43e980a3149e0364070884920a60aec26e89ef0d9615942eb81c71a4d232e26e8c890bae1b123d5c7cb0a3a006c45688db10be22ec23a89e310661f4c52788490576137413c853916be0de44f785630aca1b2c69385d7038e3b1468e82ed13a21eaa42fc8ad13c622ec419847510ee09ac39e8aa311a5216e85090948fdf1fbc2f347fd87f635347bf8453180d1f2e00d87fd16a6236c78586d105da13ec19187cb04f224c427984f101b2414c357816519851ff653e885b050224c435784fb13e61ff242dc00d0b260fec6a6850f06fa20a42588f1f07611f2e16890a10dc5150e06f90ba890b120406f8191091e0032240c02f0062419213bcff51c25006e13b801b0a82120437c8c4314661b12240c277003615040ad84811fe23c3a240c277003615040ad835b006a1394787435b806224cc19a90991de50bf601887b0826f2cfc6a2401b80362b5a048c5cd13d9006e00d80910b9609dc26386cb023e09e468882bb0d5e0d6c1ce8399026e0f4420185970a8600d40b281c304f2414c06c80a2826f09e43578a7d001a03843e385431c5e00d4029829701473a3c174409191b6006c17e81370122028c2408277080609e43578c31078a3714242859702ca05bc57b8a270d821b0c211841b0c671a8c34c823904c112161b0835f0c65120628e89e3106620dc39087e9090a120445788b11582216a242ce4f1191120627f84810ab205047e78ac110950bf609b82770122028c13c86af0b02006c53e8b5f1506147429f854305fa22dc468800d10be00d217ec2fd1156210c01a800d02820c8c4f181eb107226bc6a242fd85fa121446483231096415c54c86e4890b231c27f848113c6064c41988370f961e2439087e9191e28ac3548aeb0909217e5168e4703d618146a287f197fe17fa240cad110750bf644d903d15a2210209bc09101460aec83d827914fa2d7c86b88168147386c04880a3026e0bf45a680910646279443c88551bca21ec0c986e30fe228da09bc0a301222d34051827709962f1446488751196160c24040a3814622b45e282fc8147006c53e80910146147409b8bc510b6357c438413790be357c43a40a384ee132c61884af096637141d68093012a391c00684f90b2603645bd4091803609dc09b8091116e23442e684c712fa315a048c09104ee006c2e68137098e25f44f68942812309dc00d85cd026e131c4be89ed14fa0bf4048851d0a7e150c255828b0502038401a8317047a0ba437282ed0daa13fc05144ab801a026458540919e3200344988b3f09663c64006809705160a043fe8091047a351209bc8db0036173413b813704f225f415c89ed0956100c57b817f02f62aa4011807d03860a7a319cf5309f112ae00b827916ca2d7c66b8a830a7e150c255800d006a038402981eb0c652a0e13c8b5f133b2d9435786318f8e003209bc01b0b9a09dc4ce89ed026d12061358301064626343bf879709021b5209bc2fd026e) (ReplayFast.packedGroup 6 0x130c25981db115a21dc040839d0732045432f8403001a09fc357816f02d63a940c083170132202c0a9418184fe3f8c17182eb0426423a08ac08314fa003453b828b050203840498d5304d60c5c05182af05da1e1c3bf85a71091020602c801b0a66130c69c84fb1f16006c02c853302b6076c1d684f901c2130c69c8f7f036e29f40068565123d016600d81150036016426c80810b96256a07fccab12860cf2040c0810302071c07f907a83ff083c6a240ff803603fc0ff8d1b0c3a0084863864283ff143c1fa8f491a6e32ac19e894d047a0a9207fc27901fe16542c9800d01c21f1c29a8539006a32ac11e87f10145071e0c08081003607fc1768d1b1e16143c4e883f51a6e2e1c19641818102006c639805881ff3bb47c9833d1efe14e43d1408787e61092040c0590036020418b81c701fe021c0a9c18111b5021e00d80590102071c07f8317115a236c45d847502a60c441cb8087120e2f521cbc6050ade3bb2188c51d11b60cf40188667196e13ec7bf81e50da218142bf41c781020c5c1838f11038d0c1e45b88c51102214c180805c834f028c6a28df481ff136400982bd17460cf401980fe83032d4c16880878dc620d440486d306021f8443e4081830222b4040821f11b622ec23a81a71d7621241918089215620cc41887d30e7a32fc0438cd9094a09cc18688fd071a1c320d3c181115a236c0e382ed010207ac0d3851d161a35144f1800d1066247c3e98605085d069e0c08191010207ac0e382ed034d071e45d88ad10920c8c02e887683030204017803300b2006c45680ff11b60c8c45d847502a614740c0866082a7278c419878911a6054c43b418183d606440c081a7961a0b8c0068d4d15222a320c0c19103d60604229891f0c3106060c88d4d128200340c085951702093a07fc4d90ba2004c50082bd1a4615cc693408180b2006c18888ad010217440d388db10920c8c45d856d21562d4c16888351ece20246ac87e08103006c02c831109b2020432f8307006a14d422f8191038e003413f80ff05ca0b8c86081e11efe15da07fcb5301fe2a3c2bb41c788be0e5c75a8f5e8103006c0e380350a6a0fe40c88669001a2c34247808119b919a61fc801b0a6a164c6a684fb1efe20bc603431180b2006c4568311034e236c19188bb08ea15b4330cebb16a60b448558833106a3d9c39e880904d61f822b6c265038e00d429a81910ada09fc58681ed0b2a06040b8456d8a6a00340c285931a9a1ff427d8f7f03ca20bc10e4311803617440098a010ada3f44188461994fa00322e9c88106021982217c90710e6313c41e430d90f2282446e430789b214e406f8191013604d436285712175071e29c8484834b0a044ea41818302408202cc01b00b2045203fc8bb113a234c809886080b3071c33d805900fe191483d407f838e006c02c807f0cf61bfc0d2823d046e0c1c186907a883b1374860430d8c32166c21785931a3635140064307883a1a6c68d8a271a8a008432141a580660ec400d81a5060e41ea0d2c01b03fe346c23386ff18c206920ffc27913460b8c06c80e1218a414a0d2ca5d00660ec400d86ff0d421a6411981a51ddd01fe02c81c700fe187c32288db1d9e2ac203fc0590cf601fc28e830d062e08f446d86e510661e242b281ff1d9e15fe2fe856f8b021cd20ffc8af03fe21c22b2c6051e250de637f8a4e861b01fc28e805900660ec40e3801b0dfe0c342af83790d890c3603f851d00b200cc1d881c700361bfc18683798afe0c1e0f5842f034a0c1c5e880e106f10c3635086990466096c0d287430c363a9c20b842105c63514356827f20c106963098b3106fa036474f837880ff016433d81c700361bfc03f81a5047a236c1868eff0d1a3bbc01983b1005e16ac258800d12622a2c6a2430d91b60c3473d41a580fe016401983b10cf6071c00d81910aca1a5c2338eff06f210c401987cb048e06940058a488acb1bfc2e98f7f03ba096c34f824708a619a203fc0590cf600640e3801b0dfe236c03f82370d360c362b288ad1d761cd203fc01b061a119c01786ff0322027c34085110ade159c03f80c71e5d1a063e584f301b2009c12d869b048e3a9c334cb1903490de612784b100190c3637f86a104b63dfc2e9408181b23a9a02cc67b038e006c37f8fd100b2020413c830d0d020de419e81910ba6143c2888d1b193623e21bcc677024e1a0401889ed076219a4092859b085e12c46438d1b001a431c7bf430d8036071c33d80811fa20164186846708c600d468d827901be150c17485111efe43140f28a9520a50c3613c86ff06f20c3419e81911506174c34f850f0a223dfc321c21911f10c3613c86ff00620c340928c870afa143c2888f7f09ba1b0c54a88f902fa3a82186c0df04f22a0c4d18c6505d61a7c1868f7f128a3d221bcc59b085e159468d869f19220984863800c8103006c0e38fd100b21bfc1bc86430d020cf401881250cd2321c2be84810a2213740408a7d0e77354c006464386f2006c0e3867b1fa2016419e88db01be049439d8c870c863dfc10a821304120ba435685fd1ddd1cee33d81c700363f4402c88db06f20cf406f868d0a8613ec7bf8eef03ca17f43568a968e6b22ec43b84751645190e00d86ff190e2a4434f4379838e0de400d864308c600d2321c01b1fa21bfc21885d390be13742ba45659d22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1408a41b18362054c040801b082a10bc2a681150b4e0a2c742442f882a2a1404080df0abe10bc006455f826204cc778442f87f610c45f744158362054c040801b048610540178b67060e169c0d28e84882b054c040803501be04cc20a84259bee107686682ea882b2d4c1ae8a8f17dd06c600d8153010214e42d390a5036219540f58603034a41220d8c01b02a6020429c85a7022a2a1401a8307034a00341ab835d073a06c40c2861716a602043688f0b09f60bb427b821d01b2009c1be8424873b08e411a85b486fb157c2b186c4860f08ec11f85b4836302042998b53150a14741838a0103610c1e299851d0ac21b2c15e81b18ba6278c41987d3085e06c20a9c081003600cc83f8443088e16cc2e38ca0816320c44f84081803602042c680b102c22f5a058c01b010216442c780310066003419e81908103054c00d8081016216fc37f864908c603043508699042a3dfc2bd8575083a13d2152c877038f22ec6c088488163071c00d808102a602c41528617024e12947d442a582a6006c040803300b2030427884f90a1e038400683a506c616cc21d81a306fa13641f481bb0d9502c61fc8653193102060a9801b010216fc15280b10016283c01a818981be2e62058c153003602042df82a502c2003449f856f03120d641ae80b083131bfc2df825b073a281a058c01b010216fc0a982a502c215bc0c48a850dfe16cc08a85b90c3e192c06f818b0d5e09a46c886c5016215ac04d8135062e257c183439d8ace1b12152c63f1f1a07be0f286150bf902060e3808083133a140ed408182a6006c0408161001a06242e38a85030a185c5a982a50d5e07bc06f82e1006a2a3c7de84f1043a0d7469041ef82c200342e38a85030a185c27c84f306ba3dfc0f781dd1dae0b9a152c2ed0d5e2a244a041898102006c0b08fb90add02060e3801b02a602047c68189054a24c4863803508a63352152c2a505fb00341fd88288313120484341538036054c2c8858d17ae0384498816109f2371401983f10739058607081891261054e00d81610b7e054c17e8a0f1d62006c0b085bf05fa09fc20a81528adb2cfc279435580462cf217ec01b02c216fc17e8649018216cc27c83a51f390bf60b08153003616fc2d3812f01be2a1417e84f909e609a414084fb001a0d744c5835511b5127e6e2839d8a3607c40838d44838f09fc49e801a82c3054c759801b02c216341ce81c701c2062624f8a9482c3006c2b685c702c215fc13f800b00362a1417e8ef9031200946e28a488aff006c2b685c702c209fc00d8a8505fa00d477c8f1d19a915b60a9816104fe006c20ac5a705fb2a143d8416182a63c8400d815305fa15fc2b684f909e610541fe835d02c207ba2bfc1530afe038416f800d1a9a3fbc48f457f82a613e4279841507f63fbc28d8eed020a1cea17ec1530036169c2bf824301be2a1417e84f906ba37da2bfc0df0afd169e08a89c712a216d22bfca8509e613e459f841507f6146c00681050502028c6a9456d848a1992188c5e70ff21b8a0b0c2410b79054e00d81530b7e06440b08bd713f641e4188416182a6064400d85bf17ae058432485b3074a36a400641618322006c2df8311001609fc507803501be319417282eb02c2059c2dc83ab0ada041c279456d862a15b415d85738136053c09a456d962a2bda188c191003616fc188800d0ade15b41ae835909f2192c06c85b50a3608d4211841b0d3915be27884f301be04541ae800c862306441888b31001a03644c4456d9b8a006c2df85b90b66192c52a81f101be2a147b644a5874a24021cecbd70035054e00d8153073a06447f78dbd17ae15b459b84a48adb006c0a9819117ae36f41ce8fef062212966d48dc5001a3a141b184150a3633b447781f0873b24c42798bd70d5e09fc7428f5282a7006c0a9858f0b2236321aac8ad1176231c761887706aa34ea0a9c153003606441ce83a5210112166fb893c873b00cc0188fa91d6a36f41b14397806600c475a84f0865b09ac43b4153803606445eb81531fde13ec63f801b0623121464e415380360c440a985c504860e6c7d442438b7216cc121866482a7054c6cf83aa82a71c1400d8fa91f7a1abc279802104d209e463e80df009a2c7401a832d003238440a98da30be50cb62e3819f0b710c460c8801b090a353400682a5049d0b5e7408f78854b195401a41c7803624c45eb41b7873638420b7c5b50342059c845415b91aa236c31188d682a722b445d84751176236c7618aa1109104562dc8a550b650306220843d0b6501662da84450b71006e02c801b0a6e056c64a83350df61bbc4a8811509b21b1436485cb1dea117c32b85750afa185c2888127029203041f141158036016429b815b0ee2006c02c853702b61bec377861f192a0cd43c688cb022a3bd432b844108763aec5a98b1709f6143c2888f7f11ae252447c817f02a61c8403f4153900e29645098864822b14dc37783351dea110421d8431162d02c637f85cd14010206012850f0f45016600d80590a66056c26181db0162020413c86af06be04544d4907b04f2267208ac01b0a66056c13c81db098634e41d6850f0a223dfc27c8d1b01c2414c0be800c816314cc26184b303b61bfc4db86c50d9234e41d685cd1efe13e40db83c5016215f4231868d0d2e352c16b86ae8103006c02c853302b6) (ReplayFast.packedGroup 6 0x361a028c0bb0db2014205dc05108b202ec37986ef0cb20cdc0b1c12b1c1502ee02885450a8e1cd405d85d701761a0402886ed0a8e0cdc33d8b7301763b844e3823d046e005c0b184590a6e1cec3b8801708b219ec05d87b10d8e07340c38219024e1eaa3d8c01708b219ec05d80510d86073c0c38219004a247c1bb87ab89361e8e02a868c8ee313ac413848d0d5a164c7ba473b902a17fc3028287092613ec1474375956a0dd20b1c5950b561abc41382871cca058c678849288b319ec05d8051163e0ae452686c900be15142a383b108b21cd682c86f08177014405d86d9a19e139485f86d91e9a1bba36cc6571de902ee05d90668d2f135c15f467b973e15045f286ee88b32d942a386ed066e08f422c865f0cc730cc14385fe8cbf12c42cbcd3f0019116672084e9104e12342ff86ad04323b421a1c141011209ac15740bb8ee201444f5853703fa19043788343202e02ec11e823708b2185472082870926126c02a84d70d190a3e6499068850f30cc696860280a3014401880330a8a405c37986ef12a2187c21d84411f6213c427c84fb1c82143414782dd05aa0b7c5a986af0b2e168c14385d789ae3222143cc0b050e134c54982668b470ae46f445978c2e099410e8165030a165c48e80150b46134c5ae45a391a62d4c1f1cebb1176168c463890f109e0f8c47245a391462f7c42c43e390060a64433428f80a2151480b85a280a3014414786631c661bba1a1cc43173d0a3e3b8828e855f0abc4d98e828533197c3548342851f014401a85470de63d9441540bb928e1bc42a3833680a302ec02881fd15d2193c786823715e60a3c26b89ef200a3a72147c0bb00a207f4574864f1c063c3411b8af30b9a3aec017828f0d5e3dc414c86050e862adc33d805507c6175a346c8c71092222c3c288ba8baf212c46488bd0f0a22321f1c3e308e3324c44343e387c623fc41f43e384d2324c42b865f11050a66579869f024e11ac24d84111fb50a3e5328245051e3dc4249849b1fb61b0c1b0800d07fa3bf45ab428f94ca401424d8fdb00f60d8480a42459a5a049a05dc50d0eee14dc6d2405180a21bbc37883330176135c64489ef050e33cc73a8acd092502ee19986170d2e134c36286c9050e174474e82bf052e0a6476b8e4080a3091411f86f30a82014426b828700ea01ac36480bb13de1b14644828f0d5e175c30b81270926144c275846f07c62dc400582831fea0b9a147cd490c2e175c0938fa507c6009423742878d8a199c24c4051847e091402882870d5e11c426986c50d92185c0938e89051e1262238c2450de61504346441b99ee0b9a143c2450de6150420d8681048a08fc02886170de61504356841b002e11c434b836b05c60bac2778287149a3a1c68d4287847209141438cf7024e126a34bcb530a3a15046498aac8837352400a86170d1a134c280812707c6106c249468d8a3a3cca028c1a514ca1abc4c0804b00a2401433d468189a6330233dd01d0935099e133887886cf0d9c46f46698a8a2732333c617024d19862a289988cbf0e240c980890fea28aa321c6551a0115b61d581148acf03041ae81148363006c0d881268abf0fec6e3449f8caa180a07dc4f909e203ec7be40ff8036020407f8547066a2c4464a907907bb037c19a8547005e107413c84f30ada37146e540ff810203fc37c90931b3103fe040801b01fe127c2a085450abe1714311856707b9188e0058035075619745bf43dd8102127c2a0809f0036157c2e285c70032151428e80ff006a0ccc272800d1cae163c35e86bf150a3b7c77b83dc8abf020424f854501fe006c0b7855f0acf0a040708035014613941768567115915fe15d88108acf2d4c36c416f8b2209fc01a8ef50cba05ba2afc0ff0102127c2a08623013e151400d80350cba0ccc0068b590de2163c1ae85b5060e2a140cf80190afe159c2af457f9eda13da2b3c0d9163a159c63b857e8c47020424f8545003600d430cc65d001a0e6c5ac449f803641e424f45f3900a2b6224fc01b01fe127c5eb80ff093e006c04085e7006a006c0068dbd0949127e00d80810bce001c0708931006a13e41fc83f1093d179e1998df28ba73f941a3457f8d8203122b3c0d9163a052c063455f89c62b2a20dc41b08dd10e600681530b4e37cc01a41538cb60e942d940ff8102006c37d8537192a273477a4081803602040a9858f0b22163407f80df02660de2212c4530d3903fe07f855f003616fc0a9858d0b22163c356808117ae038421c80330c962d9c05185670afe16ec4e384248aff12b42548053052e1b2a2b3c355167e41ba07fc01b0102157c2df837d0dfe14d407f8567006a06941198a068acf006c5eb81528abf006c0a98bd701c216342c886ad0872028c00d81530b1a3fd2221c00d01c210e619e841c884b08ec0d24379805e1092145ca0f0069054e040801b02a616fc217828b001609fc50780350a72037c0998b33091e2a1459f835514850a2e00d808102a60a2c5428539023d0a2e2df842f0b4e0a2c0068035060e0692145c5bf085e002401a828b0c960e741bc442f8886111c2d9441591823b6c25041b1884210e20a9c01b20f2006c5428153010206c42178faf082a00d406f855f001a0fec5f78fef0bf6049c2d684b0885f006c0a980811f5e429420accd50caa07ac30184ef07f636c40d3428b8a9a)) (q (ReplayFast.packedGroup 6 0x151c373843906de0ebc0068591127a05a42da43af89a617144098b53087239d424b84eb075e134c24b84fb0b8a204c2f986ad00a62dcc2bf8f468be700d435781150b6a260402783c7033e339c15f443989a6124c27d851308de0fac688828e87cf01bc26980510b8a1b1437d81fd102641e421c85f30bce1cec018865b073e390c4ff8b5903461ab47b0800d1b2a06ec070809d07ce1244029473b82c23da42498513001a11bc1cd83e08be710e4028907900de134c2e286c50a8a151c37580350c320a04070836b0adb3a6c249406f80a201bc3c6854112a62f8c1d483a71a3e1be42b687350b1a19444948b1104d233fc027800d062e0cec4e385a70b5637e415a860509f63cec549876d0e7621b442a8455019617ca39ace1907fa2e640118dc28adb01442a08be3074e0ea483c8439050f0584006406f80a201bc2c68651087219842a285470ada00d477d88ef050e17f2330c6510b1a2c442b78c19075607ec2d98d8504823c8a2b6c06f0872014449486510b1a15142a388270c46126c7ed804b209110e60288307925229f4272828104ce003471a9064850715142a3856c80df014439a87710e6a0c1c03780510cce10e43308fc10012002c2c786af1c220ae4141443980de0c1c3338735186601442a285471df61ec479286c1006a197421c473580a21cd465c83071866014433387cf0bce3f043f0c58f02a60d623e7c3070cce01443e3d079186615142a38efb0f6234dc71c81148f63144c6978617024e045239ac05120f20c1c03786c1091619a485f87351eb11dc637c85bf0c8e10e456e43078ee2124c27d83071edd1dce0cf85ba8ee30c1c03780510d821b0c33484390cba3dbc27d80350a8e0bcc37944398cd21bbc3788547066e090421c85a6860f014418386bf8df2405c32389c8860f0c1c35f8fb909251db65498874827f04fc1a4473b952621ba35fc0510bce01bc360837b8cd242d2183c05100de1cec24983071a160dea183c4eb09f62d4c2a3854500de014435f86eb06d600d435683070daf1b5c173473b8a8e151402886c10e6b1eb432e8e348db709e419f830b04160ba2037c05100de0614270cb5309c101be0378c3300a2061439a848b20f23d644858efb0db51cd633386ca8db7014483c8c33091634dc71a865d066600341bd86bd16b11b6637b812b173213e41adc35d16b101be1ad806f19921eac0378f708ae719bc52c8c248adf196c3e741f98b1e0eaa0c2c6f90f6901be0fc85450a8e39541ad81f90ae601442a285470ade41e40378a85103e38e2037cb730a8e15140c2828101c200d402980a3066601bc634418580a241e40c285471c6a0ccc72b800d0d7a163c2b38307073a1b64608849a8db3185c5a984fb1c821b5c10e45738d92124c375836b050209e4744456f8b8e1e0c36386e7006a067c6fc84398b76163c20041f980a207e41f1c647128d07e61ad801703f210e402883e300a241e485980210ae601ec51a8f8a887301442f38cc90b8e1b1c37c89b9033a15cc00684390b1e054c28a856e8ae7002414080e10ee60274498848d00a510e6006858f08720cd406f857283f3014461f878303f20f8e5428367903e2f5a1adc05109ae175c61f81f99f22124a0d9cc710a0101461b380510df206cc2a084bd17c60d6c1f186d907a2379c1cc85d703f200d45a9800d0666079c13f82e305da0d541fe84f109f61b6a36cc3670366150402886f906b60f8c25e83c51a72175c7c846819d1a21e21f1c4e514fa0f8a330c3571f81156e46f8ad910c5116649b82b0836706cc1b380510df20a647558b5302ba235c46988d50fda2182133c5450cae0fe40ca84f90b263e720d9c05106ce06cc37d86f904ce0a6653e829909ca0f8e22c80350b26151432b8194875f052c07e8e3c853300c483642678bae0f8a0d9c36700a21be437d80170366099c2728a7d03520a64463884911760504044909b10ee0cb41d7811288e7243484d445989ca4344006803501c2198214cc2790b460ae43578e4113721af4122849284cf234c02886f916a61bec14c890704cd0a6602886fb0df23aec0d9836711ae231c44e86f916a622ec401884d0b46390437c86fb0712200c487861f053214745ba90770dee0b5467e42998ab61f945c141b386ce014437c86fb11ae0a6422c81b31096232445e8879219e0504044826b075f0c5c15741b380a21be437d86310aa60094239886114fa09541d786af04d2212444e8193001e06cc3b68917055a0c5c86743af89ca164c86883af1f4118c62a2909a88b3014414c86f90df60f8e6f8826685330d9c13c86af0532139453e8b5f21a200d42a286308533014437c88d70df62d4c14c884b10c6232445e889f028209540078089147225c4054429996a6160446b82990c420f8a14cc84d117e228414c886486cf11641b3805f09ae1b2c15e80510df2419a22cc36708b2254c5ed8bfa88b3014437d81cc86cf014437c86fb0a8215142a386e708b2135c46383671b2a419a1b3c3671116135c40a8c930c0a00d46d785ab171a164c0068e411ead0d9e1b38b530cf6221c446888f1006220a2ebc4d71a4a01dc15d902d0bad19ee5a98c928baf135c15d88f3024e1b2a1b3c4d706ce0af43658617024e3a7447984fb142e099a22cc0510df615040e6c88b118e212405d88ba82bb134c4d440bb82ba) (ReplayFast.packedGroup 6 0x14402780650a6e151c2a2905f05ae11ac0138e3504b6159434e42d786e20d5415ac283001902fe29b8541009e3cc4062805100ca151c2a2849b0926139c03a80bf017a0ad401382b508d61adc41087f31d76417c03f825f03aa086434e42b58d6e20843f98ebb004a0d541418a2500fd0a0e13f803503ce3bd417141ff9c9a1adc40d88210f261fcc80d8f84832b0bdc43c40c5809e01442a0853716a6031435988210fe622ec46988d7113a2d0c46a40c5914a230c47388cf11d6200c470405180a203140ff858d0a822c440ca8c190ca23f0414184fb0a2a39045988bb3001a26045a2428385e62c420ffc0c500a21504588819518323f040f9850d1f8a261c25c812f14790656328858d0a82179c0ca8933006903160ff8f71018a07fc0288647160e15042788c3305e507fe06280510c8e15042f38933006a0ea425b84af097e2f6c70a84f320ee13ec28986db1f29054e06e8b98818b3ee40a980c500a2150427884f3186609bc687812917ae262c25983a7001a12fc83880250d5e09ec859415380a2054c14140c580a2054c0628541009e179c0ff82830cb605845eb85f30cb612944a782d6850715042d741538a823f144c38db502520ea41d3894f0e6a3bd458340c59f7201442a084f109e630cc06281530b5a40c415a41538a821122062c54109e6013c2f380df006a196c571405182a601442868537130e24346a68b1102560eac4e381fa80a3054c328858d00a2031458886ef183207cc0b983ab03f616cc4e382410b861a2c09585fd20ee078c0d141f38ca216ba062c1530ca21634028804f0a8a151c71a882703e6340c17e80c505050bf6328858d05fa0fec1d581fb138e08ec65e868b0bf90bf62c6849f16c208f465e41f38a8a151c31181530b1a19444138e3500a2013c0f983ab00120fec60d82fc83e7428c08a415382a601440f9850d09e230cc17986f304471bf427041f383e613ec640822302a6014434986f70ade1a542c785a68d2b1bdc19b856f04820eac2dd469380621b622d7c6ef009e1c1a0f9c04f02a601442788c331e620bcc37b861f0c8e07ca276cbd711ee0032111c15300a213b432382230dde1a2c093882a89db0144270444985e61bda0f9cb5303e61acc1f3cfff112507ce410880911ae227451d88c682a701447b881530a8e151432381f3006a013c29b84390c46014406283ab0b7608d41f3837719d6106434e40c5803200242c7856716b23f6c27b8357092a038c0268f310582139c07a80c483e701447b88e3503e611246758126889315142a3862303e60034027853700a2350474e41f3809e151c0288009089207cc46c4449824e3a6c3a180e283e7013c29b81530d66206448b858f0012170c32385450a8e188c0288f3103e61bc45ad82410b7a0d747ed84f7092a038c27380f516d907ce2c786470a8e1a5437581f30b7a37340c590a683e700241ae85af09ee091c071802103e5054e7dc8152887319740cf85b503f307e42dd415382a6013c29b85450a8e10e42c783ab1c6a19742dd89c71d8d10e60a985470a8a014414181150ace0d5c86543079faa22220a9cfb90a8a151c01a85450a8e188c29b8051009e054c2c782451d3a3504006415380a2013c2a285db0c2e3ecc09383ab06ba432a028c30702a6014432384390bce088c37783350d16049c37384fb1c82144c25286fb0b221124276800d1f2a16a603886da889316a4349844900691bee02886470872054c11183350bce170c01a86fb087a329237dc0510872054c48d8222894b163c25280348dcf13c4279893101b20b5416f8eb5006a003421e83f11cfe009c86a8e5c8873054c02885450a8e188c21c8e4109d21b9c01a81bf866606fc00646e78c8e163c6858e35132a077412d868b048e049c2d783628873151c2a286230a6e054c02884391c6a013c574800d0d160a040708d37024e028c1fe8f3106a910e6028853702a6191c0278d0b1c6a265434a868b024e3cc42c786af04d210e4277835d0b7a08ec17388d905da258443b44398b1e0d8c27b85af05c2091a028c1530cce054c02785db00a2179c21c850d130e13c449880df17ae3ad40068623033a196c651443988723ee4027805109e624c406f8ae30cb6188c006443980a2179c027858f094a10e22f9c707217d05be1998f9a82a7054c61981ff0a8a151c0b7828b1df6191c08a8b591a5e00340708e0883ff179c7e08c330fc105be3e3815382de179c2f986470dee0cd401a815303fe13c449886e683ff00d47209079001a038427c8435087a16ec0d1825f0d3a086c0ff41538b1e054a2f9c16f0be6179c286898709e224c406f80350dcf03042c88ed48be705bc0278ae30cb6179c21cc707216905be02785450a8e14dc0b780510c8e1eb401a86eb00de0f9a212c46b0d390f9e798849b09260154273806b001a163c35783af84d223640e6c6b710361dfc092cf111ff901be720851309d6077412d846b084a0b9a028c04f0a8a151c29b87070f5a197401a404f80a201bc0278541158d013e03784d300a2171436286fb07ce0ebc2c68651125216cc2da839b073e05a4006804b009e126424b83c7104e2c444e38125018e07321d7c3e700a20ebc2b7806f00a2134c2e286c503fa2d4c1f386fb102610e473a8f71092d0ebe037805109a6171436281fd16a60f9c37d88130a8a))) (q (q (ReplayFast.packedGroup 6 0x87c0ca844f03aa221c43982fb12b208145d7870f11fa11341c383ba83ab181435988250e4620843dd83890776112c5a2869d0d9e1554124834c832b1acc41087bb10361dfc45c888910ea37ac7c08959080e0bd4102850a8003227c45e88c910f222340ca8f030d6e181440d8819104626c456183090efe1e4c4f087e9001a2564611844f006e0814385875b00021c220e6c31300eb18147814039807e151429b80110c820144027806500de15042a38f31195200e2037c5151c82144c2748b3108d6015e2ff82090d3900e61d884b11e0618141848d430019004602785410a6e01442a283b10a3a00fc01c88a51c6a233c47088c311d6139432c838908aa224c02b83bf07760d94258900f035600447988e4109d2209c5c6817f0b2a114c54f401184e20c6443f8a870a06141417c870f0e521c9c15780890021015e1c487b712ae27846208a191846129c31587a6807314dc28e805700de00e427d8a510e3a413201cc5370a82013c01c80751e61029603b8f2c80eb15142a3804f0a6e1c1c01a803f0cb22d1c378823d186633ac2ff40578a8e1514654803e807314dc28e803f0c6201bc01c805709f6294438e8fec8073150429b8051007e18c462f806f0a3a0d9401c4057809e150429b80570f9901be4518e231105015e01f80510a8215142a3863121960fd482c83b10962126c03580751e06009c3028bc080731acc41087bb104a1c8c40c89171b9a010c45c88c1110e21cc7148455175e0c64177803880871acc40c89e110421fcc3dd83891602308c50c83bb1882010c04686a5085a356a01fc03f00a201bc28684f1075a36d401f806f0a1a13c41f6898701a201440278057114a239c47088c3014a23ac37e81cd03fe118c4498ae505e209c418c8e4b0592193c3ca867f0f1215e451884d110a102962c186210c0e1fbc5a14057807e01bc28684f107da014402b80a5215e075437e81cd08c62b94725861f1d761adc41087f30851075672681d51c4623920eace4d17d6160c359881b103229a448b860701672304518884e814b015c01f806f0a1a13c44c380a50dfa07342318ae51c96193c33f857909a230b2052c03f00de015c28684f107da153c028847f014a3934472887b0d6e30ec197881b209e18343bf9022814b39340ea85830d66206c827877f14d237bc304860b2045015e01f806f0a1a13c41f6805103fe015c44f88a31142160c310860721521aca02bc051007e01bc0ff8057215e029446e88bf11ca2134359882110321fcc48b89e1071202245118381160a1a94354847d0c5616844978321126d0296028803f00de07fc02b90af04f2143427883ed0a9e11fc105830b03ea1adc40d88211032208c39688090f761fcc4f08757014a02cc59386d30daa230442786091ad502ce18280b30d9e142c5b7840b080e30a446040b38b061b4450986091182213c3858389144602cc2d040a583ea22f446f884b0c0e284c593808901e6142c22886750ab60d140bf903f0149082e01f806f03fe015c857898701b2037c070850d09e2153c23f893f211a009c24d83ff07e2015435b88230eae082c59386d30daa2304427860b1ad2142a105c2ed056907fe4c380df0a1a13c437e81cd08ce118c1fe8eb50666345a0e6c6fd130e1434760857b09a2430202bc06f00a2073446e88bf1142239443d86b7060209ac40d8821103224ec3bf87f3122e278402a8a2118aa13447f9884d0556022402b862b070211620e6c03f00de14344c384f101be03642a7805108fe07340fa86b5103620843bf87f31f0a241c50b83011d1a09ac3048d6d1ff5075634088de839b0c5401383f105062dd20bccf4f18122b7a05ec3371ee501be037804f11b101be0bc80bd039a09e4357806f0a26346c720803f00a2013c6978e93078a123419f829f02fe0b0a0e6c43100dd02f605e81799ee201ba0b5c25f02fe075205fc0e102c20f5427c84350d3a08241098d44817b01bc2898e4109f6014405e80bf06660cd435b81f51042208c3f987e911a6235436a86d1060a22ec44e88c7006a18246bd89df084e2d4205fc051009e01947ca82791a362d3c171807703ba082c10481e1002e34d472940bd9f7201be01f805109e213cc1d680bf00de02f401f84f115ca03167708f72817b013c798806f0936015403fcdcd039901be01f84f11866013c0628f31007e13c403784f301be0364498805100ca0b340ff82dd006a0fc476a802700fe097c0bc849b09261abc605816b017a073a166c64d20bd07fe01f86f6818b014401f84f1075a13cc05f806f007e13c40278707018a07fc7fc8f65066d07fe028803f018a013c27980d11e6207fa062c04f00de00fc27884f301be00d42208ae2817f40ac69c406f80de00fc278803315ca00bc137864f06661bda037c033007e014402787071f921bba01fc0c500a2013c032803f09f638d47b785370a8a193c199806e807f013c46c80bf009e150429b851d00a200fc74d80d111a622ec44e88d511160e2417886b3103620643c989e11882324c50c85e10d520b3201fcf311d7611fc6e686b710363c0c3bf8797168a103c092805501e200fc24a84e70142018c3a587170c16235205fc04f11b202fc5d38e9b1a6e0314028804f00ca150416b82790d5e38d46978d2d0c9e106434e825d00ff1acc41087f31d7601fa16bc0d9018a) (ReplayFast.packedGroup 6 0xde0288001009e012c0b484fb1c82144c0f980372172078c004827d00e2126425d82af059a0bd40b1865701f5058e23783b302c50bd60bf89f314f50b362298e36855f13940218d5283c700dc028800103c630d47bb41e3800200dc85c8051009605a40f985131c82013c157805f05e611bc166803502160bd430f82fd07c212340f142fd86fe2364359882110321fcc48b89e105f9078e25883e502c600340bf859504f6078c15081bb02e10bf6469859d0d4e01be44588d700de231a17ace410a2a359400683b30b2a09ec0be81e307c2249c39542cd805e157c1d981df02c50abe02884e5059900de0b4900500a2012c157803685e700c41fc8dc6859b00dc02842af80220142147c65915c505a602580510002243427981691e8a1cc469f8bf10936015407183d90d19038e01784e501c505a602581ca80df212445d806f1879012e2a285470096144c2378169006a000485c805109d239042a285410cb2400c4138453043216342c98d4914f60b320b4c04b09d2390427d82af00a238d48018605051d012e157854100a2000402581691e8a1cc469f849b1fb60fec1fa8dbf03ee009c166c5470a8a0144000804f02c600d40efc00d03be165413d8a3e838f008c01088290c3a0fec7fb41698a820abc24d80550002124c26a804f016d012e71a82af009500fe6e6803f173a3e5a025c0510ca21634000804f0926126c4948fdb00960fec00681c702d22d02157c63100a10aae02a80b7816e233c44988c30f0a214205bc6b310461d5c7cb8ac9007d014600080510a1a14dc266898709e2185c1558ae5024e00c422f843d0aee0fa407a8149016e3152155c05104cb3cf4000421d97ae2d8c006405180a21382102c43d06ba2e620e5c001218630ba028c04f11b20814028800103960dbc1b9821d1c8212447d3421d80020dcc1b7804f059a13c20e5c20504f2000485c8617055e3904289823f03960aac07085a8839709e418582d703c205f401a821d1a3a0cfc13281c9091a072c6d642ab840a09e41578e4106160b5c11f8513009e01441558001217200d46f38903001a0d7c3598ae3104610ec3ab816302fe385c19f42d7866637fa157c04f00a2081413c84f109e6037c157802506160ad475a82cda0e22b8a15ac7cb19690abe27984f10936013c47883f11dea39ba155c279009e179c35785910b1e2b8c868829d8cb600d2133cacf09e508fe19a80df18c908167dc805109e6036427889310002013c6748fdf15c507fe43e82f71121014602788d90a8e151401a800100a2151c2a2865d03fe08141b78373174e08fc7dc84f6847f2914006827b0d5e0594341820b9a360a0a102cb53151e0812104c27906d508160ff8541000242e424d805501a507fe028823f0dda07fc5a98f2b09d613ec36b41ff80a208fc37681ff034a3caa0ffc0010a8e15140ff836f001a3cac14182ed1be240e20ffcf2b00a208fc00086ed0926126c26a8c0b083501460288b8483ef0d745b841f5881610142ab41c78b92067c30c85910b6906561cd8362831b27640e341638baa00541f240518a8e1514028803481a71acc41187571b2501ae03584d509290146199804f1d8d00fe43a88731bb620f2000c04f0002236201bc04305390006000803f006e0144320878080a300fc01b850d000235344c3805101ba00345b28001006e00fc286890d09e20fd4236898700a204842bb84d11a9a3f046174051800200dc2868051032a00fa028c037007e14342394037800200fc028804f006e1904032816301a600c40e685151c82144c5988bb308d61a7410482130422247c54f40d382c600dc069803f0c8200040ca85151c822cc40c680fb976600cc1fc80fb001a17fc55f807103ab338c7ee4163807e00dc320800102c61bda0e6cd4d09e213cc1fa80d5166229aa0b1c03701a607340008162839b00fc01b80d3031a4014486418d806e034c028804f00ca00d401f86410002063437b41959a9a3f04137418d983208dc7e082f30a2a144c598842481a700fc00080a58c82010c77a86f680df02245bb8c6e8087195c1fc894d04cd00e61978a870c0a13ec2fd8d4d09e60fd45354037970a00dc01f80390cae0a7201cc0010b5d00de01f8001002319642d74001809e23642a285470d6600d401b8819122e00fc2a085450a8e013c0288537002200e400080d30c82019403786311106324c3028309001a09f4038849709ce029452940378a6e013c2a0851d1032245c41087bb007e15142a38051002200e41b28001006e034c320806500de18c402186050612003413e8071092e139c0528c370a3a0e2458083bb0106112c029869d09de1d8a021cc930086221a01bc6b30022014401f804f0a8214dc2a2864100ca01bc01c8631111a151c46480d3000214742ee881b103220944d88793122e1c8c5618c930c0a0c24006803704fa01c424b84e7014a218c44682f1063209c45c7818d0bb2300408682c681a7014401f804f0a6e00442a2864100ca01bc3188e010625000601c8365007e151429b80110c820144027806500de15042a3851d08fe18c40e68001006a177410f81951132226c43788830d6e0bbc136881b103226c4781831b15861dfc3c989e10f7a25641448503040a2fb439987170ef21d7c0fb80d31bad065632086b310421eec412872310461fa440d877f1e06)) (q (ReplayFast.packedGroup 6 0x13402484bb092d013601f84f301a200dc6a6801109ca00bc000804f11260c64034804c80930004008803f006e3534272802f00d205a2021c02f00662c442c685a6807f38d401b8011008600fc0008f45009e150401b8011016e27f43208b6500920dbc006827d00e2125c02580d7012d012e598802704b60f4a024cb6509ca1504000849b1a7e197c7ed861903ed00fe01b80111c6a00fc021ce4109d22e9201fc0110002013c05b803713fa190401f806b1c4a004401b8641000227f402780b7007e01ac021830f00920dbc2a3814d0096003403a830880d72cc4013825b0d35014634882330bf900fe02788d90a8e0004008803700920dbc034814d00860c3c028854100d6012c0068595007d01ae2a08001002200dc2a3804906de01a4021864116620f4c3d1849680d339147128f37001901464fe869104b60c24013800d1c4a05340254049802200dc0248e4109d22e9471a403f861e1acc40d88230efe1d5c01f8055021213bc7008e8a8097035c5fe40498092010c2a0804f0556126a024d0c30001010e00881c5006f010c01b8e410a260004024836f09223e9c7b8404980923dc401b40498002010c85c80370a2639040278011016e09e468d823f05ae00d432682791a360b5c01a846100920cfc16682110d39012627d848d07d6005412f8ada806f00dc278804915ca00c401980bd009e010c0008f45006e13c40248ae51bce0dcc13c8f59211a346c0be805105450126021849b00aa00045f88f45009e0122021c0431ee2012a026c0c9119d012e01b806909e22b94062804380d200dc00880431fbe193c3268358808700040348373009e004401b80b7009613ec28a8e41092201fc026804300d61bdc18b80d31f310136008800100de0ccc01a8de7009a027c1408a33017d01be0c88b07013d012e01b800100d2013c27884f315ca037c06c8de7009a01bc605804b062e034c467887f11860d0c42840d38d6e206448b82a4809742347ac81e104fe004400082e30436084c025406f8086015403740cd840a13e2064cd3102f22142034c43100d101fe19a86f680df236435b881b0efe00e2035c00109760f42021c14b09aa010a034c1cb006f000400880370a8a151c01a806b0c9e2e9c034806f06e63a6c69b8f2501ae009c12d818d07a501a60348037000e15142a3807f006902de2e0806480d300442a28547006e00d4000806b06e63a6c06b802704b601a45d3864f1e4a01d41e9406b806e1504000806b04fa34fc03890b909d6025e5b9805280d715142a38037006a01ac003807f801206fc7b8406b8a8a00dc2a3803500d21504000803700d61eaa034c00901c234dc140833305ca0d541fe4037800201a41b9836f006e151c2a2800d04163dc42a2854700020dcc1b7800d041639d413d804f1d363d14672807f0d0501a62a38545006a00dc034806f89f63dbc199820880d300dc24d800121721504027805180aa012606988d8806f38d4000803706de003402484fb1c8213ac7b7833305b1012601b800106de00340278541009201bc74d8c0b0022193c00085470a8a0a0c06c8ea7062a096c025c3d3092d012601b8e9b00020dbc0068ba709aa3c9400084d50022193c2a385450a82013c199828301b2079c753831518ee0604093825b03361a7416083d71a4d00de2a38545006e00d2021cedd0582032201bc431006d00e61968124806f1504000804f092633a424d84d500aa33dc07b80b70936015402783af0145004600885370002261c26680370092315201bc051002214dc2868d4d1eee01440088537130e0004286890d1a9a00dc2668043006a0034090857707ae004429b80510a1a243484f8001099a261c090830f0aee112c02788d9025237f427883f51a9a383402a8c0b1b9a033435a82c1103620843bf88090072187c2f68d6f049219cc0ff8ffa808709940084037805e1964071800d0b2a071a008c051000200dc1b980430096058c0ef827d00e20a6402f828f002203ec01880dd03c613cc034805309f6122c04b81b305ea005207dc0351dd6195c07d8e40802301440258010851f063430e41df800200dc021836f1eee014203fc29f02f60b0a025c043000200dc1b980510a8215142a3804b04fa01c401a865900fe39145b9805309de035c0138b8d031b086c10c8a7a80ff390427482cd1719012e71a8051000200dc1b783730086151c2a2804f0cb200342d5827b0c3a086c10c8d1903be3942021c07f009601440218299031a195c01a80dd1c15063602585ae80ff013c025828f00a1012e02885450a8e00d4272804f0a82012c037c16911b1012e027800100a215140218547006a19642728e4509d6209c3568dab11b2020c6e687070de21ad418b891880870144025806f00860bca037c04f000200dc025816306e601440c6909f03c6008446c807f00f601bc25d81f3a00a125a03fc0510002063484f804f00fd01be08586b31032245c4f088d31b9a01ba0f1d01920ed01fe46c807f00aa40146c440398b2a21dc01c888a831b012c000818d03c612ec04c84b283c706340278001006e0dbc028909b001a165401a81e90cb217f4302816907cd0636000803706e63894013836f00a2426c0068595006a01d47f541698d66206448b818d10ed058e0f980508097014401b800106de18c42a385451c6a196400680750b55) (q (ReplayFast.packedGroup 6 0xfc08c8121012e00c400084031c3e02bc30f864d01f622b2057c04f007e0464257896f012e00c40908403013202bc05a8001160e2b8c377812504fe1abc0b282a1023d0496000800d1daa0fdc37484f908ba2ae208cc1210002025c0278043007e111421e83a3086e2c1c57184f109f2019427d8dc501b2038416e82d50232146c211869d04c21abc0b28e5f1f290486000804f007e36f404b803100860ea432d84a51b0a0466021803f000200344988dc503e22b5409b41059c3a420a07bc279053d025e04b8043006a427c07b8641170903de0218035012e427c445803f008600d404b806f025e000409584f309f20fd428d81051d960c5c07b4097809e00fc0218035012e04644c5812917f50466000803f009e010c01a809f160e046404b861f06fe1d1c75d89748233013c01f8043006a027c65940fb91ae2d4c35988211012231c69990bc813f04bc09580cd12dd025e021803f0002025c01a404f809e027a07bc6b704e2032c40d40e382ce068a05bc8ab10e2305c421404f809e00fc05b865707f22b8c0b984f90d5a03847df40b7816e0cd40218034816f00fc027806f8dee32c437940698e5e1c2c388806901162dda027c04f11b101ae2c88816809f00040278ad680a7221418c80b6809f01ac000804f00a6019402186dd00de22a445c9009117e22f435b8583103620644118825142e32fc48b87e90e4621cc36a8d670da209e417683030c0a1824397801f0e161d443f180e3006a109c32680f70e6e14c418f819714c6023c15940f782762874666855c81c7037c19a82e480df01ac01b88d31d761adc40d881913c220843f9847512c6231c03788d509fe25fc6238d610daa32fc6b3827306062f3204bc3dd01be002c5cc40539166233446088e511be41542c186b300a623ec40d88211032147c291827504e625fc3f989171eaa359c3688303179218243978197063e18d4069406b80022b5c45d80e311aa00dc359881b12fe209439188230fd2206448b803f0c8e1bdc18b88c709fe33146b386d5149635ec3688a171dea0c0c3048427003e1c5c39789230f821d2c1a9806b012e1a9c2c4858b18ea2dda04bc8250e46206c3968cbf0bd601841108c3880d7025c113827514820d2a027c00100d6013c45f406b800203dc03540a598b219ba035c66b118e22b4052806b11a903de3358707000200fc379831701c602dc33583931a664032071c707007e273402190b481a71694156838d19f501ae35988211012188423a8583103227843f98963216e24844888197127201ac5d840978bbe23ea034c7370e12022c66c4043807e000404b801b01fe37cc32e823d128e1bbc03480d30b1a010c77686030d7a3fbc20b861d096613cc0108dc281af03fc56b4069807e00bc00080970036197407f8df3048201a401980d30086320c0fd40d38002025c00d865d007e03fc4a38b531c0903263c980bc818b221c71188c0817f09c405ec2f1177902de44288b105e21adc138881b103200743698793122e18243058bf50591025e04b809f80022b5a04bc03f0666025c01f809e814b232446f8d3311b9027e1998e6e812f193c37b407f94b601d615485a080df148c64f406b8a461c6447e87af06da35742a8820109f901a6004858f0b7a0d746e3403f807e38d2029c47514c6285c35b86b91036206441189b112fe27843f48ac3198a1b545f6855700c2101418187a8807f000401f84e515ad00fe2a28001007e193c029801b1e1a1be42df8241046e27142dd8af30792281a029c8d90a8222ec00080530a3a1acc456821f1036206441189e10fd23084469838f12fe231c7568d67198a1b546bd81f51a51014e000803f00a601a405b8a0f0c322b5c327833301c206944d182331a36119434e8453082e34da034c5410002147445688d91176231c44e84750d6e13fc38d8819104627843f48aeb1841015e4498ed9122a221a029c001023d00fe46b88d5007e000400d85410a8a03fc01b80570a3a014c2bf8069117611d453340699112221c530883e80a71974029888b1176218418c82711c5a11d43c487d30e7a0ab4610858113f1015e32e851d00ae171444580691b9a22ec18c847500d616042da88771fca062c177811880d70c643e886ab06fe1e3c4fb85ba80d3147432e819f1bf2137c6e6858100220dfc18c8e631385015e02988bb113a222c02b8877118e21847f282ef08aa309c40787a10bc61794625405788ea222c43b886106321d72029c5c7087100fe000803f1d71013e8048a12807f150445d88d5007e235a025cb2d112100fe01f80010d6620644f0851d115a2ec4610847510421fcc75d88d312c60e347d6403f807e2362024ce21111d00fe2a088bb02de00dc28e86b310322784610837f122e1974445827113b223ec156818b1ed500de00088ac802317243b940018002004401b85370dfa341201bc04b1c82004401b86410a2a2cc45d98d65007e00044fe806900920034535827d00e2014c09786f68093000400880370c82013c05b804b1c8214545988057009200d2034c04b006e13ec01f80691689015e23083f900ad01a60528010809b0f64279404b806e2434024803f002219040e68034809300dc2728f71007e004401b864109ca00bc00089fd1a9a13cc78d804904de125c02580d71eed012601b84e5005e00fc2798f1b0002) (ReplayFast.packedGroup 6 0x322029c03f0a6e1bcc000805318f211d435b881b015e00fc29b8b9909e60d3c27d8cfb188e358a027c04b006e00fc29b86ef0c8e03140248001006e012c01f85370de60c5c37786470d6e016c40d88910f262cb41788271020a324a025c037009200fc29b90bf009614ec03486ee8097012c01b8049217e00d4334806511ca30ec46e88e5000222c445f86b71032278448b88210fe601fc40d404b8092000401b804b06f600fc85f854f0dba00d4213806511661adc40d882110321fcc48b89e1009d019601f853700ca118c32686990d4208547bf857b09e213cc07a84a2809f230476d88df188e160c0578cfb071a01d452d87e3011a0a9c38c8635009d02be6b380af0da61b4418185070e5d02be304860b0e5d013e23a8cfb01a60e341548a5a809742fc1bd80350d6e42fc01f8537103620843f98a131d1a2c9c27d82ed1eb60e5c76a8df700961bd427980af09e2036416f8879086a0fc4513857b0aea05f48398148809700fc29b844108762c5c2bd857509b6030c05c829f1dc500de01b8223007d00de01b803f0092013c06f803501c203ec21e904309f61bf463f4037807e1bf401b8117006e00fc37e804b110e39cc460404b806e03a401f86fd0002224417886b70da6206c3c9889100960c6413881058bc60b1a074c037009203a401f854f0dfa000404b40e981d200fc29b856e81d3000402dc6070da61adc61d830505e2208440c8885006a3b6440489e102160294385805b0c4a10ac57d866e80b7093439b8627208100de01b805b11ba000445888bf007e1bf447280bd8d6620644f0891710421fcc40d8c3b00ff01fc052c60d07dd01fe6b384750e5e00ac67d86a7071a01fa02dc037007e1bf402d88bd11821acc057881a80b7016c052407580ea1052052c03f0dfa235a03acde10a5d016e03a80010d6e206c01f854f0dfa109c01b80a510421fcc61d82c511a6188402d8a7e814b22bc45986070c42244435988211012029201bc075007e1bf40008049006e22c447288bf1f721adc40d897f0cb600fc29b86f7062e209439180e91032245c23a84270062153c7ad8ed517ae054405e808901160414306850706d21ae45498712820b1adc412872304a6206448b8104806f22ec01f86fd1f7201d401f86fd11ae01240188f5b1daa00dc35b881b1426141c4bf8b27192e20943918819122e164423a865b007e14dc37b8317084e153c61d81058e1e1d8405e808d0112093467740bd94b627e41594075809200d403a803f0dfa2d4c05e84fb1efe2a4c11f827910f501d601f86fd00ea02f427d8f7f142e08fc13c887c817b037c65d803e80eb037c01f853704cd01a601a895108823e8c4b784f9098a2f6a02dc5830b3e0e341c784750e5a1e5c67d87750f7e0762024c03f0a6e012402d80bf000201a403a88b511ce230c470889308ea160c138873d0f2a39cc475864f0dea0c5c05e40bf9f0614ea03ac069007e14dc024805b00be02fc03a88e50c9e1bd457a8237020901d6000803f0a6e0124034805b00be02fc02981190a9e025c32786f5046e1a6c350860508d211c435984750b06206c4108819188e1fcc4f0827111060e2403a8a9a8233223446f864f1f561bd2082c9d10d3502fe0348001007e14dc024805b0a9e19ac04b40af8c0e00fc29b872d14263edc5b74069807e14dc02483330de5016e32e86ee809300fc37e804911ce23ac3038325007e012437e88eb00d2239a027c03f0a6e13cc0668569095d0126027803f0dfa016c02480bf015e041205fc98511220c643c980be815f181c62f8583130a00fc534904f07da13ec8214049807e14dc6f983170d6e206c3c980bf015e012205fc03f0a6e02fc44840af80862c9a02dc04f000200fc37e802f0a6e0ccc2f38191160e187c07d837f015e22c447288dd0d6a206c41089750efe20242c086a70b0a161c6b38d57150a21ec180805b142d02be01f86fd0a6e179c017804f0666064407d837f160e187c05788df0b0625d2057c03f0a6e00bc0278333032203ec1bf8119007e1bf429b85e7061a09e405741198d6e25cc53f40fb807e14dc434896e809f00fc37e804f11ce23ac3038325009e239c01f86fd11d601a6057827905b5013e0278001007e1bf42a78069012f031404b8c5f08ea03ec08bc8e5020b388c44740fb8d6620644f088210fe6202440d858300962d0c30386210cde258c62c4069807e1bf403488c1117e02bc746827910e501a6000803f0a9e1bf402780970a6e1acc40c8ebb08ea09dc134880c805711d447d85850b0e01a40158a9c815f00fc29b8a13164e13ec17682b4812f22c445788b30c0e1ad44888621104226ac3f98f8918b1013e01f86fd0a6e179c270404385e2222a01fc04f007e000400d80970ca21bbc2c68b1107c603fc0218c791b9202bc27984b301f61af42da40af8002013c07f8043007e006c04b8b110ca20f8c63c858d015e17142da84f301f737147f78bc70bf902be000804f007e006c04b80ff0cc1025e04b803f015e1bcc09581170002013c01f80af0036320437740b586ba0eaa057c04f0df2000407f80af0cf640d2057c04f0df231fa04bc097009e000407f8043066d025e02780010036010c01f829d0ded013e46c803f009e025c0828097009e0004057865707f2266c0898ff1129a036407082df001a2cc448f40af809e))))) (q (q (q (ReplayFast.packedGroup 6 0x40626d80130201045e0048e8882272e2428041058a0e1824368410188d2173c1f440fb8b8616da07bc32304d6025a07ac0f50d91012615c804881eb1b2c2e6870481d30254049828b0019038625681310229012e25e82bb009601dc64540d39c1e16e2067cbc317a6025473c40c9910e03d43c48833139d02c66918031171215d42be8101029102a669e89be810b133c62a406b8002236a002c00500920ae404d806b04f22a1449e86d505da2f5c1698a7a80d700147b7405381fe3dba024c0051ede03fc02188c71afa204c00b85bf00d6373c0b58c3f097a061400280850a3a3904024876f16ea221a024c51d0a42214c0248052810b30fc25e8d7d030a001402180850152214c0a085590fce1d543c48ddb14621b5402a889505da03da054c0051afa1c942ac814110910216462872501c101c64238a31111101ae002806b0b1e1abc13c8f6e80d7207c10e4005808616fc002897d00d612f406b406b800a16fc4be806b09ae026a035c5bf000a01ac03880ff057205742d180171b9e13ec5ba40498092423424d407180d6010c0028aed118e0434576804300e22314029885280e301c4422883f13ce09c4064883080e301c444380678a42019c4f3407184e21f6c5fc80c90f3901ae5b985bf0086001457682b9118e01ac462885309fe22dc0ae80171b9e01c4029406b8a3a278c0218aed16ce01ac424407184f21abc2c787df001901ae41c872310661f4c3c483230a3a13ec0a080cf06922fe4176827919fa2ccc3578f5b1c710016000800480cf20cc3c487d3019d001627d809b000a16fc24b84931fc201c400680458b1e034a002c043013601ac05888c709a6135c23f800510d6280c42988a7013e050400780a90ea6245c518889500923542002c5990a06141426984bd09ae11fc1428323008a21745f48899001e019c2a88525000a1e7c36f8c39049610ca002c00f02821d543c487b9015234ac1df8ba9165202141a8800480cf05043728f051066221c3aa8279207e02aa022c32313ce148441988390f121f4c39180cf1076210469586df18461cbc38587490e2224ac033827501162f8402240cf9642353a058c09b097a134c2df84fb0162002c2c78a0b06ae0a52058c4fb016216440c1802506ee165a058c7eb1aea057c108821915fa282a035c09b09a612f42df80b10d82033c14d8291042e205c0358d7500161faa067c09b01621b0440f8bd70b7e13ec04d80b10d82207c06782930d5d033e1508e9704f6126c5058357001902c604d84d3008616fc3638297051a033c0588ceb1a5a002c069c357141502c6058802512aa2d2a067ca35013502c63198419169634bc1ce8260813703fc56b80438b7e1bfc52680e90016163c04d804311b5026e37f85bf0c8e16d40d18241019e0df437a40438b7e1bfc36284cf149a03a4005858f141603fc63087c90dba0ce41d2835d0012026c069861f0c9600d407d80d1008602c2069c6dd021a282c1bf85b50316068c069839d1ea103a62df86ff149a1f2436284d9020a0eac735803301d104162df86ff0d8a133c07f85bf0dfe041432389470de216ec29e8241066d04167f080430b7e1f2437f8a4d0eb2318408280d1022616ec0d18033046a281c1be8b988227192432580350a722e62082c10d020a062c2dd861f11b602c605887931606222a086c32318d5041607a87870f26083444540fb8a7213d42b5813481eb2e3c7c382b281d3192473b40e1908a297c45c40d3907e221c76c87d8819f0e7450340c58b9a25f205fcc651b760b92023cdcd008e14744a98083168a13ec5738055018602fc4c780c4808f12f4067805503e500e625e8039092e126420f837700120d5c5c58099026212ba01cc4bd007214745f18953008e3a2403d835700460dda01cc0390efa25dc78b403980aa00e2067cdcd0186278c4198739018b37341ba40c38f3625dc3cf878913c62e8471540af815e385205fcdcd1c5502f625e896712a502be018813113ae2f8a04fc47f09ae31b45014097860208aa03fc5c70d8d01d606083fc80d31ab41b1406580021532001c0010005016e45688d91cc222ea029c0bb1129012e03c82bb09ae38fc0674049810201c454290791c7100b60cc87690ed61c34016847b0a3e0e2c25040418646353c01fc78913d100de25e8d0d18663c92015c0010a7e12a41214001800200fc015801b1d7a14dc1f1867b000200ac07f888a8057236401b803f0a6e01246db80370092010401f853715a6426c0258001082600aa027c61516921a6a015c8b31182237c448831904e200aa020c037009200fc29b8ad30082012e01f85370a7602fc01a812f0256012a020d09b007e14dc56980010081012e4dd896f09f213041d64049806e0124019804b00620cdc089404b87f2195c01f8537129a3e3427c8d651f390126024803680571adc40d8819003a1e4c48b89e10ede3004283802a809300fc37e909b170901062ee900b008209c402440418d6a20943918819122e206c3c9804b05e20c6417c8aef145e007416382c902ae0104086404ba016012644380bd111900de46c803f0a6e00dc0258049009e3874377404f809600fc29b8037009219a4000854f07be025a024c037009200fc29b804f0a76027c01a404f8096013c02d888e809f012c01b8049009e014c443805b84e20c644c2803f0a6e) (ReplayFast.packedGroup 6 0x5ce26b8d7e82c3134c1db415f99fe1aba0a9c529133d052e1d08fca8293133c096cc550eee14347bd4047897a024406285cd0f92011a092c4d70d95048e2eb801a8227131c4d48015177229cc2e283a10226158c0ed41178a0e11dc6ae41059ace0414385817501b718dc37140998a4e04442ac404580160112028c23900a100361bc80db0019001e003809881f326041e640f591de127a06ec705176d012e321804a815311d44d0404b806a194c4ff40198032048c0258a74807f00fc67c409f80021c12049c4d70d91021e0498bd680970aec2658d25009615c454040819c82124c24b8e9b06e623c203fc077190901f6269817280930124464407b802e173401184cf0dfe1b3401182bd05720202024cbcb11a100ae25e80c4802f00240118617002e174409380010eee231c5a9802b141a22ea015cb531d7601ec168889d015220b446f4017802e0ae47554017804600240248001005601f4269801680fb0004626407b91d2069c47640498046133c365402b8e0a2e7a00bc7050d99004625e80f48013008c00085c70022133c00480490389002601180750022134c00b84cf097a171c000802b02f201f4360800900f6236c0048017039e09740bc825f03e2390400080870c0a027c1aa807f0d5a04ac6e680dd186642cc24d851d00aa278c5a2883310721b3c39c87230512063206ec58f09e22fbc20080c99cf216ea04fce41013d021e00b81cf04be3904043809f804e027c2da87eb0b7239e41ae8bee813f2f5c6978de2810f005c0e7825f1c82097404384171c62302c704408786aa000404f807f8b6a1fac3448371010d01ee0e089e5030e00945a54009800205e400b8b530192073c58d8e3b030e009401080090d5a037403f400996a61fac2dc800906ae01ec547849a81bb00045b38d2f01af2a3c61740c98192098c019823903f20e72064c79916a6000412c82130292027e356807f82563c0a03ec5c700fe01f4382402b8022008c03a818b099e12f4000809f0056220204fc001013e1e247da88da813f09ac1588c8f013d01f60e981d102f2097c0c3404186462202015c83d10e6019c43a4011804601d42e380011a261b14008802b0082020438240418c96192408b402b8022008c2e386c51a2601d400080410e0a192473c80c902a600ac2dc80f90fd500ae015812d1f2a13ec2b6402b833a01f401584f91e863a2203ec0df00f9032600885c70d8a00043c180410e0a1a1406481bb0b620fa2064c5c700460044362800100821c1434281650d0e39e403a8d130b720324357802b001a3a241e38e648193171c01180110d8a0004382868502ca39e46898133025a15b427d8b4520f20de2020c0110046344c03a80850eee14346058fdf09ed004601187831a26171c36280750002035c0088125006a045c02085b50b66062c0ce81b90736003406e80c90a1a14e40c040c9801a0004362870502960f0c34e86050e863a9c5978d45021a0c1c64980c91129052e0068d71093104961cf85bb03760fa422f84610e09045e08b80348023035c01185c70d8a344c03a80010066067c0088e6d1bf21ab45eb815f0e0a2d9c12e81610672052c12383c70249057e04287770a1a302c74c40d78b8e008c0a980d70066067c0fc8df882a7344c03a80010071035e01185c71a2601d400080d70d5a163c5eb8117067a052c61983770a2634dc792414b8926126427d8c0b017e2d1208bcbd70b221ab468980dd005604cc0c2841d1cea08a206bc5b50b66067406b8031075603e677d811681af000401a8ea3085e03041d2800d0322401479c4081810a1ddc28690c880eb135c15e87828047008c15e801b00ea035a03ec03100562f5c55584ec80eb13743c1404182be272a011c0010102006c01180750b8e1f2456b4023804600040408877021a236c6e6807d11520104421407d9b9a21241808a151ab2241c39c88bf0f22221a03ac02300020204795402b801200c40a940238036171c00080491a260ae407c8bd70396008c217802b0486138c1e7839b1b9e0032011c0f90046052c27c4023803601242e3800100ea071c011807d0365052e07c801b0092171c52381b3038e000400d80f9148e06cc00581cb17ae344c02485c71b7a06540a584e2836733fc0d9800c83970ae400d8d130b8e2934024856109b215a400b8dcf001a13c40e3c00107e601d207cc2b90036344c2e38a4d0002020413e81c70ac215a407c84f2838f000400d80490b8e07163828a4c833709ec0cd41b3857223d203ac1b306b62ed403a41bf874e2d620d9c4410cca41c40178bd70acd069e453880311c506962a48dde8347002c00484c7073212bc25a81310955066e13e8e8501a5065e2c78566831b286c43a418598262f5a0afc4c70b8a0e8460f844702bd034e06985b2830701cc5fb4113822612ba036c06d001905b60d380a302da425a0c0c49315ca13d20bcc00b0b221faa0b9c6cb0d92172c382416f84f20ba20b4c2bd039e005c1e783db00d104ae17482e302560cf20b3c1ed1dcd05961cd836f07c1058e01a81a103d21954123415f896a0384257415180f2146424b414d8432060a08ac42f0229052e74285b31e3e090a0a4c5b500b2199209dc81912ee278437283291e2904de80f80348253035427b41259636073a090c4dd1735047e4468a31109504667ed8ea909ed)) (q (ReplayFast.packedGroup 6 0x2fba006cdf70062062409980df05d640a400640eb81be0b9463283f5091e03ac01341c5801600bc72081f1093636ec646407180e222e208fc11f117906ee0dd889883830bfc09f41b7918e06dc45d406780ce20f20ddc067108106e63e98611109106de0338848809717242c6804a8367163c2c88ddc819f132406783a10fae341c25a415599fe135403b8154836317241d084c9010d06be1398b68835b00bc095419b8b1a16cc60180b51051066603b8d9b02fe39a20cac36f092505de00186d0809f17f434d804f046609820aac36f0931052e01385171369039e260814a807701ac4838a17081e1e4c18e89dd01ce09b4600877f21621ccc3b2895902aa00ec0bb41939c820dac6328bdb12a504a61b78d7f0931041e7ac8ba709ed001e56389650262001a075c107020604a41fd8f74815703ac07780aa8323200424c415b91ae006c2e2815b032224a403f419191b603fc445810d13e220e439182f10ba5056e0db8cfe815b02b405e41159002125a05fc6ff19a502c604d86ae810b1abc042809b8b1e164479f407f8002056a034c58d0d5e33fc0cd83fb074e06c4034406d80da3dd202ecc0b017d00fe37786f10666152a015c88b065621da014c3b91115000e00188d9005200fc00188d916a600ac44e805d115a01fc37f88c70142050404d80b10a3a134c1e840b18056227400188d916a6231c0fe88db0e4a156436783230f4a278a04dc00311b22d4c02e88ad00fe1bfc463802b113a07f446d8067117501fe00188d916a600ac44e81fd11b602842e580290c0a2e7c03f88bb012b019c463407f8b9611a426c86a30d9a0724058405d8006236401481a68007000c0354039856e01fa001c6b10052000c015889d16a6025446384690d662094391881912ee20843f9805d00523aec302803910c204540ca809b064e0444371834b0c3e332a08ac029005622745a98095118e11a435988250e4620843f9805d1d7618141828d670daa22b427d80ed099a0d34124869d0c3e26f42ce851d06fe13c47ef83e0812b0174359881912ee355408a8d9d16560e440d9403983560174359881912ee20843f980291d760654191805d0d6620644bb8d55104a1c8c08a8b530cd600746a3870f03661dec08880948057000446d802900562364359881912ee00e419380cd912e1b8a01cc05d0002236c40c89771aaa00a475d88210fe6064401c849d022a06cc18286d50a0a1c544f140398002236c1da802920d600ae3028b53019a22ec014801b0326231c00088db00ba00e408a832300561b8c3cf863d1a8e24d20c9c7c90123049c3bb4039906600ae014801b0002033445d83b516a600ac00088db06461c843c4805d019a22ec014801b097a3aec43081931456260c159402b8056024401c40cd876a01740148ebb0712000446d8323019a20cc3908a2b10c201ec4638067007f00fc42440cd8002236c014801b13ce1b94463851d0eee14347a0409b80ba04540d98e5911a901764698029819a00a446c800910c22d4c02e864711b6026c0d68876819b2d4c02e8647158a236a04dcb530052001446c405d96a600a446c85bf0136017437f88c70002236c066884900ce22ec25e86cb0012001415f41219f3a3dd2066c02911b2026c5a9805d0dfe231c00088db064616fc03a812510c20aec43b80e5035a222c4f386e5117614740df8be320f23e74066409b805223645a9805d0dfe026a02ecb530052236402e81210136050e26b89c482432d4c01488d9028600a446c8b53050a002407bc2bf0f69017601488d900ba222c5a9818d01fd01765a9802911b2000446d832901ee231c02e81211091017601488d916a6010c43b82f7031a22b42df805d0f9222ea07bcb530052236407b8143800a21da014c06b064600a400e86b6805325a4014409584ae0d2a014c3230d6e00a441287231a8d00a608a80950e1e1d84385874113c60c8c4d286e30d6e206441289170e460664014822f044e0acc1a58143011214b20ccc6b7104a1c8c40c891710421eec4f1851d0646269404a88c70b3204545a9866b03662bfc088811d066222ec1a582b304ea09cc0cc890511390666385870f0ece1c243e181990fba06bc1df83510781025608a86b7103225dc48b81b9012a000446d832313ce2cac4f1801d0dc6269445d851d0366087c117803505660ea455d41b98d6e20644bb854f037201aa04ac1bb11760714424809500621adc40c897716a6070446d89e30a3a262c1d38188838b06ec45d810b0d6e209439188230fd220644bb811516a6361c0a0888b0382236c19189c1003a0d2c371822703650706323893283771adc40c897713ce01aa0dcc88b04e20ca446386b71032245c11889a50dca045429381b305f6222a08ac60911a903de07b82850a9e000407240f796a60b1400088db01ee22ec023802281ef153c757876f06522dac41987891b0203da049ca6d13e900fe358803f057a024a01fc86111b2234c08a8193057621dc0358323007d045646c809380362d4c6be8093024a1be483e409b8002006c04d80ff00463ba207bc00111b6212427d8ead09ae125c692805501ee21da043c4b5095e0254043811481d30e9c1d480e8836723543058922823714ac08d41a788fe006a0cac9d30c7632b20c8c63b12d906362678b9a830b01d40c0c57f003105e607b80550109) (ReplayFast.packedGroup 6 0x234c1a389db209500a646b8001001200a415d888b11b6010401988ba8083002444582710002236c0618da110c100ce4308da1109202f43cf402980020024014400d8dfe26444db818d0066003200cc0091116010400c80e4808302bc019c4fb00123dba00bc017108900862678a36802f002444582f1117206b46158b9716d5003625e84971a1a02b4057400980d6003400440158376226a004c0ff00c60c8c00b890710661c8400a80091dde21dc0ae8ecc802f1b740048063019900560008063002a002483d401580c6005c00a800901fe018c00184bd1d7602d406281a510f6379446d80410da20c4427d83ed181e13da00ac0ff097a002400a80b5034a015200ac063002d0026004800d80c6000a004c0150d7e16fc041800901fe018c0069079006600844c98065050e03fc00a86bf001a020c03180090b7e41e4019802113260194092807d008a035a010c0ff001201f400a8083004216fc3608059008a2a3c2494059801201f415f80ff00421b0400680630b7e1afc83c8033006a39e46fb8f9d02da2e640c886af06aa2d9c6848d2e806700cc02c86ad0b1e110a010c14301ed0056041807d001203fc031807f09a61714000808101ba41e4012802102ee005460e812909f6424203fc0010012023c04181ad00c601fc46d86e1106a2024042408f8002020c031807d01fe1c145cf866708623432042c8c70ae6235a041c0ff031a0004031850d0eee41e47ac90910c2e14d42c78357024e090a03ec0ff04f2021400480ff030209e400080050e0a00340c186af20f22e7c04d858f013a0482004c00900c701f407f403d90e217a40e0803d15be018c3a7808e80fb29f40418f9d00f9020e0418a7d0229020e3028b5f04f23c4a03eca7d010601f40c58b5f04f2064c2f785ed05ce086c229817306e2009c30e81870206252c32286790cfa19dc24b81a90d8e05a434b41738936124c0818172832729f403e80830316045608a891e831737dc2fa8fa8810701f41278083022b07ac0f2800d0aa6390401a843f18f642141708b5e810701f412780830d5a40ec6fb408396be3e74175407d80fa0b7453e8b5f1f3901f6000800d067a01f411e816f1a360fd4704407d94fa00340008eb3067a32ac04184f309ee0fec7d481150b1a01f4029c05310ed01f6006800100ca02bc25e807c810713ec7208d6513e605b203ec083057e01f208ac4d7022903ae2ca80ea82f33454095413f9586303438540ef9aee2c92030c1790e8a00f403080ef027d00f601e8bce82f31d3439b8be7045e0aca0adc6b9090e11e45c9413180ee3ca208cc1951fad045e34d85630d3903e64cb8fd68073135401c8f4481eb1adc40c89a1022e248a075c27f1f99032e31f869c818333fc07c40bf89f6417204cc119013102d62e68d9681330fec2c68d4d09362de41ab80f5006901a632c854a80bb208c3f4881912ee026202ac0530036017402a81ad159a02ba02ac01b1e2e20cc39c8a1709f6125c02a8c6680bb014c46d80b5035a01a44458acd050a125c249805506de37dc02e83170dca20cc39c8c66816b014c2e886c50e0a236c1808285008e0724041c1a31bee1744362870514fa020c55e8eb3067600d4723825d03d63e7c2e88e3b16fa073c34e83cb07ae2b8424c408380ba064c24b4069829e236a029c01b000205e446d4043818202d2011c023034e11fc07f888b0b1a072a011c043004611fc029800111b602fc261801b01fe26ec689888b00d201fc78380830002236c3c48b94817f008c23f805302b602fc26e82bb00361e0c23f800101fe222c00d804311b621847f28da10262324c3cd81d70c0a25dc07589f0817f11fc07f888b039611fc07f888b04e20004086801b02b6010c05f88db0316187c06587870f3a20c46d086e50a3a066c41d892f10b9066e2e381c70335062e138800111b627c441987891092353c45d415b91ae010e011847f00a6010c00d402b8bfa374434f4023804621dc000847f11b6006c07f858d11163734086803b0f0e20c415689090656187c0c58df8804711fc00088db01fe008c01540bf80a602fc23f8053000213640ad887700a6000426c81cd1116074c6ca884900021e2c46d41d38706222a0adc9a902b507461358ca6834b1be457481a50a9614220e6c47f01fd014e46384ff08fe014a0a7c03b172103f607e814e8127024c5ca40e38476038a0e5c0031925072600186d2838f24b47ae41c58a4201aa0d6c0011d86236a0c1c2790b8a171c07f86af048a026c1b386c3093100e600982b7030600e20c4c39f08c20fa20a2c3031af21b4a099c62d11f902be68680af15cd00be019802f00c9031e0a28dd5018d03865e98ac712ca170432480e08177210444c80bb113502f63c49046815f02bc05e413185e2203a02cc0330d5e364402c406780ce21ca083c131142103ae30f8bbb00fd00c668d80a2801b00bc06f800d0016071c0188279083a04cc27c83610d5d00c60e3800d0016037c0188189020e124a018c1c7035a03ac26b803103122fba018c1c7001a00c42748ae5093607140108d7e835b037c0e381ac81d703ac0e3c00d09020fec2c98bef1c820794603821b191903ae00080df01d614740d6c4f3031313ec0bb40eb800641d446c400d81be03ac2799077000237dc00681e5151606b2075c00d1bee04cc098836b01d6))) (q (q (ReplayFast.packedGroup 6 0x14740474015803a18fc000858d000a170c0358339008e010c56b86b7103225dc4f1851d0029010e05d85c30c7e163402181bf1a0601fc7388cff215a37747f484b3026a3dd427980b90ad603f2023c0bb0c7e011c598861500f2145424d8ceb0cc60d5c5e380fa808f02ec008863f0b1a17ec2fe82cb18a633fc04980fb1e7e067c0ea8bc6808b16340664011817618fc2c68b65018201140df83fb0b86038c4a5400580a6380400e8047000a014400840479c02011a025c0bb08d2136c15b801302d60fac210861a808f012c0084039817611a42e084db056e004c0808dcf008e0e6c01c90d7018d012e0028469003a170403580cb04be1adc40c897713c614747bf80cb04be18fc2c68b370bf600e41fa8dfb004d00e673c8e670069005e05d84690b8213340b28cff03321434027849702a2030c29c809b010a012c0ce8e7902e2097c1078116800b000456b80bb000a1adc40c8977122e0434003803900d601c44e788ba800f1adc40c8977000e008c00e802b1925001e05b8894800b02ec00e808700aa005c003805f00090076000801c819b0b2c0af40c9948e13ca062cb3501e9016e05d850d00b60fec1fa905b1c19007646d88d311163f0c4bd86b50ede2064412801d12ee1c8c6498ccf1a8e103c3ff401d863a0072061c0bb099a0462042c0bb02fe05ec28b8084815710cc39b813e80c70a1405d400f801e3174031409d814600fa03dc5331f19003e35d88230eae208438f80c9001e01ec05586d501da03c4502407b903225dc0a9800f018a030c387881912ee208438f807b11fa1b8c112809c81871adc41187570a56030a064c60f04a21b4c10181b4818b183422886d1081625aa061cbf312f101a60f28f7e807f150c09b400d88d2003201dcdb9007e3bd4034803a817f144c3098094816f40944f1404f8a1a02da015c6050006163431f85fd0bf6013c2e08dd91dca00aa05ec515009901462c6863f0bfa170423480bd0d3a01446e8405f8b86038456383a112ca06cc02f90ac817b11a42e086988177008400080ba81030364598808081773f1c46d40b790b615da05ac6b7103227844bb811b01e901961fd8064816702a4082404da15a0132057c13b0d6d013659d804c813b08b45d5406380c60272056c40d081e295a04ec4570ce50236295808d1225026646a88db19b6235a04bc4af09660e9c2428cc6812b0fd427b80818102037c72340938b8606742dd4091893630cc27b408f93c6022a041c347069204e4041408b90a6225451888c4810f026c070404991a2012440e408581f2009a041c13d0499020606c82cb135a3e7203fc591154d01f635685931f3d01ee317813280eb17ec0f7848880df25dc0548aff11f9019e04380e90965005600a87fb1c9101962c783a706c501562e0805480c719c4204867280bf067c064405b8a1a13c200bc4bb002d01662c7800b074e034a02bc1b711b5005e0aa801680ab06c40674053970a0082025c4cd0295009601286da808f17040c440458b1e39f2021c58d0b6500160028e068083001402b403d800a016a01dc00500dd00de0028f3080670014729402d800a0b0a014c0050e01008e00287028043001446c401b800a176a00cc17b2001005602185b28013002474a400d8b9e004c26d8d2280133a4c20f81311b36346c713400580d600a400c80210012222c1778319002a06ac00d80051b9a003445d88d71d8602544fa809314de212441988311072023404587d30f261c8c163815902ae137c44e802d0c52314200dc00111b60024445810d003612740028dcd0052008c78088710076025c3c3879d10620cc401e401b803600860028876803700244458319097a00146e6803b131a01aa00cc0010012222c002800d01ca003446d80230012222c002801910e200ec18e879d106202dc5b581ad0996074200cc01b00ea236c00480470031006e00480050052006c00088db002a02d46e68019097a030c02a8dc080330014014800d0012222c0d6814f00cd005600680010066001600280090023072c4454005800a006c0028011002a057400c8001001a06b401040198022134c00a80091116005c5af80bf0edd005e67f8b090732041c4ae4011802a00140008037002e004400c40178002236c00a800d002e0024445800111b6001400681ad002a278c4198789017606e408f402191b600240868020806f236c0048005001a0ae400c810d035a00867dd8044802b048c002c01511760014004800d1ede13ec56b8009006d00162bf8021000a044a010c023002a00344548161000a027a00ac021000a000446d800d0012061401481c5093a222c020858d1fc21abc5b58cff106620dc3c487e90166012c27d8a710e0a058400a404b87f62fbc04c404180121382008c00d002100ce0048ee8805300344634019803600340008018801b0034010c02311590036004888b0002236c2678029031a1bfc01086c50d9200cc15d810d001a01143c4883300822daa022c009111609c467a8b95175a30da019c0091e021b4c01486ff099e1b143028090805300a426780090066057409640338052014c03a84cf18aa143403d8c0b188a42ec02540298012052426780091116000446d802910261b2c18e80330dca010628e805e8067000446d802910260024445803311be20cc3c4902680670bc418e886104aa) (ReplayFast.packedGroup 6 0xfc3598819104620944d889770fd21c8c008807b0a66005401b81e50da201b427d8179009a410c4928f628023002442488c711b605045958145138200446aa8b3511bd004607780aa80170014040800b00223dfc01b81e500a9002e46d8031000a001c01f80bf0102013c02a90c50065001e000801f0036002400986b310362064412897f122e2784391800b109222ec4568475031e001c2838089007a336400c86d306061cbc3858c5b035e0e3446940198012212446d86cf0646020c46b4007915a1acc40d897f031e11d440c89770da21b5446d80ad040e26840ba80071892235a009c00b0d6a208c3f4881912ee006c4568005007e004c36986d105da13ec27f804d118e07ac299806d00323d8a009c0091092001446d80150646231c75686e30282235c336855c8017001400d80130086002c46d401b8002006c00fc6b7103225dc469802711b5006e00d801f0da21b4c27d82ed000a002401f8b5f14fa015c7ce809c8037000400d88d70046234a00dc01b0d6e20644bb88d300d6009e50f88d48037006c002401f803e234c00080239566236a00fc00311ae0014004803f0026014c05f8081009e009c172804b0a2a1cfa00dc03f00a602fc040804f004e028c05e400d8c72001a004c01f001a0024035801b0d6611d4369881b103225fc4bb89e10152325c05280228037006c45d400980120114456402382362cd4694400d801a235a00fc01b001200340008045117622b446d86b308ea20644bb8d6715fe235c30780c48037002426280050a66025c002800d00120054368800d001200040148533000a131401f84fb2086150c2bc8575028e104421a804f004e00d40ee82e31d461adc40c89770036422446d401b9ec600ac0754015800200fc3028b5300f6079401b806e8013002436880151d590026006800111b6001400a8009118e01440858ead002a22b4359881b1032208c412897f12ee245c3f4872314f2007a00ac00d0046001400a80010092002401f801b00b2009406f80510da61b4417684fb00c6126c8628c33025600bc2784025804a3904048405980922f7465780590a260dda011c009001a001401f806705da013c01186d516a613ec02883f501be13da028c6051e6a2d4a01dc03f0d5d0026004800d0d6e20644bb80011d7e236a004c009093a000446d88ad118e13fc359805d10362064411882512fe25dc48b87e90e46007e5df80a106461b8c030815a8013003404f8005007e01240048bdd195e007c20f860516a6013c028803b218a01be0bc806d8b2a01f2034c0b10175006600c80ba80c7362c05d406180c60182033c131017501966c180ba80b73f8405d405582de02ea012c0250175014e0de80ba80a30cfc05d4033806602ea027cd1b0175012e03c80ba809301dc05d4047853e02ea01fc279017500de18580ba805705f405d400d80020032011c0bb000a09e45148130803f02ec03b8a8f17b9003646d8047001a00fc01180bb000a00ac35a88250e46206448b897710421eec2a7866b000a13ec00880030da603cc4568507006e1664430889d13c623541818323103a1cbc00f870f0e16269431c87b30f8a18dc22d806f022204741ca8da70695011e0118045a15e02ea01fc023001a236c0028015006e015401f86d102ee1814028403f8d6e206400284fb0022000c3698977115a22ec46a8303011a02ca01cc0a915fe041201bc0bb000a00dc015c6d502ee0bb4040802b002100de00284fb1dde004605d827901020042015c06902dd008e02380bb000a008c03b86b3103225dc0158e95006e30cc278851d1e2d00ae05d84fb0a2a144c0bb802701020092011c8db004600340028015006200ac7644031915a01140018a2d0091005605d807709aa3d1424c85150a260dbc7d38026801b00e400688db01760014009800304f2066400a86d30d6620644bb89e1006222b446a889d11762bfc1818475070a0412018c5c30a6613140334015800a004c83184c502ee13ec82183ad1f95004e05d8279037a02047bf801189ee00fc1fa8030801b001401c800d11b6004475d810106fe234c7698974801b02ec2e782b7002605ac3fb8027002201ec0408015001900e601c804791b60104022c0050016010e2cd80ba801702ec359881912ee00140408279038605bc05189a3062e269c19e86e309f204bc30f800a807302ec15b800504f21f541768d1b017e072200ec0bb000a020401c80bb000a020413c801d02de028c4d189a7067a13e409785f7001717e41fd85f1001601d2020cead02ed00e60f681670b2a346c3098600803b02ec00282ed1a3600143098a8901290056287853507e213d2008c0bb0b861fdc01c8b310095002e03680ba8013002405d400788ea02d2002c88b0396014c05d8001000a005435a881b000e00740088043008a181459886d30672043417685110c2a206448b87930016022c01680af16aa1474064400b81762cc4288901f19c216340a3807302120344023800b07f605344a5836309e20a8c0eb837f0a3a09a41678040808f2cc406a80350c7e0eac80881a102c61a3c2dd40458086007400a80050c7e16342fd85fd18a6038c2de40438176007400280070c7e16340218ce100ca057a021c0bb008a0072008c001004600ac70240078176005435a8819122e25dc00e80010022001c286805b208a)) (q (ReplayFast.packedGroup 3 0x1c2c38787c310461d5c40c897710421eec33580e711b6212443088d5113a0ef424180a7140a043c1a080da801f00740058040801b0074001800700161b4c0bb80f309f6001475688ad11b6003c18188d51176003440e400f8b8614cc8218543032e39e403f8f608017001401f8007003a000c004800b0da60bb40168069008d002e0038005001e005c005400f800e0014005800700be3adc46d400b807e00ec034805b0b1e3e7401240078002007c46d88d30016001c0048849002622ec359881912ee26c441187e9104a1c8c008854f0d6620644bb8cd1104a1c8c410880910c2235c4ed82551876003a009c00b000a) (q (ReplayFast.packedGroup 1 0x12001c009003a002c45688db00061b4c18186b3103225dc46a80391175002600e80030012001c00586b302ee1b4c007854f115a141c079800d0606) (ReplayFast.packedGroup 0 0x108001000a000c35a881912ee0262002c00700ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455914 : (runProg 6 (evenMask 217) (s2455914,get4 s2455914 0) p2455914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h50 h52 h58 h59 h61 h62 h64 h91 h105 h114 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u109 := (R (R (R Z4133 u45 45) u50 50) u114 114)
  have good : Claims4 f s2455914 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),(R u6 Z1912 6),(R Z2751 u125 125)⟩,⟨⟨(R Z473 u66 66),Z4062,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1261 121),Z2124,Z2891⟩,⟨(R u70 Z674 70),(R u62 (R u32 Z1494 32) 62),Z2342,(R (R Z3312 u96 96) u126 126)⟩,⟨(R Z892 u66 66),Z1748,Z2488,Z3566⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R u70 Z1950 70),Z2807⟩,⟨⟨Z527,Z4108,Z527,Z527⟩,(R Z1319 u122 122),(R (R Z2191 u44 44) u59 59),Z2910⟩,⟨(R u71 Z714 71),(R u32 (R u27 Z1540 27) 32),Z2388,Z3337⟩,⟨Z937,Z1780,(R (R Z2618 u52 52) u59 59),Z3617⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4020,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2834⟩,⟨⟨Z570,Z4128,Z570,Z570⟩,(R (R Z1423 u91 91) u96 96),Z2254,Z3097⟩,⟨(R u32 Z758 32),(R u32 Z1590 32),(R u109 Z2420 109),Z3390⟩,⟨Z988,(R (R Z1825 u44 44) u52 52),Z2679,Z3670⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4041 u50 50) u114 114),(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1210 u72 72) u96 96),Z2043,Z2854⟩,⟨⟨(R u109 Z625 109),Z4155,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1471,Z2270,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z824 65),(R u65 Z1685 65),Z2467,Z3470⟩,⟨Z1035,Z1846,Z2704,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R u6 Z1921 6),(R u62 Z2761 62)⟩,⟨⟨(R u27 Z484 27),Z4082,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z2895⟩,⟨Z682,(R u62 Z1500 62),(R u62 Z2348 62),Z3317⟩,⟨(R (R Z897 u66 66) u114 114),Z1754,(R u57 Z2505 57),Z3575⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3868,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u7 Z1965 7),Z2811⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4113,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u27 Z1336 27),Z2201,(R u57 Z2928 57)⟩,⟨(R u71 Z723 71),(R u27 Z1547 27),Z2399,Z3353⟩,⟨(R (R Z950 u67 67) u91 91),Z1789,Z2623,Z3632⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4025 u50 50) u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z2005,Z2838⟩,⟨⟨Z576,Z4141,Z576,Z576⟩,(R Z1451 u61 61),Z2258,(R (R Z3101 u122 122) u123 123)⟩,⟨(R (R Z786 u72 72) u96 96),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2425,Z3415⟩,⟨Z994,Z1830,Z2683,Z3708⟩⟩,⟨⟨⟨Z450,Z4045,Z450,Z450⟩,Z1216,Z2054,Z2858⟩,⟨⟨(R u6 Z644 6),Z4161,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),(R u109 Z2304 109),Z3246⟩,⟨(R u65 Z832 65),Z1698,Z2473,Z3500⟩,⟨Z1043,Z1850,(R Z2722 u61 61),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3837,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),(R u70 Z1935 70),(R Z2776 u50 50)⟩,⟨⟨Z501,Z4086,Z501,Z501⟩,Z1300,Z2161,Z2900⟩,⟨(R u7 Z694 7),(R (R Z1530 u96 96) u126 126),(R u109 Z2359 109),Z3321⟩,⟨Z905,(R Z1768 u3 3),(R u121 Z2529 121),Z3589⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u7 Z1977 7),Z2817⟩,⟨⟨Z559,Z4118,Z559,Z559⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2218 u105 105),Z3052⟩,⟨(R u71 Z730 71),(R u27 Z1553 27),(R Z2408 u45 45),Z3376⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1797 u67 67),Z2639,Z3642⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4029,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,Z2023,Z2843⟩,⟨⟨Z580,Z4146,Z580,Z580⟩,Z1455,Z2262,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z792,(R u1 Z1644 1),Z2437,Z3425⟩,⟨Z1001,Z1835,Z2693,Z3718⟩⟩,⟨⟨⟨Z457,Z4052,Z457,Z457⟩,(R u57 (R u27 Z1229 27) 57),(R Z2062 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨(R u6 Z651 6),(R u62 (R u32 Z1485 32) 62),(R (R u109 (R Z2323 u105 105) 109) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨Z840,Z1724,Z2477,Z3517⟩,⟨(R Z1053 u69 69),(R u109 Z1880 109),Z2736,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3858,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R u70 Z1944 70),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4103,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1309,(R (R Z2167 u105 105) u122 122),Z2906⟩,⟨(R u7 Z701 7),(R u32 (R u27 Z1535 27) 32),Z2368,Z3328⟩,⟨(R Z921 u3 3),Z1774,Z2594,Z3613⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u71 Z1993 71),Z2821⟩,⟨⟨Z566,Z4124,Z566,Z566⟩,Z1416,Z2250,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u32 Z745 32),(R (R Z1582 u91 91) u96 96),(R u109 Z2412 109),Z3384⟩,⟨Z982,Z1803,(R Z2644 u123 123),Z3654⟩⟩,⟨⟨⟨Z425,Z4036,Z425,Z425⟩,Z1190,(R Z2034 u8 8),Z2847⟩,⟨⟨(R u109 Z616 109),(R (R Z4150 u50 50) u114 114),(R u109 Z616 109),(R u109 Z616 109)⟩,Z1462,Z2266,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u1 Z806 1),(R u65 Z1673 65),(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨(R Z1025 u5 5),Z1839,(R Z2697 u114 114),Z3724⟩⟩,⟨⟨⟨Z466,Z4057,Z466,Z466⟩,(R u121 Z1249 121),(R u57 Z2074 57),Z2887⟩,⟨(R u70 Z667 70),(R u62 Z1490 62),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3295⟩,⟨Z872,(R (R Z1743 u66 66) u114 114),Z2484,Z3524⟩,⟨(R u6 Z1065 6),(R u109 Z1892 109),Z2745,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨Z474,Z4078,Z474,Z474⟩,(R Z1263 u91 91),Z2135,Z2892⟩,⟨(R u70 Z676 70),(R u62 (R u32 Z1496 32) 62),(R u62 Z2343 62),(R (R Z3313 u96 96) u126 126)⟩,⟨(R (R Z894 u66 66) u114 114),Z1749,(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u70 Z1951 70),Z2808⟩,⟨⟨Z528,Z4109,Z528,Z528⟩,(R Z1320 u122 122),(R (R Z2193 u44 44) u59 59),Z2911⟩,⟨(R u71 Z717 71),(R u32 (R u27 Z1541 27) 32),Z2389,Z3339⟩,⟨(R (R Z945 u67 67) u91 91),Z1783,(R (R Z2619 u52 52) u59 59),Z3618⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4021,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2835⟩,⟨⟨Z572,Z4129,Z572,Z572⟩,(R (R Z1426 u91 91) u96 96),Z2255,Z3098⟩,⟨(R Z761 u8 8),(R u32 Z1595 32),(R u109 Z2421 109),Z3405⟩,⟨Z990,Z1826,Z2680,Z3690⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4042,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1213 u72 72) u96 96),Z2045,Z2855⟩,⟨⟨(R Z627 u69 69),Z4157,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),Z2271,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R Z1687 u105 105),Z2469,Z3472⟩,⟨Z1037,Z1847,Z2707,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),(R u6 Z1923 6),(R u62 Z2762 62)⟩,⟨⟨(R u27 Z490 27),(R (R Z4083 u50 50) u114 114),(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1295 u28 28) u58 58),Z2154,Z2896⟩,⟨Z686,Z1512,(R Z2351 u45 45),Z3318⟩,⟨Z898,Z1757,(R u57 Z2506 57),Z3577⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3875,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2812⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4115,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u27 Z1339 27),Z2203,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u71 Z726 71),Z1549,Z2401,Z3372⟩,⟨Z951,(R Z1794 u67 67),Z2624,Z3633⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4026,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1168 32),Z2011,Z2839⟩,⟨⟨Z577,Z4142,Z577,Z577⟩,(R Z1452 u61 61),Z2259,(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R Z789 u72 72) u96 96),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2427,Z3417⟩,⟨Z995,Z1832,Z2690,Z3710⟩⟩,⟨⟨⟨Z451,Z4047,Z451,Z451⟩,(R u57 (R u27 Z1220 27) 57),(R Z2059 u72 72),Z2859⟩,⟨⟨(R u6 Z647 6),Z4162,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),(R u109 Z2306 109),Z3247⟩,⟨(R u65 Z834 65),Z1704,Z2474,Z3505⟩,⟨Z1045,Z1851,(R Z2726 u61 61),Z3763⟩⟩⟩,⟨⟨⟨⟨Z187,Z3839,Z187,Z187⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z2782⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,Z1301,(R (R Z2164 u105 105) u122 122),Z2902⟩,⟨(R u7 Z695 7),(R (R Z1531 u96 96) u126 126),(R u109 Z2360 109),Z3323⟩,⟨(R u27 Z907 27),(R Z1769 u3 3),(R u121 Z2531 121),Z3591⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u7 Z1978 7),Z2818⟩,⟨⟨Z562,Z4119,Z562,Z562⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z732 71),Z1575,(R u109 Z2409 109),Z3378⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1798 u67 67),(R Z2641 u123 123),Z3645⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4031,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1178 32),Z2025,Z2844⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R (R Z4147 u50 50) u114 114),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1456,Z2263,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u1 Z795 1),(R u1 Z1647 1),Z2439,Z3432⟩,⟨Z1002,Z1836,(R Z2694 u114 114),Z3719⟩⟩,⟨⟨⟨Z459,Z4053,Z459,Z459⟩,(R u57 (R u27 Z1231 27) 57),(R Z2063 u72 72),(R (R Z2884 u52 52) u64 64)⟩,⟨(R u6 Z653 6),Z1486,(R (R u109 (R Z2325 u105 105) 109) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z847,Z1730,Z2481,Z3519⟩,⟨(R Z1055 u69 69),(R u109 Z1883 109),Z2738,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3859,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R u70 Z1946 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4105,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1312,(R (R Z2168 u105 105) u122 122),Z2907⟩,⟨(R u7 Z703 7),(R u32 Z1537 32),(R Z2381 u126 126),Z3331⟩,⟨Z925,Z1775,Z2607,Z3614⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2823⟩,⟨⟨Z567,(R (R Z4125 u50 50) u114 114),Z567,Z567⟩,Z1417,Z2251,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u32 Z749 32),(R (R Z1583 u91 91) u96 96),Z2414,Z3385⟩,⟨Z985,(R (R Z1820 u44 44) u52 52),(R Z2645 u123 123),Z3656⟩⟩,⟨⟨⟨Z431,Z4037,Z431,Z431⟩,Z1193,(R Z2035 u8 8),Z2849⟩,⟨⟨Z618,(R (R Z4152 u50 50) u114 114),Z618,Z618⟩,Z1465,Z2267,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z809 1),(R u65 Z1676 65),(R (R Z2460 u44 44) u64 64),Z3441⟩,⟨(R Z1027 u5 5),Z1840,(R Z2699 u114 114),Z3746⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4058,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1251 121),(R u57 Z2078 57),Z2888⟩,⟨(R u70 Z668 70),(R u62 Z1491 62),Z2329,Z3296⟩,⟨Z873,(R (R Z1744 u66 66) u114 114),Z2485,Z3546⟩,⟨(R u6 Z1067 6),(R u109 Z1895 109),(R Z2747 u125 125),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3827,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1076 6),(R u6 Z1918 6),Z2753⟩,⟨⟨(R u27 Z477 27),Z4079,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1269,(R (R Z2138 u44 44) u58 58),Z2893⟩,⟨(R u70 Z677 70),(R u62 (R u32 Z1497 32) 62),(R u62 Z2345 62),(R (R Z3314 u96 96) u126 126)⟩,⟨(R (R Z895 u66 66) u114 114),Z1751,(R u57 Z2502 57),Z3572⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),Z1952,Z2809⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4110,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1321 u122 122),(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨(R u71 Z720 71),(R u32 Z1543 32),Z2390,Z3341⟩,⟨(R (R Z948 u67 67) u91 91),Z1784,(R Z2620 u59 59),Z3619⟩⟩,⟨⟨⟨Z391,Z4022,Z391,Z391⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2836⟩,⟨⟨Z574,Z4131,Z574,Z574⟩,Z1428,Z2256,(R (R Z3099 u122 122) u123 123)⟩,⟨Z772,(R u32 Z1601 32),(R u109 Z2422 109),Z3412⟩,⟨Z992,Z1828,Z2681,Z3696⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4043,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1214 u72 72) u96 96),Z2049,Z2856⟩,⟨⟨(R u6 Z635 6),Z4158,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),Z2272,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),Z1693,Z2471,Z3495⟩,⟨Z1039,Z1848,Z2713,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3833,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),(R u6 Z1924 6),(R u62 Z2767 62)⟩,⟨⟨(R u27 Z493 27),Z4084,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1296,Z2156,Z2897⟩,⟨(R u7 Z688 7),Z1513,(R u109 Z2356 109),Z3319⟩,⟨(R u27 Z900 27),Z1760,(R u121 Z2525 121),Z3578⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1127 7),(R u7 Z1968 7),Z2814⟩,⟨⟨Z556,(R (R Z4116 u50 50) u114 114),Z556,Z556⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2214,(R u121 Z2943 121)⟩,⟨(R u71 Z727 71),Z1550,(R Z2404 u45 45),Z3373⟩,⟨Z952,(R Z1795 u67 67),Z2626,Z3635⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1172 32),Z2016,Z2840⟩,⟨⟨Z578,Z4143,Z578,Z578⟩,(R Z1453 u61 61),Z2260,(R Z3104 u122 122)⟩,⟨(R (R Z790 u72 72) u96 96),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2433,Z3422⟩,⟨Z998,Z1833,Z2691,Z3713⟩⟩,⟨⟨⟨Z453,Z4049,Z453,Z453⟩,(R u57 Z1223 57),(R Z2060 u72 72),Z2862⟩,⟨⟨(R u6 Z648 6),Z4164,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R u109 Z2311 109),Z3257⟩,⟨(R u65 Z835 65),(R (R Z1716 u2 2) u50 50),Z2475,Z3508⟩,⟨Z1048,Z1852,Z2729,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3841,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),(R u70 Z1940 70),Z2783⟩,⟨⟨Z507,Z4089,Z507,Z507⟩,Z1303,(R Z2165 u105 105),Z2903⟩,⟨(R u7 Z697 7),(R (R Z1533 u96 96) u126 126),(R u109 Z2362 109),Z3324⟩,⟨(R u27 Z913 27),(R Z1772 u3 3),(R u121 Z2532 121),Z3593⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3884,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2819⟩,⟨⟨Z563,Z4120,Z563,Z563⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z735,Z1576,(R u109 Z2410 109),Z3380⟩,⟨(R (R Z977 u28 28) u52 52),Z1799,(R Z2642 u123 123),Z3651⟩⟩,⟨⟨⟨Z421,Z4032,Z421,Z421⟩,(R u32 Z1181 32),Z2028,Z2845⟩,⟨⟨(R u109 Z610 109),(R (R Z4148 u50 50) u114 114),(R u109 Z610 109),(R u109 Z610 109)⟩,Z1457,Z2264,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u1 Z798 1),(R u1 Z1656 1),Z2450,Z3434⟩,⟨Z1003,Z1837,(R Z2695 u114 114),Z3721⟩⟩,⟨⟨⟨Z460,Z4055,Z460,Z460⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2067 57),(R (R Z2885 u52 52) u64 64)⟩,⟨(R u70 Z661 70),Z1487,(R (R u109 Z2326 109) u125 125),(R Z3261 u125 125)⟩,⟨Z856,(R Z1741 u66 66),Z2482,Z3521⟩,⟨Z1057,(R u109 Z1886 109),Z2739,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1947 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z4106 u50 50) u114 114),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1317 u122 122),Z2170,Z2908⟩,⟨(R u7 Z704 7),(R u32 Z1538 32),Z2382,Z3333⟩,⟨Z928,Z1777,(R (R Z2615 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4016,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2824⟩,⟨⟨Z568,Z4126,Z568,Z568⟩,Z1421,Z2252,Z3095⟩,⟨(R u32 Z751 32),(R (R Z1585 u91 91) u96 96),Z2418,Z3386⟩,⟨Z986,(R (R Z1823 u44 44) u52 52),(R Z2646 u123 123),Z3663⟩⟩,⟨⟨⟨Z437,Z4038,Z437,Z437⟩,Z1196,Z2040,Z2850⟩,⟨⟨(R u109 Z619 109),Z4153,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1466,Z2268,Z3211⟩,⟨(R u1 Z811 1),(R u65 Z1679 65),(R (R Z2461 u44 44) u64 64),Z3445⟩,⟨Z1032,Z1841,Z2700,Z3750⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4059,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1252 121),(R u57 Z2080 57),Z2889⟩,⟨(R u70 Z670 70),(R u32 Z1492 32),Z2340,Z3298⟩,⟨Z876,(R (R Z1745 u66 66) u114 114),Z2486,Z3563⟩,⟨(R u6 Z1069 6),(R Z1901 u69 69),(R Z2748 u125 125),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R u6 Z1920 6),(R u62 Z2755 62)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z2894⟩,⟨(R u70 Z679 70),(R u62 Z1499 62),(R u62 Z2346 62),(R (R Z3316 u96 96) u126 126)⟩,⟨(R (R Z896 u66 66) u114 114),Z1752,(R u57 Z2503 57),Z3574⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3866,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1120 7),Z1958,Z2810⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4112,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u27 Z1334 27),(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨(R u71 Z721 71),(R u32 Z1544 32),Z2392,Z3352⟩,⟨(R (R Z949 u67 67) u91 91),Z1786,Z2621,Z3620⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4024,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u71 Z2004 71),Z2837⟩,⟨⟨Z575,(R (R Z4140 u50 50) u114 114),Z575,Z575⟩,(R Z1450 u61 61),Z2257,(R (R Z3100 u122 122) u123 123)⟩,⟨Z778,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u109 Z2424 109),Z3413⟩,⟨Z993,Z1829,Z2682,Z3707⟩⟩,⟨⟨⟨(R Z447 u2 2),Z4044,(R Z447 u2 2),(R Z447 u2 2)⟩,(R (R Z1215 u72 72) u96 96),Z2051,Z2857⟩,⟨⟨(R u6 Z642 6),Z4159,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),Z2274,Z3245⟩,⟨(R u65 Z830 65),Z1695,Z2472,Z3498⟩,⟨Z1041,Z1849,(R Z2721 u61 61),Z3760⟩⟩⟩,⟨⟨⟨⟨Z161,Z3835,Z161,Z161⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R u62 Z2768 62)⟩,⟨⟨(R Z496 u3 3),Z4085,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1298,Z2158,Z2898⟩,⟨(R u7 Z691 7),(R (R Z1529 u96 96) u126 126),(R u109 Z2357 109),Z3320⟩,⟨Z902,Z1763,(R u121 Z2528 121),Z3579⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u7 Z1976 7),Z2815⟩,⟨⟨Z557,Z4117,Z557,Z557⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2217 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z729 71),(R u27 Z1552 27),(R Z2406 u45 45),Z3375⟩,⟨Z957,(R Z1796 u67 67),Z2630,Z3641⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4028,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1174 32),Z2022,Z2841⟩,⟨⟨Z579,Z4144,Z579,Z579⟩,(R Z1454 u61 61),Z2261,(R u62 Z3178 62)⟩,⟨(R (R Z791 u72 72) u96 96),Z1640,Z2435,Z3424⟩,⟨Z1000,Z1834,Z2692,Z3716⟩⟩,⟨⟨⟨Z454,Z4051,Z454,Z454⟩,(R u57 Z1226 57),(R Z2061 u72 72),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4166,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1482 32),(R u109 Z2317 109),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z837 65),Z1721,Z2476,Z3512⟩,⟨(R Z1051 u69 69),(R (R Z1874 u5 5) u45 45),Z2730,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3854,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z513,Z4102,Z513,Z513⟩,Z1307,(R (R Z2166 u105 105) u122 122),Z2904⟩,⟨(R u7 Z700 7),Z1534,Z2366,Z3327⟩,⟨(R u27 Z916 27),Z1773,(R Z2537 u114 114),Z3596⟩⟩,⟨⟨⟨Z368,Z3885,Z368,Z368⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2820⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,Z1415,(R (R Z2222 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z739,(R (R Z1581 u91 91) u96 96),(R u109 Z2411 109),Z3382⟩,⟨Z981,Z1800,Z2643,Z3652⟩⟩,⟨⟨⟨Z424,Z4034,Z424,Z424⟩,(R Z1186 u8 8),(R Z2033 u8 8),Z2846⟩,⟨⟨(R u109 Z613 109),(R (R Z4149 u50 50) u114 114),(R u109 Z613 109),(R u109 Z613 109)⟩,Z1460,Z2265,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨Z1004,Z1838,(R Z2696 u114 114),Z3722⟩⟩,⟨⟨⟨Z463,(R (R Z4056 u50 50) u114 114),Z463,Z463⟩,(R u57 Z1234 57),(R u57 Z2072 57),Z2886⟩,⟨(R u70 Z664 70),(R u62 Z1488 62),(R (R u109 (R Z2327 u105 105) 109) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z868 u2 2) u50 50),(R (R Z1742 u66 66) u114 114),Z2483,Z3522⟩,⟨(R u6 Z1063 6),(R u109 Z1889 109),Z2742,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3861,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,(R u70 Z1949 70),Z2806⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4107,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1318 u122 122),Z2185,Z2909⟩,⟨(R u7 Z706 7),(R u32 (R u27 Z1539 27) 32),Z2387,Z3335⟩,⟨Z931,Z1778,(R (R Z2616 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4018,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2833⟩,⟨⟨Z569,Z4127,Z569,Z569⟩,(R (R Z1422 u91 91) u96 96),Z2253,Z3096⟩,⟨(R u32 Z755 32),(R Z1586 u91 91),(R u109 Z2419 109),Z3388⟩,⟨Z987,(R (R Z1824 u44 44) u52 52),Z2678,Z3665⟩⟩,⟨⟨⟨Z440,Z4040,Z440,Z440⟩,Z1202,Z2042,Z2853⟩,⟨⟨(R u109 Z622 109),Z4154,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1468,Z2269,Z3231⟩,⟨(R u65 Z821 65),(R u65 Z1682 65),Z2466,Z3446⟩,⟨Z1034,Z1842,Z2701,Z3754⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4060,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1260 121),Z2117,Z2890⟩,⟨(R u70 Z673 70),(R u32 Z1493 32),(R u62 Z2341 62),Z3307⟩,⟨Z882,Z1746,Z2487,Z3564⟩,⟨(R u6 Z1071 6),Z1905,(R Z2750 u125 125),Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455914 ok2455914)
