import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 16644571256) (lf 55528894341157) (lf 55528894341157)) (lf 5570601027) (lf 123710025195727)) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 129207314784459) (lf 125909249589412)) (node (node (lf 204823) (lf 1089608) (lf 204823) (lf 204823)) (lf 4228325427) (lf 6107586579) (lf 15570960560)) (node (node (lf 2214846491) (lf 15033171985) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 120410684874907) (lf 3514795))) (node (node (node (lf 73733) (lf 3391811) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 138552693194836) (lf 3154452519) (lf 3154452519)) (lf 46734412128323) (lf 1585320401457348640)) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 630853) (lf 7181459531)) (node (node (lf 119307817394325) (lf 17046741118) (lf 119307817394325) (lf 119307817394325)) (lf 8120639541) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 14966579355) (lf 10201137176) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 53332555767885) (lf 3293455))) (node (node (node (lf 1630343) (lf 3359055) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 139653278580836) (lf 58827831877675) (lf 58827831877675)) (lf 1026937276964839556) (lf 1013431976714698912)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 7449731147) (lf 8389484621)) (node (node (lf 102814874558611) (lf 14227767303) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 188022797254678) (lf 2072796)) (node (node (lf 123705863938201) (lf 15301640232) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 139103053766861) (lf 3244315))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (lf 837765199746654370) (lf 12101424440460528091144) (lf 15772442819)) (node (node (lf 99516339626131) (lf 1089543) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 53331750395977) (lf 16040943823)) (node (node (lf 6241394717) (lf 10200743953) (lf 6241394717) (lf 6241394717)) (lf 105015911276715) (lf 52232909905947) (lf 140204243271902)) (node (node (lf 11208532131) (lf 12886425658) (lf 11208532131) (lf 11208532131)) (lf 106115691389105) (lf 6510338139) (lf 3506473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 14630469704) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 1695919) (lf 3408231) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 129207314768067) (lf 6644359207)) (node (node (lf 83573018345606) (lf 14630821978) (lf 83573018345606) (lf 83573018345606)) (lf 4228276263) (lf 14698569923) (lf 203416228479026)) (node (node (lf 2080595991) (lf 15704342545) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 990912328639266970) (lf 3211529))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 11208507526) (lf 128657491050586) (lf 11208507526) (lf 11208507526)) (lf 55531042054213) (lf 123710025212113)) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 14832738507) (lf 131407411962059)) (node (node (lf 7969822186296669536392) (lf 10200743943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 119311307415701) (lf 136905775456473)) (node (node (lf 8191210140627843104918) (lf 125354526933016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 68725987057693) (lf 3178773))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702001000833058) (lf 138555109113976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5302198343) (lf 827491)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 417827) (lf 100949364644900102929465414) (lf 1639368545190641708)) (node (node (lf 120407194820755) (lf 15033171975) (lf 120407194820755) (lf 120407194820755)) (lf 94902964506261946789871642) (lf 136904298930389) (lf 16980345020)) (node (node (lf 8264866511433774596240) (lf 17046683688) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 123709890928797) (lf 3277089))) (node (node (node (lf 918828892453732484) (lf 3277149) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 1663051) (lf 6778806341)) (node (node (lf 117108525703317) (lf 1187973) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 15101206735) (lf 140203773485263)) (node (node (lf 10805813403) (lf 12080021521) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 12765570287955624935450) (lf 1148553160883421374)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 106115557171361) (lf 8523620447) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 16643981384) (lf 810742502000967812) (lf 810742502000967812)) (lf 13624713411) (lf 1008928926708908190)) (node (node (lf 270353) (lf 3539303) (lf 270353) (lf 270353)) (lf 4228243499) (lf 1679437) (lf 196819158614054)) (node (node (lf 18143619768341) (lf 15301910628) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973103820838) (lf 51132995625029) (lf 1859795)) (node (node (lf 6375596055) (lf 16912449553) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 53332555817037) (lf 3244301))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 125359358771296) (lf 31338833174537) (lf 31338833174537)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1369121227842879504) (lf 990906280989769924) (lf 130857656139978)) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703129) (lf 990910679573217428) (lf 136905708339416)) (node (node (lf 10625473221738958618640) (lf 139648178307096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298023808193998979228) (lf 105181121531399715726917660) (lf 3326229))) (node (node (node (lf 630801) (lf 3490133) (lf 630801) (lf 630801)) (lf 129204361732267) (lf 647239) (lf 876643)) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 16040730831) (lf 7449960527)) (node (node (lf 981871590655615122) (lf 15704342535) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 136354476007636) (lf 210015244632158)) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 139103053717661) (lf 3522851))) (node (node (node (lf 253959) (lf 3375457) (lf 253959) (lf 253959)) (lf 401453) (lf 12175256455500821782594) (lf 1603336999258325028)) (node (node (lf 7822122132367603810436) (lf 1089576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447589) (lf 696403) (lf 16040927409)) (node (node (lf 10805813397) (lf 1572881) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 122610379350219) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869299194305118384) (lf 6376087631) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (lf 8338874188302428700867) (lf 1843297)) (node (node (lf 1319057) (lf 3342701) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 5436448837) (lf 16644907236)) (node (node (lf 10330428896601853558792) (lf 16644087928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1396149972701069334) (lf 1531274456545771588) (lf 17114800375)) (node (node (lf 12819112095) (lf 10200875032) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 68725718605909) (lf 3162383))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 10920724715757726105608) (lf 139653010145376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 954875284410613892) (lf 123709622460577)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 10404224882845128286226) (lf 1572871) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565532881048) (lf 6376022087) (lf 136904768684216)) (node (node (lf 106113677910169) (lf 589864) (lf 106113677910169) (lf 106113677910169)) (lf 8523341883) (lf 123709890977949) (lf 3490073))) (node (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 40136939708425) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824083) (lf 16040845519) (lf 8523735119)) (node (node (lf 4093878299) (lf 16912449543) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 136354476007576) (lf 140204310388959)) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (lf 1144019871287591070) (lf 9298167940976811278492) (lf 3375401))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 1677910035) (lf 12483338298) (lf 1677910035) (lf 1677910035)) (lf 846777897163571348) (lf 745555) (lf 15973810352)) (node (node (lf 14832345237) (lf 14227767313) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 121510733373595) (lf 3350935)) (node (node (lf 55528894275619) (lf 14631305306) (lf 55528894275619) (lf 55528894275619)) (lf 869298094524989600) (lf 69825364451359) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3408183) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 16913006716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 140202833862875)) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (lf 846773498580123812) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 188435) (lf 14227767301) (lf 188435) (lf 188435)) (lf 3825623063) (lf 14698586323) (lf 811091)) (node (node (lf 2214846487) (lf 15033573472) (lf 2214846487) (lf 2214846487)) (lf 11658617006051033448476) (lf 999920078253867210) (lf 3547567))) (node (node (node (lf 172037) (lf 3490115) (lf 172037) (lf 172037)) (node (lf 335911) (lf 139652204838996) (lf 335911) (lf 335911)) (lf 55531042021443) (lf 1585320401457250336)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 761933) (lf 7181459499)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 3825541145) (lf 121510599237843) (lf 25233924152)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 68725987057749) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026554915) (lf 136355146301546) (lf 58827026554915) (lf 58827026554915)) (lf 1630279) (lf 1013431976446263456)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187619) (lf 6375989319) (lf 8389484589)) (node (node (lf 120407060603027) (lf 14228185172) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399003) (lf 188021991850006) (lf 2072764)) (node (node (lf 123708011454621) (lf 15704342568) (lf 123708011454621) (lf 123708011454621)) (lf 11732696719070832476190) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 1477220814650114056) (lf 15772442787)) (node (node (lf 117108525670547) (lf 1106053) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 12396576851988690042896) (lf 16040943791)) (node (node (lf 4093878293) (lf 10201735192) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 50033349713947) (lf 140204243271870)) (node (node (lf 11476967587) (lf 12482838586) (lf 11476967587) (lf 11476967587)) (lf 106115691389089) (lf 53332690034767) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 15033172040) (lf 125905692565667) (lf 125905692565667)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 981897982156300482) (lf 7449665575)) (node (node (lf 86871620378758) (lf 15033171973) (lf 86871620378758) (lf 86871620378758)) (lf 4228276247) (lf 14698569875) (lf 2023651)) (node (node (lf 4228112411) (lf 15704662122) (lf 4228112411) (lf 4228112411)) (lf 106115557187741) (lf 999919527894007962) (lf 3227913))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 11678310534) (lf 136354072559706) (lf 11678310534) (lf 11678310534)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 3422740499) (lf 3473779) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 14027432133) (lf 131407411962027)) (node (node (lf 7969822190145161576584) (lf 10201653272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 121510330671253) (lf 136905775456441)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 68725718556749) (lf 3195157))) (node (node (node (lf 79174032212100) (lf 3391829) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783114616866) (lf 139654620758136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5302198343) (lf 7181475939)) (node (node (lf 29139004465171) (lf 3441021) (lf 29139004465171) (lf 29139004465171)) (lf 417811) (lf 14027448523) (lf 1639378441197944876)) (node (node (lf 120409073901723) (lf 15033491552) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 123709622493337) (lf 16980345020)) (node (node (lf 8265006124671624773776) (lf 102266661453876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 139103322218701) (lf 3359011))) (node (node (node (lf 253969) (lf 3342685) (lf 253969) (lf 253969)) (lf 3020251173) (lf 58829979623499) (lf 6778806309)) (node (node (lf 117110136316053) (lf 10200743941) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 15101206733) (lf 140203773485231)) (node (node (lf 10537361557) (lf 12080783412) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 12765561280206010400794) (lf 3162371)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (lf 106115557105825) (lf 6510338079) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 16912449608) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15235326147) (lf 1144037465621479582)) (node (node (lf 401425) (lf 3391851) (lf 401425) (lf 401425)) (lf 7449468971) (lf 5436448843) (lf 196819963920422)) (node (node (lf 13745439023113) (lf 15704342533) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973103820822) (lf 51132995624981) (lf 1859763)) (node (node (lf 6375858207) (lf 16912621692) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 68725987057755) (lf 3260685))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 31338833158153) (lf 128657893703776) (lf 31338833158153) (lf 31338833158153)) (lf 125907840311491) (lf 123709890961617)) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 1695823) (lf 130857656139946)) (node (node (lf 50031738724379) (lf 12080701492) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 972894631594852500) (lf 136905708339384)) (node (node (lf 10625756950164884652048) (lf 12080021544) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1564735) (lf 123709890978005) (lf 3375385))) (node (node (node (lf 630813) (lf 3539285) (lf 630813) (lf 630813)) (lf 102815948431523) (lf 13356253318) (lf 811075)) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (lf 12148170915) (lf 14966972619) (lf 7449960495)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 123159866671256) (lf 210015244632126)) (node (node (lf 3422855203) (lf 119858847760436) (lf 3422855203) (lf 3422855203)) (lf 864796144299262110) (lf 9298167940976811344076) (lf 3178789))) (node (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (lf 368677) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 7822230220957683957892) (lf 12080021509) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 6107603027) (lf 16040730801)) (node (node (lf 12684894365) (lf 1573009) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 122610379350171) (lf 3227907)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 869299194305118368) (lf 8523604059) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 125358553464916) (lf 2751782947) (lf 2751782947)) (lf 1613893) (lf 53332690051153)) (node (node (lf 1450129) (lf 3162479) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 6241787981) (lf 1925227)) (node (node (lf 10330428900450345598984) (lf 16912449541) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 1531274456545771540) (lf 17047683319)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 51133398294557) (lf 3211535))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 128658162139236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1026932878448541828) (lf 1013431976714764496)) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (lf 864788446912544912) (lf 7449747535) (lf 8389484645)) (node (node (lf 10404368998033204142098) (lf 1572999) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136352328261812) (lf 6376022039) (lf 2072701)) (node (node (lf 123705863954585) (lf 14227767336) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 121510733455565) (lf 3522841))) (node (node (node (lf 1679505) (lf 3473751) (lf 1679505) (lf 1679505)) (lf 129204361715875) (lf 44535120453641) (lf 15772459235)) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 837768498751226002) (lf 8781650092566125297862) (lf 8523735087)) (node (node (lf 6241361947) (lf 16912539772) (lf 6241361947) (lf 6241361947)) (lf 103916399648939) (lf 1794139) (lf 140204310388927)) (node (node (lf 3422904355) (lf 136351522422836) (lf 3422904355) (lf 3422904355)) (lf 1144019321196232862) (lf 9298154428528259072156) (lf 3408169))) (node (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 129206509478091) (lf 127558718603460)) (node (node (lf 1677910035) (lf 1572869) (lf 1677910035) (lf 1677910035)) (lf 828761849185206420) (lf 680003) (lf 130857454665904)) (node (node (lf 14832607389) (lf 14228267092) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 122610245066955) (lf 3416479)) (node (node (lf 29140078370853) (lf 15033958496) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 8523604047) (lf 3473717))))) (node (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 17047224446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 129206509461699) (lf 7449894983)) (node (node (lf 253975) (lf 14228168788) (lf 253975) (lf 253975)) (lf 4228325399) (lf 14295916739) (lf 811059)) (node (node (lf 4228128799) (lf 15301640209) (lf 4228128799) (lf 4228128799)) (lf 11658900734477227884572) (lf 999920078253867162) (lf 3383707))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (node (lf 319523) (lf 123159932829786) (lf 319523) (lf 319523)) (lf 46734412161093) (lf 1585320401323032608)) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 14027432139) (lf 7181262891)) (node (node (lf 6789122479188201341064) (lf 1105937) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639529) (lf 121510599237829) (lf 25233924152)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 53332555767837) (lf 3490067))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 138554169589866) (lf 58827831894059) (lf 58827831894059)) (lf 4899528771) (lf 1013430876934635680)) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 7449731143) (lf 8389435469)) (node (node (lf 120409073885339) (lf 14630469639) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 188022797156374) (lf 16980345020)) (node (node (lf 123708011454617) (lf 16643981352) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 123709890928845) (lf 3178785))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 1053944579064430763) (lf 1477224663142154248) (lf 1053967672365564066)) (node (node (lf 117110136283283) (lf 1187845) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 12396644407632502292496) (lf 17114718415)) (node (node (lf 6241361941) (lf 327697) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 12765570287955625001034) (lf 140204243140798)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (lf 106115691323553) (lf 69825498701915) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 15301640264) (lf 125906229436579) (lf 125906229436579)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 1053955576194228418) (lf 196819964149830)) (node (node (lf 86871553228934) (lf 15033475168) (lf 86871553228934) (lf 86871553228934)) (lf 3422871575) (lf 981901281160872082) (lf 2023635)) (node (node (lf 6375596059) (lf 16643981329) (lf 6375596059) (lf 6375596059)) (lf 139101174472891) (lf 1810525) (lf 3178765))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 138553095848026) (lf 31338833174565) (lf 31338833174565)) (lf 97926090784102505085681668) (lf 123710025179345)) (node (node (lf 5570224147) (lf 3506547) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 14832771277) (lf 131407411765419)) (node (node (lf 7969822190145161560200) (lf 327687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 990910679573217476) (lf 136905775325369)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401632412) (lf 68725718556701) (lf 3227925))) (node (node (node (lf 237585) (lf 3424597) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 139654889193596) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 598087) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 14027448519) (lf 1957999)) (node (node (lf 120409073868947) (lf 15301640199) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 136903762026649) (lf 2089087)) (node (node (lf 8265006124671490523280) (lf 12886376500) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117023) (lf 139103322218653) (lf 3391779))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 368683) (lf 58829979639883) (lf 55531981545509)) (node (node (lf 117110136348821) (lf 10201636888) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 1008921229322190992) (lf 1144045712696787118)) (node (node (lf 12684861595) (lf 12482723857) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 3187075)) (node (node (lf 12013887651) (lf 128655343566906) (lf 12013887651) (lf 12013887651)) (lf 106115288670369) (lf 69825498701903) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3195197) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 17046683720) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14161633475) (lf 1144037465621381278)) (node (node (lf 663569) (lf 3195245) (lf 663569) (lf 663569)) (lf 4228243495) (lf 5167996997) (lf 1612349146315407398)) (node (node (lf 18143619768329) (lf 15704563818) (lf 18143619768329) (lf 18143619768329)) (lf 1396146674166186006) (lf 46734814781461) (lf 1728691)) (node (node (lf 10805829787) (lf 17046683665) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 53332555816989) (lf 3293453))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 136354475212896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125908377182403) (lf 123709890961569)) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 5436465227) (lf 130857655943338)) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 990909030104334484) (lf 136905708208312)) (node (node (lf 106113677910173) (lf 12482723880) (lf 106113677910173) (lf 106113677910173)) (lf 4228341807) (lf 123709890977997) (lf 3408153))) (node (node (node (lf 9887797121271134814212) (lf 3359063) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 13826056326) (lf 811043)) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 16040714443) (lf 69826438324303)) (node (node (lf 2214830107) (lf 16643981319) (lf 2214830107) (lf 2214830107)) (lf 105016045559987) (lf 1117015867454554264) (lf 210015244501054)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 1144019871287689390) (lf 8265136760400524181660) (lf 3227941))) (node (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (lf 499757) (lf 12175328519692063703115) (lf 128108474425509)) (node (node (lf 7822230220957885309060) (lf 12080685108) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 5704933443) (lf 15638077617)) (node (node (lf 14832378013) (lf 589841) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 121510733439179) (lf 3260675)) (node (node (lf 29139809902627) (lf 1572936) (lf 29139809902627) (lf 29139809902627)) (lf 869299194305052832) (lf 6376087583) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 128657088397396) (lf 2751782947) (lf 2751782947)) (lf 46734143692867) (lf 53332555735073)) (node (node (lf 1712273) (lf 3244399) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 663629) (lf 7449960523)) (node (node (lf 10330428900450345582600) (lf 16912523388) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825639465) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 68725718605901) (lf 3244303))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 136354743648356) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1026937276495052932) (lf 8302034753247350751392)) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 5302214727) (lf 7181475917)) (node (node (lf 102815008792731) (lf 589831) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458776) (lf 5570617367) (lf 8389369917)) (node (node (lf 123708011454623) (lf 14630469672) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 139103053766869) (lf 3162395))) (node (node (node (lf 1286277) (lf 3490135) (lf 1286277) (lf 1286277)) (lf 129205167055019) (lf 1477224663142154308) (lf 15369789635)) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 1712209) (lf 13503584176538449985582)) (node (node (lf 2214830101) (lf 17046683655) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 52233044189211) (lf 140204310257855)) (node (node (lf 6644129827) (lf 138550545711156) (lf 6644129827) (lf 6644129827)) (lf 106115691421881) (lf 9298167940976408625308) (lf 3424553))) (node (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 120410282221763) (lf 127558718603428)) (node (node (lf 2080579607) (lf 1572997) (lf 2080579607) (lf 2080579607)) (lf 846776247694688404) (lf 679955) (lf 15973613744)) (node (node (lf 8117414157133615939732) (lf 14630469649) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 122610245066907) (lf 3449251)) (node (node (lf 55528357437477) (lf 15302393956) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 8523603999) (lf 3506485))))) (node (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 14227767368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 129207314800843) (lf 7449894951)) (node (node (lf 87421443301523) (lf 14630469637) (lf 87421443301523) (lf 87421443301523)) (lf 3825524759) (lf 14295916691) (lf 679987)) (node (node (lf 6375612447) (lf 15302008932) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 999920078253801626) (lf 3178761))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (node (lf 385063) (lf 125358956118106) (lf 385063) (lf 385063)) (lf 55530505183301) (lf 123710025212121)) (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 7969714099905612644488) (lf 1187975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639513) (lf 121510599237781) (lf 25233924152)) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 68725987057741) (lf 3522835))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 139653681234026) (lf 58827831861283) (lf 58827831861283)) (lf 4899528771) (lf 1859683)) (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 483379) (lf 7449862223) (lf 8389435437)) (node (node (lf 102815008776339) (lf 14630838362) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 1540282755110715414) (lf 16980345020)) (node (node (lf 7084274890716363292816) (lf 16912449576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 139103322218709) (lf 3211553))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (lf 1053944579064422562) (lf 1477224663142137864) (lf 1876069)) (node (node (lf 99516339658901) (lf 1089553) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 14027448525) (lf 17114718383)) (node (node (lf 6241624093) (lf 1187880) (lf 6241624093) (lf 6241624093)) (lf 102816351084699) (lf 12765570287955625000986) (lf 140203706269886)) (node (node (lf 15235063971) (lf 119859250413626) (lf 15235063971) (lf 15235063971)) (lf 106115557171377) (lf 6510338127) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 15704342600) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 1144037465621479630)) (node (node (lf 139273) (lf 3506535) (lf 139273) (lf 139273)) (lf 3154468903) (lf 1053962173398212802) (lf 196819964149798)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 4228177943) (lf 1744981) (lf 2023603)) (node (node (lf 4228112407) (lf 16644186232) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 53332555817045) (lf 3195149))) (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 139652607492186) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 123710025179297)) (node (node (lf 5570256915) (lf 3539315) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 14832738501) (lf 129207851638955)) (node (node (lf 1269787) (lf 1105960) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 8117540287063797563540) (lf 136904835801273)) (node (node (lf 53328528777241) (lf 138548666662936) (lf 53328528777241) (lf 53328528777241)) (lf 9298010295745849426076) (lf 105180088500219139439820828) (lf 3277077))) (node (node (node (lf 368657) (lf 3473749) (lf 368657) (lf 368657)) (lf 102816082665643) (lf 581699) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 14966989007) (lf 8523735147)) (node (node (lf 837756402579759250) (lf 15301927012) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 136904298930329) (lf 69826438225983)) (node (node (lf 1335331) (lf 12080185396) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 139103053717709) (lf 3457315))) (node (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 4094042157) (lf 58829979607107) (lf 6778560549)) (node (node (lf 6641530511650192507012) (lf 327685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 1728595) (lf 16040927441)) (node (node (lf 14832345243) (lf 12483436602) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 122610379350227) (lf 3195139)) (node (node (lf 15235113123) (lf 136351925076026) (lf 15235113123) (lf 15235113123)) (lf 7121298999747529801888) (lf 69825498701855) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049348) (lf 119860995244116) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15235375299) (lf 1144036915530023070)) (node (node (lf 1187977) (lf 3309933) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 630859) (lf 16712016101)) (node (node (lf 10330428900450345598996) (lf 16643981317) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1396149973103722518) (lf 51132995510293) (lf 135255098540210)) (node (node (lf 10805829783) (lf 17046839422) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 51133398294605) (lf 3326221))) (node (node (node (lf 319495) (lf 3539273) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 138553498501216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377247941) (lf 123709890896033)) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (lf 12953460911) (lf 5436465223) (lf 129207784521898)) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 990910679573102740) (lf 1121531562716496056)) (node (node (lf 123705863954589) (lf 1572904) (lf 123705863954589) (lf 123705863954589)) (lf 4228341791) (lf 139103322218715) (lf 3424537))) (node (node (node (lf 1286289) (lf 3408215) (lf 1286289) (lf 1286289)) (lf 129205167038635) (lf 44535120453701) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824099) (lf 16040714439) (lf 69826438324271)) (node (node (lf 1946378261) (lf 16644104312) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 136354006204568) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 1144019871287689374) (lf 9298167940976811344028) (lf 3309861))) (node (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 113813212455107) (lf 125909316706469)) (node (node (lf 1237015) (lf 12482723845) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 5704933395) (lf 15973810384)) (node (node (lf 12684861589) (lf 1187912) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 121510733439131) (lf 3326211)) (node (node (lf 55528088969251) (lf 14228652116) (lf 55528088969251) (lf 55528088969251)) (lf 869299194036617376) (lf 69825364451407) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 136353669906516) (lf 3154452519) (lf 3154452519)) (lf 55530236715075) (lf 1585320401457348688)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 6241755205) (lf 7449960491)) (node (node (lf 119309428007063) (lf 17046683653) (lf 119309428007063) (lf 119309428007063)) (lf 3825639449) (lf 12544200348022960848916) (lf 3080313)) (node (node (lf 12819095707) (lf 12886147096) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 68725718605853) (lf 3260687))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 1013431976714764448)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (lf 434227) (lf 6375989323) (lf 7181475885)) (node (node (lf 120407194837147) (lf 1105992) (lf 120407194837147) (lf 120407194837147)) (lf 136352328261784) (lf 188022797254726) (lf 208915598639164)) (node (node (lf 106113677893785) (lf 15033172008) (lf 106113677893785) (lf 106113677893785)) (lf 8523341871) (lf 121510733455517) (lf 3195163))) (node (node (node (lf 1417349) (lf 3539287) (lf 1417349) (lf 1417349)) (lf 129205167022243) (lf 12101424440460528091144) (lf 15369789603)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834773) (lf 53331750412361) (lf 17114718443)) (node (node (lf 4093911069) (lf 17046757502) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 51133398278171) (lf 140203773386943)) (node (node (lf 87650737709102135901454371) (lf 139650057355316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421857) (lf 1826911) (lf 3457321))) (node (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 2080579607) (lf 589829) (lf 2080579607) (lf 2080579607)) (lf 846777897163456660) (lf 6107586627) (lf 130857454665904)) (node (node (lf 1302559) (lf 14630920282) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 122610245001371) (lf 3482023)) (node (node (lf 55528894308389) (lf 15705047146) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 105785658228184424664121374) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a5fdc58312fd2fe61d9836894f71db453d4bf7889a14fa5fac37307f225ca5f9c71f01a62fbe5f788bc97e323345f7cb290a352fb606982e488df1c5c20a8bdf0aea1d02120c241048e159c2b28133026e11bc2358a769073230441c43ab8822129c21f43a98756018c1d44beb8a0616125a5c74316960e825f4c73f17cf23143c288d114cd2f9617382e906360dcc1fc4b2f89d61c021d0c3a1165d2f8e255867a97c32f842e5874097c31d043a185cd165d2f7e563848a97bb12bc21c4bdb895e10fa5ecc7410e860e7c5424bd786522f56021811c950b170c5424bd389aa132c37f4bd195621c7a5e7c2a10ded2f3632f867c979722d438f4bc991ae2dac38f4833914620ca5e3cb3316b52f16106867c97870ee45c34b899712244a577c02700422bba5cfcb1b11692b5e140806891030cd439a47f7866a1cca181c9170fee0c6c5cf8bc3060a0c0c44088f3063a23ba440c719123e0404475888101ee239446f801f15ae240c5e2890b11f60714025812a978b13c401380230bd21474424878510aa2294468853f0e121a143ab4bc3820223ac5cf888106361cd2440c54d120622045ad4b9f863604044758bc30e322e7c39c4bc386361cca5e0cb1311891fde3fb891696f70dcc3a14b2b8f0a221c34847f7965623cc0128023057e0b9c5bd87f69103213c3bf888117692efe36f8ac0977b17a45c38bbb95ea14fa5cec8b910b12cae08088eb066a009401088fb173a2de456b890316b6212c3bd87db16552e7608088eb0a9a2e744814b9f8a9a153c48f890311fe242c22684f1173e17a45dcca930a7d2ede4698854973b2e745ad4ad78e1e239400f80eb15ae0be414082fa976b1a5c5d9cb93121d2056461881497630e8c3a14baf889a1a325d6c65b0e2d1d1e2db8746965b009401182bf16592eae32d867c96fb12e45be4ba98b8e1d2a5a7c02700462d3a3d1c2d1070e0bda3bcc0770ef21e8a5d3c37906992e9644388d310592e8e27c85e10acd2e8638986b2973f009c01185210b1a168c3a0891a973b212c5bdc77b0fb600940108b2b96562dea30ec61d08cd2e6e36c87508fc70e4c3a447838f061f8a3eec8b90fb92e6652e873e972f2c9c5694b9580d210dc3404b93804e00945824a5d94ba1fe25c8ca5d10992e3e324868c971b11345c5c6490d212e2635d890e970f17a43aa4b85854e022a5c1c77d10e92a2654488d09703164c3104b778f022dda5bfc5ed0c462df625d875096f708e4477481390260e125bcc3330e692dde45e872296eb23243fb4b73905e21f6464887c96e329c43ec4b6f917a2db643c87b88d2b1b3c34a4b6b8efa22da3dec8c10f792da60d383d896cf1d54263875296cb0b441b54b6380ee04ec3cd87bf91861efa5b0c723162a1d525afc53f098a1d425aec39306d52d6e013802316a52d663728b5789d21bf25aac43700d12d4e278851c8fbf1dfc3ef4b51871a1d0a5a7c5a30a412d363fb877b0fb608e25a5c5cf0e812d26392873f168f22d4463c8c9118d2d163bd88c70e7d2bb6013802315d92d0e53887f496830f245344b3f8ef6222259ec5e50ea92bae575823896770e4c3a14b3986222cde5748800966b140c2d985848fff1e0c3ff4b3390961dec598c8b50e452cbe1cf8068965b1c9445a88c90fee0b9a595c22311dd2ca63c08850964f1474592c8811146213a591c2e71643214458fc8790ff92c764178b1b9192212a58cca9d0ff52c5e385867c962b22cc589c8d311a12c2e3248b0a96231c9c587c68d161b2b644594b0b804e00943388ab10e492c262c9873e960f112c3464b058c9219c2581c833114622ea580cae911a12bfe1a5880d8f0a203257ec02500460b9a575caeb0fbd2bee3c0883495f3171c3a04af788a214fc263868c95eb216445c88d695e70ccc3994af18ca21c22577c44d08c517c627c85f108a214fa576c4f30a392bae3bf88bb0e492ba63c28ae791661c92572c725155f2abc3fb47ef80ee1e643b687ef05612b8e1ce83f895c30e743a147eb913e1faa56fc2c106f20b8a56ec2bf063a088c173869115b71fd456cc8d3110d2b5e387870d0a6214cc17c817b15ab12bc0344ad3885219c2568c17b0bb212a435b4acf8e322b362a78734959710dc29482fd07360e640344ac989e61c22563c4a90e812b0e26b8ac2958b097c35c4ac38556022a560c7190ec12afe12c8370957b234c3ec4abb8a8204044d34ab98e2a0d742c24ab7849e0db255ac5190886106c20c4ab38dca1d82558c87d155f232445a4aad820a040c5314aab86221a3c554c807154f228c4464aa5818a146a551c0bb0e2d2a861b581a70b092a7e0a68584953b1dfc4404a9b82020c4a54cc4290a312a5e1118310952b150428d8a9395122152548c44d14152a3e3bd87f705c92a36066851a95171464544c78510912a1e1088680950b17040344a8385ae0b6400e4a818dbe1aca53fc79b14fb01543b8c7710f1d29ee3b5800894f3198424486b694ef002402a876b11821e3253ac8c10ed529ce4598a7191a62002537c7991182210a536c3950e9129ae243860b0b0529a6168838706d5299e1dc875294cb10a45054a63844a089c530c00900ee1dbc461879a94bf1e6c03b4a5d8efa232a52dc8a511a622ca52cc41308221ac252bc1f30d01295621a868094a703ac2994a51864a26da527c3211399) (q (ReplayFast.packedGroup 6 0x1e144528c9f0d6e262a64fc659184932766448a950aaa043c4bd898f1306177c2c681cf05a625ac1908723192725ac278892311ca023445988b5116e1e143bd877d10aa212c43a85410a7e146462880a1020a0ff406a80090ed61db43e281b10c4107964bd858d03ca324a64dc1250aa5324e399858d0d2e324a0f2c71312f61cbc2a987f712ee079433e8a93130d079602c88e903ca084264cc85d192b21e44044a5b88de1c5c323807900fa3224308857312f62a54278809b0132249c4748973192a197432f801d1932263c2aa8c9b07ee0fe41e4839d12de25ac612832114b5326e091811f018532664bd84f100f2249c02b88e919320cdc199810b01ea030a64cc09b01320fdc1fc83b307920e744b7896b12ce088c18e82c1192f309418888a71192200a64ac97b0bbe1634649c98719232a4c4bb4c8f802e00643324c8d90ae23244534c8b8446259a549c4f1089a10a429f8a930a3132263138a94990f31644b14c7b864e1c8a54ac97b18f6263c54a84f10bbe1634643896318e30c9c3918c711165321e04c80970256049c18d8c85818a320e3918b9f18a12e0e3918621170622da63dc97b012e2a5404c8c7b0256258c39a84f10bbe163403e80790e1e1c6430a861718b216dc42a89930f0a21244628c51185632061b9873e98fb0e1c1ed4c7b92f6177c2c68c7b18fa258a5dccbb918a131ee63d8c6b12d531fe4b58c7b866625ca636c8550f0a21c43104c6b89e231d254ac0f712f613c42ef858d0132025c636896b152a263c2a08c6b10aa0314069878512c622cc63d4a9592f616342ef8c6d12d603dc2788c7f12c6034c54a4c7f8132025c03c8927021a02cc0968c7d866e25ca636c099012e01e44938c6d18fa263c0858335025931f607b84f10132025c03c89270a8221543c288b3021631ee606812c98f30cbc3924c6d81ee0314635c4f1152911be02d80570ade176c237874298d32edc4594c2b818a034c17c896a88df15bc02d80570baa189c2ed8c6b12fe1c54388870d12f6177c2c6809b013231a4636896308de2b261fb897288df01f42378c7710aa1e144248ac9180225aa564c4f100f601641c982f112de098435b898b10ae1dec45388550f0a212428c841b0d02261c3258ac9059a1afc6154c7789e23162637c2bf05c931b64bd8099012e01e44938c6f18da31da5bbcb7710b931be04c809700f2249c63b84f10132025c0628c6e98d31c344bd84f10bbe026404b8c6912c631e40628c6d18df3144179884902561e1407b8c6e98f3026404b8079124e31de09380bd021931b602b88e9016e03ca634cc6d131e31a44b58c7581a63144639c84918e304043c28c6f90aa1502636c37312e60e744b5832702020afc069854118bb31741724c6b8036005c2b7850c98d31cd41ee807b00f20e4c1e94c67813a026c632c6df0df9318e301864098c313c428c4c5f8bc2187a62ecbb70fe9316e285814e98b304042a04c4f910e313a62bc6cd0ec1036e06d898b0c96031462b897b12ee13c42148b9697a32f445694c578d76264c293874098ab1d44629c6cd0df93146278851a989f262c325809d0136312e37e86cd175d31263848a5b94b61c92621c05b00ae149c2ea4c3d891a162a61dc48d0b11309e367868c984717a43a840db81b625ca604c785114a309206dc0db131e3024199896703fe25aa604c98b12ce07fc4b5809b013230ec1fc47b9858e0c4a06dc0db0ef62f2a3c0c44d0d2108be367868e81b7262c4b381ff12d6310c4b38c4903fe25ac06d8c3d12c5036e604898f12ce312418d8725117a1e043dc88b30f0a2004613850f03fe25ac0fb88a703e6262c325892311ca313c17e82bd184613ec27e8101062a0024625822f0ed6046c3b6815d01b5313e604898f12ce312418d8725117a1e043dc80c50202312a626c4fb14f5312e18d8119008625da624cc271812263c4b381ff12d607cc6248963065e1c9445988bd0f0a1e0440087b918960bdc17f82bd018a040418a822f0231312e4b3898b182e07fc619896a9893026404b8079124e03ac17d812505aa0432623c3f7188b1d7c37e4c2792ce07fc4b588a703e6262c325897b09e2308c61382f718871aec6198992984f262c42588a712ce07f40fb81ff12d625ec32584f1184607cc35d8993184e258c6218c2b8d7a30ac28d84231851310e4c586bb132631062c68740987f19bc28c4c278246309c17e4c3d866225ca61dc39d182d30e61118690986f13d427b8a76986b1c94539831298670e744b94c2d85a60b5400e4c2b8a42146435e8c2c9813259c0ff896b114e212c0f9866f181230aa616c4f5185130ae4c58c2b185a25ea618c11b185f200446987b2985b262c32586bb13261d042de852712fe0bec27c8c229857192c2788c230a3a031417d4c098e5e3022614c92311ca023406480d114ed309e1c9896f184b0b1c3844c23857a1c22610c5bd0e81307e2a1845902311dbe461876e94ff29fc03b4c1d8202150a06dc7a901b5306e080831498331a9c24b8470982f1aec4c94c158f0a304e459871e9823033c1724b5381a62d4a607c92311ca023407c80fd14c51dfe44682bf02021dfc40383148f1b1e3402a4c0d86361c92605c5df0c81302604e809b0e01301e2ef875697f7177c2f28bfa980b2d1c3914c0387920fd2600c4f117ff034c28d4bfd865a) (ReplayFast.packedGroup 6 0x1ada682c8d310aa150a616c8e9124e30b25c8cb910a31213645c884c999b1224358487f917221fa3dbc8b90f6d325666688d8906b325441a4d0383fe2b72680c6af0b1533fe383851a994319246504831917220c267ec15f0c4133ee32886cf163133e638f88b7916e22e446b87529017207c4054cf78cb619ea67ac6af06e133c605f814e99d71b343594ae988521482446c6bb1315047e0f2809d0132015c02d811f111a190c2ea4ac9954e216a446cac9131e22344c3864919d6171c4c1897f0b1a33c44cb82ef15d225ca679cb150ea1330e16d871695d313e42f08ae9198533c62f28cef19652b26675811f03ca33c44cb87190eca2b2439a4cf199d6171c4c1897f0bca22344c38cef0c921d4446b88b911163352677c09d0136314a676c77b0ea133ae0f2811f00ae016c67385d899d31b343584ce7813a02643214ce58d9a1d4a671c2d1175922360f2809d023e026402b805b111a190c2ec4ca589f22fda446c88d1949337e23486b099ab322c3474c938e3e2e7c28c4c7585aa1c5a446c6cd023e25fc0f2809d0132223436f89971866263c3218b1f130530ce04e809b19252c7e2f28cb2911b027404d807b00fa1bb43808697131e25dc4b38b1f12d60cac39288bb1146223466f4b1f98661d0a428c851163e0b92571cc990625047e66a898f00b6015c08f85490bb6153c4b1897b12fe13e42c68ce3132e17cc63a896b15c625ca671c11f19aa263c2a7896300b6015c2a485db12f607942c687190eca0ecc4b98ae312d60c7c6714ae3813602641998ae299c7040406982bf18a20c4c538884899c30c3c3494cd986262ab4188479d8f3a01da66ac97f19aa17cc66c899699bf1b346608bae99b325dc04e809b19b21bf266ec44d0a85336e2268c1c99b31b346608b0f889a2c3c38f4cd7968e1c7a66ac11f00ae016c66a82ef0bb6152c193896285df0c84177896a99ab25fc27c87231166234c42a8c438a7e11344bb4ac98e860f744b9411f92fe026404b805700b6260c2ea85d91886047c56481250a9a0c6c4bb898f19a713e42f087251166234c42a8bf69593260c0f28ac9131e25dc27c85e119a6027404d844d0a7e217443c88db0dfa32244cb4cd392ee1c643b086cd198233462268ccf8a7e216c666c8a3111a1a32665c8b311a621545fac4f90bc23162564c71d0ab1047e07b811f132e2b242f28923011a163408784f90a82215c42a885d1192234c43c886310e2236c2b386210c3e2e1c3a8815503022df414c8b5d80ee1e7c44f87c903612b2603c89270215047e2c68b5d12de178427c80f71246026c04c808d00f2249c472810b058e047c2a088571192203c4318c67131609045648bf506952b2604d809907662b225aec0f703ca026c04c8079124e332c3b2870f0e32263c085810d09f2178408f80b90a820fdc5ae8855149e2ba243bc87910ed332e1e48972998b00640a68c3c997f122c3584c478e2a12242c5836714f1311638986b0900313e462c47b986f21cfa3c2c6b10e260daa0f2c58d197e07944b98993013a026c04c8c45188e026c04c831b06660cc44c78963198a040439f872306e622cc1fa878507660f2440087b912dd311604e809b188a25ac15f8993013602641fb83f506360dcc39f88c5198a1e144c78801066e259c4b18cc98202331e111831498cb31944c54cc586363012661c861114a159c384812f057e0b1c4b58b4112dd330636f8651131507960f2807d00f216f42e3861094eb002453a87c4957b1c2411c8abd114932fe0f2807d00f218542d9861691a322cc3c288d118a932ee3bd86928efb1df465d8c7e8efb235c3be888b12ce32f63248c3899770afc18d809b01321d541d9897307ea0dcc4b3873f03fe233c3ff82e2997303ac0964cb7813602641fb83f907660dcc3aa8cb597821cfa659cbc90ea132c6328868c995f0ecc1884ac58cc62b12656c3b30ec5329e0628ca69957039417e4ca9867603ac19f4ca7883614ca652c09d01361bf2651cc8f0e2d221e4598785110e2c62650c1ff0ce1327e3558370993b1b3c3a84c938d2e1c02644c6cd0ea1303628c8ad910912fbe06982e6967f192458cc2230d1d2ad63c288a5057e1c2254ac2230e121a3c59f88a695070c4452dc8d7100b22e4402477b91ae1db645c888a8ed707fc1718b1915a51556190872288df2fbc39242ef8136026418d8ae312e5079603e807903ca322430a41e580b6015c0f285dd0c06176a0f2c46f12f613c42ef858d00fa01e449388e91912260c3088a950ae215cc0f2870b0e1e1c643ae898f0aaa0bbc3b688b3116a2ad43c2877b10aa212c2a08c5101ee03143b580c3039e00723b6c09b01323034564476b85ba043c278892311ca22cc45a88b70f0a1dec3be8855109621d42a0853f0a32314405083fd00121dac3b687a901ae057431042ef821e263c27885df0b1a249c474896b06421c8c45988b5156a1e143bd88551096150462880f7018a030c00e81cf1925079603c807d191218442b8897b13062a5423785df0b1a249c4748a5b0e2607944c78555193a2a0c16a801d021a2ad4391809b0132025c18d812512e60bbc1fc4a8392d6043c4c787130bbe163449388e906421c8c55a8a83193d2ad627888b3116a1e143bd885510962ad429f4c9f931e25ac19084f10bbe163403d805912de098439188b31926))) (q (ReplayFast.packedGroup 6 0x237e244841891a709e410848c994b2196c21b8cbe91871df43a0401d920a0072460c8fd118122e648e88b89163243445848af923222ba456c921115922ae48a88aa9153240445448a591ea2292451c8ed1145227e488889e912b23c444a487991f221e2436c90910d9022e474808a90cf23a4433486391ce218a01dc029007500c64708030903b007c40e404b8052012a023c08f008d011604780448093023c02440478066011a022c0330089012601980488117238c0454015802a022a009c01301150046008808a803b250c00e48c19276007245cc95b003922c64a5801c915f255c00e48ad92be0072455c953003922a649f801c914b24cc00e48a39256007244fc94f00392256497801c90f324dc00e486d928e0072433c9270039218e492801c8103020400e407f80fe007201fc03f003900ee01d801c806300c400e481d91be0072041c083003900f601e801c80ab207402a4009903a00223d8c81d0f6101de43680768f27227c3c94777913e1dda3bac89f0ee91dce45887728fab22c43ea47ad91621eb23c5c8b10f15218646188949077230c41d47e791861f9a3d5c8c30f551f9646087e48f9f22e43e7485d9192348a206c8c908191e9646487a490832324431480f9192203a3e6c8d30f99132646984c88f3f234c3cf481f91a621823d0c81f0f4102c640f80b08f77207c3dd47a790f21e9a3cbc8790f2d208e43c8866904321e442e41df9146077a384c8af0e111f4645687088f9f22a438447cd914a1c223e5c8ab0e11132642084c8881b208420647a7904610320efc7cf03bd1e963e681de8f431f440ef479f8f96077a058c7a701611e5e3d280b080ef1e8403b47938f3e01da02ac79700a91e463c880548eef1e4c02a40098eee00223bac77500111dce3b98008959700bc5654aad806a2ab2531c03714c5365e3918a34818302fc0604cc58a163312693c6491a4d35ee32d8d7a8d2b194434a4b2d86422cb2158c093056106c604881b0836702440d940d980460362103c025040d080e0128202840b0094102442f804e10ba216c0270859011e0108046808b008402244e5812a1392271c09509c50126010804881af008c06b4bdd86661e8a5edc02f17b9114e0178bda8083010422944558082115221ec02f0879012e01d804a89db027427640ef805603ba078c02b01e103ce01580f28577026c15d41c78132071a0e6c0990399072604c81c895870104561410b807a042a084c03d021108ae01f822a821b00f40864439805e10e207ac02b01e9085e0168216839702640e54229807e08a221fc02f087d10ee017843a888300bc2204213805a084a10ac02d0429084601682109a77026469d41eb805607aa65bc4a7196d0eae01783aa9b2b05ec2ee8d9380ce0ec26c8c4870b052bc6320863b038a155a453c8c9114e2bc26c7c8b70e41363624386b09b171be426887009b131b3437c4d87863e2a6a6c2c3bf0ea5360e5b587229b032c0461147f991721fe2449c8c9112535fe0b483f28f371c643b1478f9ae21b5403b879b11861e3c36186c100a935f612782ac9af71ac4253867a9af306841b54d7784ae0da26bac1650e7d1e663cc80769a6711346994cb1889a32c26b9c27305c535c62d48d6f87021cfa6b6c299052e0c426b5c3c11ad317bc3aa4d67819e0e041724d65877e29fa6b1c16505c9358662c870706291e5602a886d0f29357e38a836a9abb164c50b4d5b8c721c026acc7190e65355e15f8101063e0c5464c85449aab192450d476f8ede00223b8c0550ee21fc25d0cba106d120a645888289aa70a2c14483109aa309741b44d4f8e1619ea6a6c845104f230c4134859917221642a041eb816a05ac07941e983d607a41b44d4b8e26196c32f8d4984c60da26a3c1011345351613c83689a871aec50e4d41844a19543474a6f94de01da69fc25f06d134f61c383f29a7706540b481c89a7306f40a581a89a6734cc3464d37890a1ac269ac4f9142d34ce38185429947235c3a840c18182328a1ebc2c707720d321eac3d7010a0f52698c44d0e3e31a42a24cfd919621d42d48cfd0e7d34be1e085fd0ea934b615282629a572abc17145d18ba2173c03445cd8b9617340344d2980ca019c1d34d278e422c343484d2585f60bdc0bb80f09a47229c3844d218d2e27f2555c65115552dce5b98462970b00fc5c24d1f8dce0f3c3b14d1d805600bc2994d1b93ca278c4f38d1989e62a6268bc1ff08522c9268ac6970d05344e14f86f89a230f4c687c29f0df934364ab808a991b16142c38415091930966128c8d18b11e664608798996f10442464c918e12323429f4c67805600bc29a489b9182226a60ac9870efa263c08f85bd12f613c42c68c93085225da42acc1510a9313e3668b1898670b041714b258a322c943384a8b959214fa445caa906211df63be8c6711151df608f877d0b7a25ec61989870b6e260c2c689970bd23242445c11f0efa16f44bd8c33130e13c42c6897708522a2c627484b8e321cc23bec58d03ca047c42585b3130630cc4c989870c9225dc226877d0d1a222c45c88d71846265c56086df11191df64c386cd158225cc4cb85e9196e25dc226877c9a17088c349484b83ca027404c805700b616344bd85dd0c86153c4b1897709e211344258d099866261a425c4290a32212c464882f08c6010c4b34d0784be) (q (ReplayFast.packedGroup 6 0x1264217882510721e6453d8473043e07d412181de8927163c30f84b7129a243c2048e191092207c2b38565026e124c6fec6550ca237f270cc4090a36146406684570932386270ac3b31c2a26ec50b89d109f20b04324885d1006387e18e8a969c2f19243e64e15876613c470a8907128a25f44de89d3145a07fc1608e0b8c921f3438488490fea310428c8423063a382c10d880b062138562788e1f1c2a192470b8e21858e217270bc969126223cc2c784f110ae21cc29f861f096e38844248b29103e159c2b28133026e10142498e170fa1388628c8429139d38562c784f10e3a0b0470286490fa22ca42788e149c3f13c41d98949146e242c4c089bf13aa07fc160893f1006215c29f86490fa21c2459488230ffe31042b284051c3b0c74188821b1c15386e4208aed0b1e146c2b285190c3e18840ae80a1080a125404a80391c353836160885c9c030cdc39a493f9c1a28da1a3c93f068e379638c8764868f37541a389e913ca27cc4f589e70b1e379458d8d1a9bc3378409c4de593ca27a44f384f30b1e25b449a885710e6235429f85410c3e18843aa8751096e060c14c87930f8637942b38865109a346a6f2c1830152055409c43479baa37944ef89d113aa275c479893112d2274c2c784f31c022c6c42085190ace15942158423026a04cc09b8e1b0a7e208446d87550ea20eec1a384c114be2174327876e9c3712f4324885d1c2f0b343b9883d0f221afc2394de5858237546f28a231436288450b84f9128225e44818e0110822174326864f0c961d042c685670aca04d409b876f0ee620f4701853f1042236c3aa87510776130452f4e03897a125c2394de585823754701890f129a26145188a41144e163c27c8e011636210442e851918a2159c2b2840301a6033409a84951bca385c70cc42f104a195453d4de590422edc46d88710eaa0eec6f24e178a7e115c30f88711c1f2c4c6d34e039baa380c2798e0f137e27242c78e011636385628c84291371384e6d38e1190ba2352707c4f31baa1c747028a39146e3804706cb1b141610a462085189c170b041738c3301aa03341b983750ee61d143c8858d1b753816279858f1c0a215c43985410c3e18841818183063a192404a81ff09e60b043e787d10e12219459487ff0ace15946288c330266124c06983751c1306c4703c7770f91381627982c11bc5380e6ea8a2f144a26f418e84f103fe25f44a289071bfe380646a8da69bff0b0458d8b7510ba0b9c619864d0c9e0354066837514f61e346f4c5a11b7710ac28c493f9b761d9c366893f143e271451e8a2b13de276c27982c10c922a5249fcdbb0ece1b346f4893f136a27ac4e5832b1bf31c8c45d8aa7167d24fe49f8a1b1376285c4e88df7865613e46f3c2c11bed24fe6f389b313ae1c7c45a88bb11662a9c5388dd7058e24fa6f3c2c11bce13cc6fc89bf14620cac6fb4df989e60b042c78df9121e27044a6832b0e4622d445988bd1636210442e8bb710ee1954328865318a214642b285f10c3e033424c8dfd88e637ee3b9883c9bf30b046eb8df79be21c8a6fac2c1065607fc3918bc7192622d445988bd0856108c58d8b7510ba2edc43b8c5105c6193c29f861f01aa03341ba8039012a29da6f9c71f1be3378c45a4de79bce2f2a6f4cdeb1bd227a42f089e69bd337a46f7c9d51bdb17844e94de9858237a445a8dd89bd728642f08a169bd3379c279885d0c9217845184de7944e13c46f1c64910b936ee6ea8de3143e245c51a8955147a28ac4f789db0b1e13cc1608dbb11ae235446d884d0f9e210443b8de718a1378e6f48dd51bd627a44f2893512da272c4f3858f09e61c7c58f88b5116622f458d8841176e2c4c43b8c510ace15942a087550c3e03540668de29bd737a46ea8ddc9bd337545258a411472247c4ae8995139227cc5118a2f13be07fc27c871f0b1e0cac16088b519262c6c5ba884110ba10ac211851b05c6159c32780a302ae0dd453b4de78c9a193c2b386210146055c0698a7b026a1f140d84de589e6163c30f862116fa1e4c3e481b102aa05742b3851b109a21926f1c189027212d414c8de18f7e297a6efc4f90a812dfe3108b7f0b4229fa6eecda71bb7235c5b58dd98e46375e1928321136537566ea85e90be628926eaca390bc228ba6e9c2c70621374612886b49b9f28d42c98a2a9b9b227c35d88aa9b9703b41cd82f89b9304042a24dc7864e0c944cc4dc58e1a14ac20885889b870cbc021823c9b8328e42c98a2e9b7f066c0e44dbd854a0aa40f84dbb93de369c5254db984be1aca6dbc4d30d6136d6030805d0bb2319a6d9c1a5021536c66d3899c845f19441174daf9466164c5144dad9b4e27826d5c1a1029d036e06d89869b53291c35d8a409b4f0ee43aa4cbd948232f44e44da5810a18526d1c02d00560bea309c66305a61c5a307c613010e183a6d0c08300fe18526cfc5050cc21c5a6cec1a50219366e17c82ff05a6084a025c09700953666005800d05b5348e5188593144d257e08089a492b7255c2ec852c92af14cc0bc852c92a70b542838716929f09dc359494b90da164c4584925802e0b54492494780ca053a4a1c02d00560bfa49fc649044624ee42e8691126f14f418a49338d6624be34088d383c6234a495c1ff15bd249e2b886b0924b039448ec2fb05f20a0410948e983061e62471c43b0a59) (ReplayFast.packedGroup 6 0xd3273dc043047539e632d86809cef010c2334e5383fe192436d8e529ceb0e7c3a14e7383fe2b946194e6f83be39bc3e4ca4d0bd21f244e34e6f984239ba738c29316c539be482897b17b227da736c4d3196d39ae4ea89d30bca369a734c6970cf5165e2cb8dba9ccf106c28e4e658b4a168453e4e63865638ce1608e329cc30b9c72fc7030a2a19c272ec1f503f630da591c0d316462ffa72dc4f509ee29ea718c6971c612a66279858f153139665bd8c329caf38d437b4e558a021dca729c67114be128453e46cb8d96015444c4e5183fe329e43e8b750ce2329c1734e4f818a14ca726c8b31626392e3678a669c93195c723c4ff10b939160d886249c870884720c21d14c138fe3678cf399e61c8271ec5911c77138430f4e39883619ea71acbe309d938ce1ba81fb05c5385634b87308aab2a9c46c8a6688af115c2e88740897b140427f813514c1115e32d8743050209ec34086b30d6e10d426a8bde868f11cc41c878c83bf37540ef8667068e115c5108a2d146e27744ac891b149a163c1608da7092713c446b88db109a2e7425e87ce88af199c6ea84570926292c51c891f12ba27245118a2f0aaa277a249c4571baa124c4d989db1b4e235c5b5893f864a1c8a249cdd508ae385424989bf146a0cac49f8d969c2b38544de44938582199c6d384f911ae236c4268b9d16d61f3c43b853f007238cc391832b137623bc2494e338072287c48b84938b1e124a717c743158e38ba22bcdd508ae288c4ef84f105821a5c7188a470ca232442268a148f630cdc502424190222194120834a88d72104350856488af199c6ea86971c6238cc4ec89d113aa274c278858f1b4e235c46a88db109a2e7442088770a36146429f85410aca159c30f862101420ff4235813308ae044421780d70f6220aa719ce311baa38cc71a4e378772374a71ac2c1142e28a42788e0a9c670b047188dd509f2382c3e489c29c63196c3a087430cf612bc717c17b0ba937d657a87509bbb034c2c7851a868f077c6ea8ddd068e27744e38a4d0f93369c1dc831d04461f221a3c3471be9380e0f9867c868f0d1c70147c994b6374a1a3c7c9068d38b634b867c9c570ee454b4e29866e1ce23e4cdd50f9224226fec3b906251f263e48dfc9c171944367885d11aa1d423e4c7c90c8e382a713c82111b6369a705c4f90d2e19ec20d8e0b089a14fc42d88211066236c22e87511c3b137436686f69c1727d4480897716951f2627c82c10e3a143c648885d0f9a1f4442b887311aa1fd441185410eaa1d4418187c903e61b3c34b867d089a196c5074ddd9baa377451689dd1492271c52684f905820cac39188b5116621745898e1c9bbb380c6fa8dd51c1637744e24e0b9baa369c46b8b6b12fe382c5004e258a0a10d420c4e2389da1c0270ec32b0ea21c0c39188b3176e386e342853e9c2b28ac1958dfb8e4624fe70788b283bf183c1a081df127e28fc4fe8911130e2d2a49fc60f0682077c2878dd5127e37ec5168a3713ba292448d89c7149a13e44bf81ff1c2937ee7018dd50c9237ec4844e13877a0eec53f4dfb858213e43e688b31bf6292c4bf89c89bf70b0427c8e1292ff0cac3914909921225fc6fd4e15916a22cc45e8b7510822edc58988770a7e15043e487549c1724644c78b4a927f375449f890912fe28b46fdcb4b13f11dc63b882b0927f24fc6fd8e0313b9381646b82c70f9d380e4b588f5169627326ffc13714ed37ee6fd89c71bfb23c44b38b4b136d37ee16084f90e3a37f46ff8e03149a2e1c46b8dfb0f9d380e16084f91c0a217446a8e029c0b1c746fd8e038eaa37d26fdc64b0c9e193427c88d711aa2e74420853f0a82159c2b28039060604dc6fd8e029bff0b0427c850f0c921f343e888710fea20846f78dff0a8138062a68e009bff1c7418181ff058213e42ca8591063a31640818c3305ce03641ba8df78f5a1e423e4c18f1bde00e41dd8751098a1e4c3cc87af0f9237fc2b38621026637da6ffc2c10b2a16443c6837505d230cc050832901b137f66fe83b9149937f61dc8df49bef0d0c0d88329186537d64908997169628126f7c0950122188a49fca37068f24344c18b4b13f5077e1a381df13d624fc4e54d1b857e217249fc649057e27944f384f313d2163c3e688491a35077e0ef8deb127e379e51885e1144d24fe6f782c1076613c449f85e1120e25144be89bd145a07fc705493f85820ecc4a48a37121626044df893f03fe200c32487cd10921fd4620851908463872121c97f002a0044009886c83bf077c1218a1b147a243c4e0894d1462275c513855586560b04278858f0e4622d445988bd163621745db84bd90ee14fc249ce190c3d090e12189bb142e27446fb8a1e848713c4121849313b6274c38f88b5116622f458d8bb710ee14fc70d8540892713c42498907128a25f44de8a2b03fe0cac3918dff1169124e16084f10926271432484b58f9a22cc2aa44938b1e13c46fa8e04848726fc51a89d50656379a0efce151436243c4e0894d1462275c513858f058213c40ef8b1b1082217428d85190aca102c0668495048614fc5db88710c3e12d46fe4009885e002441542438b1e146424a851b019a102c4a6890f097a37f20efc4f10582163c4c2894d121e215c439853f0a82187c31084b70306124c3e687d10f962124411851b0a32159406683fd08ae)))) (q (q (ReplayFast.packedGroup 6 0x112426f845c8c3716344ca895d123e0b046198e3305ca07d43ca80c50fda14c429a854d083626c450a80c700863afc27d84450f4e2bfc1a8845f902220c45ce845f0c3614fa57fc18b1d711e9e148824b1d921a943d387d0880f30143dc8d710b1a169c572837914460b046c18811132a257448f8c331c660b940fa87910f2a03143d687ed0a6a106c3918a15116a22ec4198aff01b23afc02184630812101c42e4aff8146029c1a8885d05223b22434ceab0ab6077c6e289bf07720c744c0890b12920b041bc8869119623143fc880d16260b941a687530eaa2d9c0ab80a30db606345b1486985820de43dc84a315fe16bc0ad8165069a0b943fc88108b5f16bc3bb88689dab2b941724dc59d56156c16081df06f20ee476a89bb1db60c6c2f4875511ae23543fc8b6b118e203c3dc834d06961634097823f0e3e27146e28ed9863e26626e2c5030a9a1cd4298852d0e161c3c6e280c501be2fac2c488951db20ba276ec01311293b6e477896505820de473e85e90eaa235c46a87f9118e203c61982e50f720d341a5826b03a2028c2d387910f2a1ddc3ea87ed0f86081409d86bb00e6092a76ac31d1da93b6626981f30c2a07c4042822a9daf004c4574ed58ab60b041bc8e7d00ea232c46287f9101a2c4c6198e3305ca0d341a587530eaa07d405182930bde04ec3e187eb0d9e092a03ace7d05820de43dc85a715fe17a43aa88d711aa236c3db87f9101e21dc57e82e5069a028c6f78a7d00ea1e4273ec2c106f239f203aceb9108a1eb403a818903020364311811b0086138a73ecd71119623143fc880d1cf93b4e6b88a5d1acd2bfe1608afe9bef37dc06c4e3b8b4e38ea768c0a109fa1502765ca7d1d96297a767c2b90e013b363e38a5f0362137c3114ecb8bda2dfc5be85a71c12188a764c6a304953b1e011802102020462762c48109d93b0e23389749d831ff45b681189d7f30cc7198ebd83ea29da75dc4350a593ae61608e3305ca1ddc05187c302753aae0ef8eab14722724759c31d1d653ade0c286209d67168c3dc88cb0ff221344ca895d123e0b041bc8c331d0238cc17281f5019a13c463087cf080629ec3c6842514293aae16081df06f20ee4759890b13023aac03984f10bfa3ae43aa4eab937e156c75b831d1302242c16083790db63aac3a94eb7937e156c75b4eb991ae23543e788c7101e1ee41a585ab0b5a1a8c0ee826d0f2a1fb41254eb79292242c4c0831d05820de475a8b671d57235c46a87f9118e203c7408e330f720d342d58eab0f7a1e3275ac2c106f21e4c3cc87c31d6a1ee42d585ad0f1a2bfe719826d15fe1fd275ac2c1119623143fc880d1d560d32759c5a31d631ee4757c8c51d5b2c4c5c34eab85823a0417280cd02752a3627b8a8c9d3f2a9c3e5476b8c921daa5afc5fb16bd3a5e262853e977717ec5dd8b9a96ff17b474b47c98f323a7c52f41df83be1f245bf4ea98c962762753c64915a52dfe4ee8b7f13993a7e3c684210edd3a2e327864d0edd2dfe4b588f517b11f260ef87c9146e2dfc4fd4e7f8cb639be3678a3296ff260c4868bd88f932dfc3e44bd789ea13dc3b7461d8ffa2db459487fb10662a74069804308523a7430e8bd69c1f106c33f4b7f9cde077c5bf899712422f645024b7f9c1e2dfc74589c51cfe293a745cb7f1c1e0cac74f8a009cb310a428e4b7f9c1e2dfc73f8e8b1d3e1c8c45a8b751cb13a96047809304793a8e09785849d3b10a428c870315a53a66146829704693a2e2ad802503ea07ec74f8723116a22cc5ba8b131d023a8c7528e991d3a1d3c1de83bb17361c8c45a8b1b1d153a96470892317b13a7639188b316261d542f685ef0ea622d45ba8e81101e2c6c0fa802505823a740fd80251cca1b6c52f4ea391ce02345ec4e9d9d2a3a7427a85191d43100c42e4e9d8eea1dcc3e1879d02763a7274fc919131e2f6274ec29306a53a6e39188b5163611bc2908e5b08561e3274cc723116a2dd474088b316262c6c3a887530bde17b41dd8e8b8f321e7452f878d1cca108474a877296ff383c2ad89b71d162dfc2f785ed140225c449c8a670e9e1c8c45a8b751d02203c16087430e820dcc2c6834d069639c474ac4f7019a11ba210c4f5084214625bfce8b05821d541de83bb140225c449c88fb0e4622d445e8b7510ee3a047198b7f1d323a540d84e998f8a1f1c3cc8e651d2f2df430f4e9591f624e44b880d305ce07d474a4e8b91ae2dac3918a009c1f3a2c18e8e0e9d0f13bc3e64e0f9d163a1c74b85e90e860dcc6198e0f0fe93a5e0f981ff1d2e1d0c3a0839f0efa2a140178d1512213a5e0ff86cd06821d0c3a085c3074e09fc4fe86970df13a563a1874106e6163406982e50ffa2ca443b8bff0a42188430f8e5b035e12643c64e878bd23a2c3a888d70ff238cc74383bd0ea2235440788d7100a0b043a18373069a3a4e0c483129d0f0ee42ad8e8b0ea2235c46a880f0ff23a041608afd0e860dcc61982e5069a0334069813b0f821f0c3de87c503623a4c1cf88c31d0e07d40ff81f311ae1fe41608afd005e2384488877309ea1f3c32386809d27236c43b89710eee16843104e919bde38243104e8f8d2e1cca746c66304aa1aca745ce7f136d3a2627885409d0f2a143a04e8582022662741c4f10f9d3a06160837701aa0b9273fc8f112ce2f6201fc015002200fa73ec2e502ae) (q (ReplayFast.packedGroup 6 0x13cc6ee47b1940a285422687b108360afc18d833713622724080822300860c5441a84629eff13c406988510a393dde2f38dc88f631ec47bb4f7b86262a3e54788029eef1c3439689b11eee040415f831b1ef61fd45388315044627227bec70f06d60dc413d83b09ef70afc395870b06360b9c0f9867f148207fc4e44f7986d609ec1b84f77818a034c2998a2284930a3c0eb82489eeb1c141714f738336071a7b8c983002600444584347908221742b3856b08161a842fb8497068d3dbe32782c310b93db601c8a7d1ecd3dae1bc859916430b94590851a9ed30cc43d14f678986064c52f4f6586260a5418a4f6389f611142a14f61818e0b141724b558a6214cc0bd8b549ebf19e42584f5d8026005401e4f5b838a04b27accd9d024d3d5e2fb8b9a9ce70cac7394f55805600bc29b4f538e0209f433e4ec3812a023c7614f5189d619127a7c4f30acd3d3605980ee9e970ae437e4bfd856208d2557c0d317fa2abc1724f4983a209ac1254f4783aa08127a2c4f116ee15027a0ce0315bd3b0640888d71e810086011802106062bf476088ea9e871eec42f4f4186961a7c3a94f3f8a3a3cf659487d09e77071431f4f3989e226ea79bc5f313f13cce7998a5e9e6b140c2d985309cb3034c72c4f339d161f32798c76d173a3c42797c5c508753cb6590851c9e57230c6734f298a921cd2793c1ff04713a9675281ff13093c96212845c99cf2f8432d8f1e83cb07946734f23805600bc48285c70a6d079604c809d03ca1912790c5b70e813c7e016802f0d013c7601c80350a853c6e3c380469e3308f411c828905613c5e02a88469e2b06f41fa4f1396fa130c2324f11889a3c3e34687030a7d3c362d48f0b86fa1cfa784c87519fa38ec3c6428d851a0a5c11d4f078caa08743474f0588223c0e253843a9e0339ac29a4eff8cae1b2277ec4f30a313bee32b87729df311147764ef782061dca77ac28b04753b261db8a5e83bb07747644ef388721a0252eca5d0f712fb61948bec9de329741724eef8a06375264ac6d9089632545cd4eed89f614fa775c6c70f193ba607b8e889dcf13c429f4ee5903e21c2719c32915ca38cc53e4ee39b561622755ceab0b05186e2d1861a9dc31a04769c8d30d6d3ae60c183129d6b198c38b4eb38086118a757c1a101853aae0d085889cfb06c4738c62309361882735c16b016a03ba6c1c16b0a6930461608c109ac70b04172834d069603340c68e7083bf1b340ef4c1186ee358a572c2c106ee30420efc23f0d6501d60ef807513be26cc4ea8ae513a6164c73588d711aa236c40288771b052b9603a81df13be27544d9855b15ca235c46a88db100a203c43b8d83058e0ee473e8e9386f609b41a54e7d8b4e23cc4b485a90f1a1ef41dc82c704460c64054873d069939161de83bb14bd360e463873f06f60df42f48d8307720b1c703c323153537f61dc8b389b0725a447982c70772088c18c81050c42187c0d8849d1c0d2b9603a8ae513bd35761638dfc980b1d541dd83bd0e7e187c5bf837b093a29fa5e0c723116629c459cc2231ba52bfe1118b3895cb2f0c4ea48cf8d621e9e25284ec89c325ac0088015002622920c0cb7f0f323b2c3e2849d1c8901d60ef818100ea272418e89c909c2288c6e087b911962dac5ce88050ff228bc160837905ca03143918a4b1baa1e9c40089b089c33acc51c40758302077c270831d00e921a646387b88abb168c6ae40758302077c03a84e1937e26f422fc3b9031101d60c082c103be0de403a8a250772117c3fa87ff101a2c4c467834d0eaa15743dc445f87720de46198e3303ea117c51289811216252416083790f72128c2cf87911baa1d5427c88d711aa1f3c407834d026e194c3b9445f918a2c4c6ea8754880f22d4459880f16260d342ae875480eb06040ef83b9080e3abc0c4850f00e9101e160837907720624483894512fa285c2d187b9118a2034589834b0ea61d545b382930bde3ad20c4c5930bca1ee45e08754830321a44e4831d1d5621a451185031392265448f8a390ab60b040ef8379080e39f40c087f50ffe29c440688cf069a0d2c3dc826d0b4e1ddc3e1831301530624054813a8303288c0c08a4b1cfa265448f82c106f20b9422f88cb118a2014418880d069a2b942708e931d712b9605180d90f521ef418981890275117e1bc82c105ca031473e899512ba247c3dc858d0b4e14c429a854d083626c450a80c700863afc27d844508be38cc3ca87ed186607d4160834d06963ae4039818d1d9232420c0cae50302186e60287b883030de416082e51c6639f44ca891f0b4e360c3c888110f5a0d343918a151d72028c45e8189030203645b680430235101e75588691446140c4e48a390ab60b040ef8379080e292c30d88cb118a1fe44028831101a0b9406287a71362138476982c10ff20b944d880c7139230cc0fa8e33132a257448f8aff0f2a3afc1a887ed0522092c32b84fb0f9d138650a804309c23b7e22684648f4f27242a6804b140a0cdc09480f7198d186e51189c90a06101c525855b06f21ee46b885a70c361fec3fe8833154e2db43d386c30d8e291c520865b0d2e19f446986b3142a1b3476dc44d1a151e9e2c68a23132a257448f8a7d0f4e26c450a804316c60ed452f8dc589be11242324b63831e061408d47a7932a25742a6852d083628541db83b514be) (ReplayFast.packedGroup 6 0x3400583f107e60abc31a8895121a07fc5bf8d6b046a087c52f4ee9801a003c0058943008e007457389211182189c457802f00561c5429a858d1f42171c486871f116622f458988770eaa18841d981ab07e60e34745c07511f12b9e4a18ae71b3223f2573c02b0016003c0068627115e250c452870f057a00a43b187650dce1b9436f808b122a19440cd860d034a21b409284f911461f341968ae69b330f246cc4047801e00340058627115e250c4528321001a002c0078943114a3ee445a8b75057a1c4c017802d112a011c1b982e303fe3ba2023c8fd001a002c0078943114a3ee445a88bb0fbe225402383f1076622cc53882bd152d011e5ba8b1b10fa003c006800b057a1c4c47388e1005e007c01682af0d0224440ff82e305ce08f41b980d3019a035472f874311721b1c42e8f6f0c9a3a2c53d87890f1a011c2d58e9c9f73003c006800b0c4e1c7c4574fb5834e06841b64fa58c0e2aca4a1c94311f93e8638a802f0056003c006800b0a6a16f42e3886d0bca24324a1cfa11f4a24847da800f001a002c31388af12860dcc16888f9073a22e45e5800f001a002c38a88c7101e1cfc1eb858d025e319c2c289050b3221b27dac2d111f2003c006800b12860dcc15e871511ce007c2ef88fd073a22e46d388d711aa2e74463880f1d261cfc1eb858d02b6128c633878d120a1ef42cc80a91d113e963878fa50eca1d8437386e501160f3447e4fa59f42250c387805d005600a40058d9d1f4a30d44768129024a18bc7c783df0ec63ece37386e5011530d6007800d0016189c45782bd02020c9c61a4fa58bbe003c006800b0c4e22bc15e802b005218340cd886d024a13e44518c5902020c9c5714fa185a223e4007800d00161c3c015802907660ee449087630eca1b9c37286df0bbe022c48a860d03360694328886d024a13e461288a29f3719241118dd3100e1f7c4198aa70476119c34782af09ba314a7acc64d0c9e29ea30ec1ff0c3a0b9a796c42915a60b9c3818f2c9e87088c11a4c3b8d8e19343278a768c4f0034005800f0c4e229461d8fa5120a3e6c45180d309e23d644808895008611340808c1d1e8604627cdcfb51f351dae34b876b12213e6e61d854f001600ac014812d025206ec08646278c4e30ec01580291f3623b42a78fa1066a3d6a7d2c7150a9234727cdcfb9001e30ec38782bd0e26018401687350a9224144808fb309e219242268f938fa2208460e4f5980160034007862718761c3c02f805d06363d6447a82d112860eb45bc854f11460c8c4784f59863630ec0158029063e23b42a7812d038a23f2313c6270e81317627880d318ba3162313c00f001a002c4548c3b0b8e2414005800f001a16dc4368f931f36244418d84f10b1a1c3c15e84290a3221245388bb71eb21cc42a78627114631642f989210eca0ecc54d4f599876171c482800b1f263e6c488858d005600a43978fa50bbe18ac7de8f5911d93e962c68c3b0b8e2414005800f001a16dc4368f9b12221c3c27884290a32212456c8649089a2a4c34685f30d9a1d844904f939876171c482800b001e00342db886d0b1a1c3c3898061005a1cd42a78627114624047d98fbd0be624847d28f929f7b13c42148c730a313eee0968129032e072a61dc00b001e003461d88b9001e003400588c11f2b3e543a14fb9866623f27dbc85718b13ed619b88fc9f673bcc4884fb1844622527d6c08907a53e96387876506aa1d0a61dcc3b121a0174030873b0bb23eb42ef85e91f4a24827d7c3c90ec93eb661d805d00c21cec38a85dd1a3a003c005800d0a9a228c4808f1f122211343248dc910b62a9c3488fab844623c27d4c88f104237227d3c69101fe390a7d2c70f0e2a003c0308ac1177e1d9437386e5091a022c7d1c19f0b153c7e3898f1e987730ec47e476b801e003400588950ed624027d0c05f00ba0b4419a83ad12853e76215842314ed3e6e389800f00c200b47794ee98d02244261dc71518ce2414005800d001e3e6c45c890d1f3a0dcc61d88f505a223e44808f9f119623147748b13178624827cfc5a30e7d3ba6278870f001e00340058b9d0eda22542268bf70446177c62b86929acb1f344624c3b921a1c546338905001600340078f9b11723e741b985a30e1e0b7416d835d06aa359449087651876177c19b8c6b114535962d185e90e7e31ac46588ed173a3ba46b24c3b8e2a319c482870f005600a4007806100161d943b185df1b3a136463588ed024a06e404586110dd630ea7cec5a30e1e00ac014800f001a002c7cf88a505b63e7449083c90eca1d8c2ef8d9d09b231ac4768337024a0fc40dc82a101153e7e19989429f3b17a42d1800d00160b7416d8c6b11da0cdc6b2810d032e0f1c1f94d658bd2168c27888e711c200ac014801f066e04940d589010c4221d44398871109a2e744638b130a3214fc39f8d71170e35ac212844904ea35927cdc8fd1f2a1d127ccc1ab0c413e5e26985889f2b0034005839d071a0b6a7c9cd9912860e7447e4f91801e00340058101062620244108c591d1213e400e8c2110d93e3e0cd81ca9def088c3298ef706293e3619a8f8b81d60be27c4c5431f0f2b243484f85889a010c3488ba5974a11927c1c44f08a229821d2c3a3074a01a256ac7430e820e8c1d28ad495af1d0c3a0867d02f62b5a7c0c8890d2137764058708906b))) (q (q (ReplayFast.packedGroup 6 0x3dea28ac24112420ee41638515001e00340058895066e228c12082c70a46003c006800b112a0904163802f0e621c2c080867b062624444018b751255148e1bc802f0056003c006800b0d2e1dac488801d125614cc3248e870fe914561bc802f0056003c006800b0e721dac00e85330a1b1c3439a4029805600a47ad4241805600a418d831f064223b448c81898a9e3d6a045c05f124223e41dc800f001a002c486808b114a06244368eb1001e003400585a30a2a140c00e408b80be248447c83b9058e011c47388e10056003c006801f001600b47dc82fb05fa22bc18d83730e4622d445988c7101e2c4c538873f1e1a3a4c1a58d6b16ce0c442d3878d051e1e6202fc04700be00ac007800d001600b47d98fab0a1a22e429183b307920f2c1e682610116090447a8ae385f60f7417e42418016003c006860b10da13e4303894b09a623e42ef837904821ad44554241858e239c470801f0482186e32887ce8bab0c8430d447187fe11c2291c00b001a003c28688b91f663eac3cd88af1b46177c023802f00561d8c3868725116a22cc45e88c7176e21dc291890d0a2a3f5c30f88a5057e3f2c43c85d50c1a182c045828515c613c439f801d06e614d42b9836a95c70034005800f1b461c944598fd7114a22d42ef8fc48bab002c006800f1172243428a8b1b11c2007c4368db509f2241442e8ceb1c3214fa291c5df001e003400586031fb9144640583148a1b14347df88f08a1b3ecc7d5800b1b3a177c007800d1f82229415f85d5115e1444277870d0ec60ecc1e583cd0116182c2868523114604045718c588a4700ac0148fa10e8a148c09483e3024d3e86015802907be0f7409245d5801a002c0078fc1114a0afc2ef805d00c21c643b183b307960f34045860b0c0e3e444768e011f9217541ef87448a230034005800f1f8222947d585df005e00ac39288b511662edc7ef8fa101160a142888fc5976e0afc47388e1003e150429f810502063e0c32a885c9f430034005800f0bbe3e847e24fdf8bbe003c006800b0c163f7643684f91f8b2fdc4544fab9f66003c006800b1f8a229415f876707662b044578da30e4a22cc5388fab06213dae2798f6a9fb70cdc5674fd98e1a1d8275bc5eb1d6d3f3e08285409f972434007800d0016186c3dc801d0b1a252c2818c669f8b011c015802d05f60bf41ee87669f673ecc7e28fcf11ea003c006800b1f9622bc7ebc0470056003c006800b005a368c17d82fd06620e1c44a88a311f21c8c1118101058e22cc53883149fab1ddc40b83829fa718342c14fd18d1a1a4c3298aac9f9f3ecc7e2800f001a002c7e588af0d9a0c8439288bb154e24042268fab0d253f3630487649f970f34007800d00161c643b285df034a066c7e488a318b2217c4058101001e00340058fb9114a0afc18f8fab06293f260158029066e04927b5c0d31ed53ee6023802b005a3ee27e2c6cd1f6605fc7e28fa11f8f0f343b24fc58e06239c007800d003e002c38c88af1b4613f427d872311762a9c346868f08a2298a7d0c00f001a002c3068fa09f871f344594fc1808e00ac016839d05f9368e023831b0642368a7dfc04706360c746d1cda311e93ef65548dd29f730ccc17d4fa189f221b27cac38706d135a61de8d689e3f003c006800b0b1a16dc43684f30a35126e24c849b18c13a6e0b3816318a136661ad82609a3b180c3b24c3594be2b9e1df8d6d0ea5245647388e1003e1d3c14c8cfd1a3a1882313c25d0d651456007800d001616342d18c670039144627c84f110da00742de8534808f23f4023831b001e00340058627115e1c3c15e85111242145437386e50dbe022c48a8651079a1d94306886d128713e462445158e1e003c006800b0ec60ecc6cc8331186a228a288c047001e003400587150e2600bc016894318ce241457388b90d0223c4488800f001a002c31388af06361c8c45988b516ea2c6c15e85110f9a33ac2d685ab0c9e193418d82bd11ce238400f873d0d8e19ac334878d05c6147453d88f501920cc44764511801e00340058627115e1c8c4598a71116a2dd44638b1b10fa0af447388e1003e144439f86c70d8a3c7c337851505ce23d416888f906fa0ee474d821b1ba53c7e38188e711c2007c290867102c63c7a288c70311ce238400f85ab0b5a144433886c71e3f07dc61b4ae78e82250e2c6800f001a002c023831b057a239c470801f15ce22d4459887d1636231c4a189051e3e24447ca88b90e7e09d43628ceb1f4219bc29081630f1a396c0fb88949f43002c007800d0e063ba656988a899d72c6c42e86690a312b9e007800d0016189c39188ae9287003c006800b12863e5445c494396261634007800d0016189c457804706361c4c017802d0e4622d445e8b6b118e21dc39f82750d02244435d86c511562b9c67589430ea133ae40f8b130b1a1c4c47388e1003e1b343a782990d6211a4675890d0c422dfc67e8d1d830a29fa675c58d001e003400585b310da13e42b24ae7801e003400587551287250c2d985f310d9250e2f4890c808f003c006800b0c4e22bc38a871311ce00bc015801f005a250c4528047003a347429a858d15ce24844608ee911721c7c45a88bb116622f446387df162621dc39f87b904ea0dcc1c088790d02244435d86c5064222ac53e8fa107660d8467587529f43163447388e1001e) (ReplayFast.packedGroup 6 0x2b521d2c00b07493cae0058f5c95af002c56b4b5580162d5201fc00b007d2e560058b9488af002c22b4081801602026d0c00b1b4101fe005807e807b002c01e40838016020a2e8c00b0ba1173600585cc9a4b002c6924b4b80162d2a1d0c00b07412f660058bd8950b002c5424a8780162a1a034c00b00d1318e04e809918c53c8e0bd816f06d93c7e2f987509dd3129c2454d9984f6366275ec16d029d3ac613c82609d5b10a46494e8b86420afc695cd2b0e413a1e10982fc97c3002c5f04e418bd2187a6d1c1c70c81354e3248d531ac6368a6dac543098615026d1ce4314be08d41388a7c9ac7088474c868e8c3b150430e81169aa707f40fb8a7698e707e416182e6973f2e7c28e4c6989e22c9e069874494bb297456f474588522c9c3a24c67889a13e42f0853e985f03fc2fa8e88983f11342148eb2920b010c4824b7d8bf21d52067c381019e0baa53ac5fb1735246627c89188e8b07fc3a2870515a5252e36787529243107c3268670923317cc2a0491589d21bda488cb7d09c924363c38044920b111c23149018be61d5247ec4f90bc2150247cc4f10a8523d62c188f189b21ac2473c6e90c161da20c3c185030e1d52470c2cb09ee2172428c4b709c920c631284b909c51ede20e8a768c3b06ac605451588461462205c58d0c7509062cc873e830313cc2cc851a8017002c47e40b189861a32045c2ab07b1018612e83cf06e1017e0fd8ebc80bb17ec224853e808f22cc5db88bb106611345fb845d0bbe137431d402d832e043200fc4230ee5003e06984f11efe0b943fa87fd176e2db460f400d81a62144600400b801e0034005808b003e1452015c4f3180217cc639402981a6187200fc00d0016003c016808b016224645ee88a500be2484023873b03020074014890d0056153445181010bd2007c63384ef0a061504436894b10ae2e74463884111ae00be39f83730709007e006800b001e00b45ee88a50e7600a4015854d11460c7c48685e912020afc2c68895003e21d446588d71c762dfc39f8b8718460dfc48a401f808617a408088e711c2007c3db880510622e7408c876b062a3d946e285411ec6029c720402b80ba00bc01580610a663d5428185d880530afc470802f0056003c006801f001618641208549005214cc7aa8f35114613bc2c6886d0be6040444a89010086316442b885f16ea210442e87bb1016359c2b385650232046c3b583150816028c0d9821b14e923b608c8c2f0629205e2268d56830302c448c8181122200bc0168d1483030034005800f005a022c058891917ba229415f81811106221459487ff112a0c740ff82e701a623b44808429102e2434414c5a318c1205e2a7802883030034005800f005a022c058891917ba0604452474583fe3cb20c0c8f10c92003c006800b03fe3ba2058c08b008e00ac01680b111ea0e1c17e40b180be2484045800f001a002c44a80b103022442158c6d50f310606190872111762a9c017800f001a002c0168223045e1d12058c00f001a002c05888b9071a002c006800f0e8622e2058c1ff06420afc1a088e7003e1c8445a88bb116622fc43e8b750fbe2c4c53886c705ce0b8c1c086c514fa1e343c887f10f7a20a4297818101a6031c09c80b10e0619c4200842d1b86354c158452f87820c4c0c8875483030c840ff82bf0e4222d45ba82e307020b9c1a087bd102e06041a3c0a3027106061908721116a1b1c00f82bf16ea0b8c1c088e70d8a1e443d688b316260b9c45e887714e223841a3890d0a5e03640508f65030114be43e852e868f21f41a3852f9cbe33aa1a3c8ed11ce00bc015800f001a007c005801d01b2152c053834710da16cc281852e902f0c840ff82bf0e4222d45ba80f98e7a0b8a058c2bf11c2007c42e8f6f0c9a29ec07c80c701611dae1e080fd06251d1e63485428e8b39e4455451596a222e2222c5030a690e162f287550ace0ecc097836a843f0e143bb88168117017c47c808b0a2a1d144768921001e003400588af11723f0445283210e8e1dac4868b37001a002c0078fc1114a0c841dc82c711ce238400f83130622240444a821b043e13c408281030e4a22cc5898bb7120a1d5c29f84c5088a2982482c00f001a002c2f98f2110d91dae1dc87231d5a22ca3a3cfc100ea002c007800d003a152c79147459242002c006800f115e0c9c1dc82c7166e3ec418845238c92324228ac00d0016003c04588b91f82017c4908e8b001a002c0078fc1114a23e41dc82c70482145429187450a9e1dac451886d0202034c3a3831306e62a3a3a2c00d0016003c7e088a50a2a090401488a301a624143e887cd16521fd417283731e3e1d12482c00d0016003c32888ab1e561924488476b91f20ee4163800f001a002c2a788a30be63e42014c3370051148e2788515801e0034005801d0a923c8a045c8f900be022c28a88f50a463ee448c452380be145447a89211b460ee416388e711c21c8c45a88b316d6203c5898a710ea6369c5b38313062235b40c880770fda0b1c1dc8e93008e00ac007800d001600b417e8373112a0d2c10d8ec10495145630c8921001e003400582410a2a22bc1bc83b9058e239c470801f0e4622d445988c716ea203c58987b91d261d4c6d38b67080e30442518d630b5d1456120837912420ee4163800f001a002c28a85490a9e2414451810101a6)) (q (ReplayFast.packedGroup 6 0x23415f876b1869219e4b9838d11850e761ce897b11c622cc5db8b13012e260c2f48e89170e0c2c2788df111c50e7603e807b00f202642708057131e0c8404b89830bd2015c4c788e311662edc4bb8ef90a1e043c45e887714e222d45ba807d00f601e404c84e112460234472896703fe0afc74582e702c63b4406c87a90f5629ec10d8311077e0f04766409980ae263c5e5839d1326223402b898f0e3e22ec5538099167e259a04cc0971306015c4c78973013225ec38f88b3162601e403d807d073a264c63d85930486140c2c6884101b61ac4359886720021d546d383b314d225ba63dc973073a264c63d88e380ae3fca04cc057131e2f2402b898f073a264c4b980db01360264471838705a231f41f7831b12ce1c8c45a88bb10822a9c35d898b06d229a443386b1167f1b3459f4867825e025c4c1807b00f201f42348fbf10ce090a63ec097130630561d98b8691c70e744c980971306015c4c7896f1ad2168c4b9874d0136026403d807914ce369c1ed85ed11c60c6c1f7837316e3335c39f48e387720b1c04b898300ae263c491808d11ca1c8c45a88b3118e203c5388f0d1d2635b43628a7e873b25cc1ce88c38cce30543a4477d862a2dc411c4057918625ec4b980570efa1d3404d809900f601e419983f718fa0fe23bec54d00f2025c4c185e912ee11344b1807d00f613846458d5680b70afc6c3405792ee199c4b988c312f6113404b89830bd21d3403e80790c2a19243be809b013201ec02b805b11c6404421d85050822160c12184f90a4632444b582c7066625bc1c383f8a02314dc296870d201f38045bc80ee91c7006428388e295b7006407748c395b6230c4c94cef89e21f3256dccef12e6025c4c1807b00f201f42d1900f06360ccc19b84e112ce258c15f81ff19162fbc56d8bfaa01f026c04c83f707f20ecc1b9900b996a1d4a800c097130601ec03c807d0bbe179412188670b0931c6251849d0c49219e244886697f7192434748d18e5214b2433c07900ae219c00b825f029d219e03d805910ce053413041e58bd22a6c64c8dc8823f13e42f98bf6812f047c04b897b013a026c04c81e50c8215242ef898f17f6180c4cb88d10e3d2fee04b897b03ca15244c7854b12c6027404c811f0c82177c03d807900fa090c27c8c70823f025c4bd85b3023d025e27880970b1a2fea7dbc755031e15025fdc97317f607942a7898f12ee1c7c4598bb70a1e027457885df17ed025e04b899717f607942a7898f12e640044c9871f18f7027404d8099116a22cc4638b130e7e0dcc37e83f50d9a0ecc3a94c6389e2324a62ac5ad0e7d310e2d584250a3130ae53186909853337c2b24097813a026c37e8bfb03ca25dc226854f131e13c404e8099012e1b346608ccf0d1a177c444888f154e190458d8821117616342a187250a3603dc18d80c502492fee4b18c5517f631ec4c74bfb9886265c0f284f112c640044c9809d013201ec03c807d0efa190463189770bbe2fec1218fb709e2036c58d88c70a361464120841b0852109420e837304ea261c614867b0e5e30ac2268655057a324262ac09d013231542ef900b0c81321e675842e98ab22cc5db84f1190d310e04e809b0132402c32085df18863152806c44d1f4e20b2621c09d0132402c32085df09e2235c5ce8c42a017143c0f2877d0aad21be28487168bff1de443785fe9d2f131c74b4b5f976e2c4c5af4a9f8a162a7a804c20d05f9401e46b884d1c721462802c0f105f9400e2448582a0031d042db811e835b06b43104fff813e219a7fec71f156219c2625c5bd023d036e06d898f0c8e027404d871f11762a9c625897698cb31944cb4ffb829a0dba7fccb0d0e453fde27c8d1a9aeb08743b942eb96ea231c1c08d7505d53fce38f898e9e2f037c2ac4d039e2e138a63fc84509c52fee03d807900fa168c2cc89830c06090a06dcd0918fe1df4323807b00f201f402d866717f63fcc4bb80c501b61134331866110ce03942708d0312cd305e55388d918452fee4bd897717f6262c4618c1697f7027404d86fd0efa191c36686df0d52265c3a089931fee260c5fd85a315253fde3be809d013219042ef8ff589e233427f9c7111fda14d27f8c413087d2fee3888bfa99ab05342c44c7f8e161cc434b89870e161cd43be87110c8e027404d805b12ce25dc7f6852d12f610a437e86cd19aa19c40ff8c7e9fdf1dec3a94cd590f62b6466a4c65813a026c35d8c649fdb104c21d4c03813602646014feb982a1d027f4c2c71d3d3f9e42e8fe590062a6a551c4f91c22240205ec0bd15453f8e095812d016604327f0cbb71626248c04688e5089a2fdc2a28f0f0e0613f427d86d90eaa1a440c78e4312cd3f7e27186229fbb03ac29849378e0e24da781ca591e053f5e4f98cfb13d93f2e0bc8bdb1f9300640784fc585a20bdc7e0c38f072201a27dfc5930bca15a27dcc3cf04ba1bac3b48fb38e161aca7d8c70f06d60dc40bd827b00d13e9e56c8bb71e1e14fc2a286d90e0613ec27e8fa69e1f2b645db8f0e9f57197c3404e5589fe39527d0c7410b9a3e5e1ca87429bc315b42b2818b02b637827c8c4f318913dfe71d861f0c42137c0af8a7e9ef7238416487729ebb015444c86c89eb719ac7ba4f5581ca03b40a84f2d8a063e5c5f54eed92c6004c00a80111145148e15f852295ab0ff4776400b8016) (ReplayFast.packedGroup 6 0x15aa840c39b073201a283ed07d0b0941fe2818beb20fb160c0a2848100d141ee1ca8d76a0f30c9c4cf4f738c8a3dcc31d50778e861d042e783a492d70ccc4b550758d9e33b411750738dca004a838c70d20e21b9c37280131f9b0f347e6425b84b6004a838c70d1fb21d8c0d386070796004a837c38b071201a2836c2bf114d41ae1cb839500d141a638886b2a0cf1d043a183950ba132a617b8ca905f941967aa82fca0c711342f98a08a0c31134648505f84a60da282ec6e10dc600427d8cfb10cc2198c44a4fb18d621adc15286e11db9015e02b8fb09f8b015c7e24fa180ae3e82005c05700150e9602b83a499cf015c6734ad780ae2b5a5aac05716a92e5602b8b9488af015c22b401380ae004a008c0570021005602b80148ba3015c2e845cd80ae17325a5c05716952f8602b8be08743015c1d04a8580ae2a12565c05715952b0e02b8ac280d3015c034505b84ea3f5227bc4f1189113d627a84f714c54166100827505c5415e02b85bf0b7601a282ac0eb02e605d47c587150a61414e32e865f115d3b5e02b80151dad343602b860b0c1a3432828cad914e230e438283149f83015c7e04edd80ae005476e4d7982de390a409c1a71af109be18e82230c9207fc338887b110a2b6453887830ffe2fec3488311062a358c11a82e305ce13140c7826f02c61e64409504f80ae17142e48068a09b1dec5fd504b8b761622824c6b70d620a94130504780ae004c008801510f1410635890410d694116385875b0d61410e36f86b10d6a1d8c820c663207f0a8c130503d80ae17041d28742a07705e417c4bd980ae2f6281cc8d710ea17a461185a31ad629d436d861f19fa1cfc52f849b04ea29f281bc7190e692b2656485449d5f1c4c38881a51d5d40d600d848504c540ce02b848100d216e409f8584a0630b6416b88a49c870674721502f828a0dba816c2570d6540ae36789d8a053071432143478ad615940c68346a04f0ad437e50258c963122811c3cd07961382810c2b907f1407e27882c71f851d2e02b86f90dee0ae427585cd07421d2a720c1a30185340e2d185e9152613c446b88d511b621345ce88c710ee3184628853f0e7e3904215816308a21b1c681501d89961e9a80dc3b9058e0c6280cc10700fd405e03a89caa02b1be47ffc27705753e0e31886fc9ef7217446a875683b7076c1254f778bfa1d540c785469ed71aec4ec4f67858e272a795c4a909193ca64f581ff13693b360d183d29d63162c2c1816f029d397603185dc9c8702e40a74e3980ae00447954e258aba28642cc8a249c3309641b44d99895e17726c3c177076134262788c910e121144227880b19b1341e15186b299831ba43b04c5d8dd61d8a30ec2bf09e20404069831f1536200c4048b1b16da208428d858d0c392a3e5478a9a985b015c0098015002222e201fc2a900ae00fa613c7031c3100a61948028955f0cb4557499385ba264a4c3c2bf130d175e02b816b00d1174e2e980650bad2e163828f7a96bb00e47c14997804a39724c9c74d00e9263e01b8e4293170b047b54987863e31724c1c09116b925ee26c8db692ef1944613497380723d9a4b7c6631a0d25ae38c8f288f631c643d841dd84da07724b3c65d1c49248e0f68d9891cb078c75848e380ae004c008801511810bbe02b8b84807f004c01f40db8036084204ec7bb10a5015e02b897681370b1c18a4097858e229a046c5a31c72318203dc86114bd016616b871680af25cc02c80571a110166766896b00ae261c7bb897b086a30b41778993012e260c4c7899701b6248c04e809b011a01ec02c88e50dfa1c0447186cd19821b7c33c896f04ca262c4b386c10d861c7c45a88bb118e2a9c786868d1b0e3c1c3c68447043229ec0f88ffe92f7025c4c1898f05de264c7bb841b12f63f862d18c6285df0bbc4c74c4b8d9e308a4cbc997131e1c7c45988bb154e3f8404b85e913050bbe7bb841b05de1d042c68c4b0e4625ec45a901396363182766c98f013a026c76683210dfa1c9c45d8967154e088c6c3501186420b92766c98f132e259c1958ecca00307cc7454ff3996e160a7f5c7f70aa53efe46983689eef3ddc02b898701b619ea7bbc057130e3ddc34b898e882b10542454f77889a015c4c380db12ce0c94766868103e61c9c111892311ca22ec45987df154e29c45db86910d261c0c38286510caa3a5c74c86dd1dee2272766c097130617a439388bb11662a9c7f04df18a8a2bd45c34d878d9a33043474caf901632bc3b14b4d80862d345f74c8b8d2e2bca63ec685184531ee069831f05c9319621a8534986b24dc62c4c0f8a222242601c7191c012cfe0f1821286a7031417f405786a6015a4b1c0eb05f9015e4c9805718c9238e1c38c0290cf11447bb47bf8dbe0e761e4876286a7199c7f54099857e0c5203ec2d706d101e61c6874880af015c4c7886711c622d403e807b00f2026427082c10c92217404b898311662c4c59f839d12c62dd41968ae51ad229c44078923011a0ee46d38a670626374c2f28d6d0d9e303c52f84010f7e1f9c7fe80a91e920d4a59fc097130617b46d34867812e260c47188b3162625bc433888d8bda2e6a433c057131e01f403d80790132138404b8983073a258c47188b5118e219c4c986c71ae222cc5388b13011a23943628a7d1119230e36d8753052a2fea446c32d1246))))) (q (q (q (ReplayFast.packedGroup 6 0x455c1d9841b087a1104284801500ce160c26c82130bbe1bf489082baa2ef45d41d990d307562a7c2c185091b9a22e28bac3ab227245bc8b4517185560a7c8b85173949e28028b8d1570df945ae87b875511ae2dac390910aa2bf09948af8741075644e41ed83ab22de251c8b5516f8c16160c8b6c5090a16020a8b5d0ed22d3005400891679b9a30b28b2c6bb113d251e00a8011128e10fa8b1c44d1e49458675e8748a2bf0eac132915d22be1622866c0b52199457e0429158a26743dc03a913313954576284850b0101456e39a83e30c89456621e84410032251a8abc4ab0881451e14f82ab210243ee25586fc85df019403383ac84cb0994177914f002643ec8ab865f0cf2451a8abc26505de453c009829f0556006c8a4515384120a0a8a4c6fd095610ea87dc26505de453c00982a30556140c87d865f086e1acc8a48cb70b06004c155829f22a6428430a5155a2761d5458a913ca2a70a7c155860322a313b437e514f834e067c5f5514d838601a28a4c503002e45228a5c5490c29452629890cd217543ee87d86631a0d43ee04282ef0036005c85d814f00ca10ea177c26500360bbc87d865f0cf2451c009814b034e161c65b84810871451e16b82a7228b09640f85143879e0f440095079a0f21c828a0c9c1147644fe4a5877b19f50bbe13282eea27b01d46ec89ee9a0f0aac683513b9392292c4ef832b13922bfc52542ef803610f421c865f0cf2019425382ef2273069c0cf858685df005c00982ef029e0a8c2c4871503e144de043913581120f6a899c993226327c488dc9eb0d7627b2866c16b029d099604390cd011209941ed50e380ea27c23c0c781142909968718503219a022404380170c1629ac2c18f2d08f213540a7806304ca446a897c2c1174d446e00d843b0cf2197c874870f0ec1438e00d90e322352e7e5cf871ea25b1944347512b8ca22872894c223137d446e8668089010e446c1ed512789e22792892ca4d20ea291288dd0cd010e006c00b90ed2227053c0328438a1b3436450d50ed8c16161a869c5df2225433604482d721a63cb41b290cd0cbe19e487450cda1a63cb41ac87490a06006c1d9841b21da10ec03384a7095625bc86685830bbe446c891c1f321ee447c875887f0eda19c488b511b8a06160c26c85df12de3cb41ac874906820ecc88d912197ba256487b911d223f235c3aa511d90fe1db488c9116a237022487a5119a1d6440288bca3b141a44562268976a20319c435d89d903fe270a876d0d31e5a0d643a483b3220243b42ef84d312de444e87b90df221544461f086fca21f0cc47c550eda1a6140c00d90ed0b05443635d89fea217290c884ca3d0d762922883c6cf148544163678a3aa203006c86690ed88f210ea869c01b21a61a5c21e50d38112021c00d841b21f6197c21c84a712de434c87685df0c0244045ec83d8a207293c393510185ae0ecc38d871709de43f487f8a13210e291287fc75511ae21345b5871f143e28d42d18518a1fb292c5268a2321ca28e2876d0fb003610e425386790cbe0b5c04490ed0b0d434e30586e521a543ee00d843ca1f3022487450f79b522932866c60b219943d615d86fca1e7088c83a4959947e25644c889c713ba09be15f826ea1e329342f48a36a1df1a4c2268a0ea1db0d9487450eb8c92194451d50e9845607c2873ca391052288a872c5a31925438e23c8438a1c317a451a50df97921d5286ec5e91461436e38d8716a1b3168c51850d78c963ff286ac2bf15fd434e00d8439094e12ac868c04109b543362c185030879432e2558438999305140bb836e884305e40bd858d002200543878421219a21e439182c7116a22cc4638a710f72230445282f906623bb4664889488430054008817902f64334391816f00ca015c210909d102b0f24471442180c61c3c0bd816f06de098c0328057076622cc5898011002a1c2c3a987550d9a177c358848b084216e4458442180c6054c0328015002200c4431881d0e1a0d040a285850b1a2a142df805702f205ec616801d0766432c2f685ef219a1c8c45988bd16d62c4c53887531652232c39f82750db6297c40a8a7d0706108415f8a8d219f298c18850cd8e1e0c6c19082f91149432e3aa88d711aa236c5b588c710ee168c391873f0c3e0c8424e905aa19301a4863c4810d6140be7e0902ea18b068c0ce83708173067405c810ca1871134278845d15f61f42860c06500ce0eba7fccff917f5400e28490029d930ed476450bf84421b4c3474bfd843a2ff284ec013213942f625584af0c8930d642b8803186942ee2818f2d196e162285cd08905f942de29a80c51da942d637e829b1ffd42ce3858f030d6142160349081210942c612a86b6a15f0b3c3e64dff826637fa856c7bd027142ae3738762a15310d432e867aa14f14cc4ab80eea14b28846a1cd431435427e84d909ea1470ae46df83f4a14318b437e509f834e1364155909d80220054456509b89b2069c1558012a1331aec4fe50978faa1e42024c78700912146231885108cd425603484370a59424e35d8a0e96df0cbc021872716de0462575c32f00862baa848c54b209e14c2847c20d05f5423602585510251422e1078680a0671814819508985aa0b4c4564f2589e23242158c6d70561126e24d8f24a10f1b3c3288cd08e8f13c43a3871ea10b039c17c50838b32) (q (ReplayFast.packedGroup 6 0x44d60d391349a1f0aac6874d91a36a47542818d9123720f6a6c8c265236a140c0448cb71b22472a8eac265236a16f42d991cf0c1645dc8ea51d7824e0ce28eac60b0ebe069c68791d3985a474600a8013002237328e7d1b50a0609948e58019239b104468851cb84ca4726257843aa38f1b947a551c58e3e22d48e1c8c723831cfc50151bba37232dc0088d10a373021c0cf91b7996e162a8dac265095e110289ad1350c29466638f914f98c2287a7f8c2c709ed364600c8d11887e162a2bdca2118c6292221fc16f033e053a132c3b304ca344421f8ff10ce619e4683857b086a453c6c891b52246020c8cc51b5a0fe2fac12b83590d6646ce37882829b23140c6c8875f0eba1acc1b087169b23140c83f8beb04ae0d8c359875b175915ee6c881a7087e34447f886731a0e15ec13283b3235e46cc26c801523331a5c8cc4d919a2210fc8d78d908af73fc4339843f1a2246d43af875d23661acc2bd83611759427e7e082fc9fe346e47f8843f236e46ec6888265229e448c2ef850307663c148d985890d9a136484f8365002a1adc4548647237f1d5c46b91bd8eda2eba8dcc43f236e34443af91b8a37710fc68882ab23733c148d951b7a2e23fc28dac2651a2210fc54f9003079223027f8c43f1a2209941d5913919aa36447f891b309b2005421e51b38d621ad438883650b113fc61558a59010136462c185870e220d9435b443f887e3fc48a78d110ce6341c6c883daa33300448be4d919fe2453c688843f0ce6341c1328d9112f61d7c30186b322ee0984890c2770df936466838beb1b22053c031903f0d661b7c1ed4ff19a2210fc3398d0704ca3fc40d3897b002a251a7f0c0111dae005400e86031fc23dc27f8cd11087e19cc1329003128d36462858d9100213c0e0cf807f0a1616124a3d1af224210e221fcff104ca344421f914f07b60994688843f229e3fc42818a6b002a45c43af8f03128e10ea7f8cd1105563c0c6ed443f875644e46ed843f22da160c4bd84d91fe2251e0339040887f0eac4a380150b1210fc388912180ce41226edc2ab1ba24102688c74104ca448468886730766376c21a8503217646ac0a683630e2e1d7434b917d915a177c8d94ddba2421a5c6ed51558ef6252a6edc265224219e4688915523320ecc6ed917d236a177c891917f236e1424219858906ca0d640a2806905720a0a8dbc8af21be22b28daca9f2356142445788ad11561c7c4598b13129546ce3aa8bc9115d46ae54f917f0b0545f66ed919907b1376e1e48ddaa2ab0224151829f22ba32dc66a858901020d640a284332349448e00884d319ab142c66a5113915a007445590871151376e8cc841b079e376c30586031a1a00540088c2d1ee23f8400e4ddb879e466454f917f22de238a688c74122421a5c8909123086e140c21a91131a22466433c826507660f6c155829f010245f42ef91b122aa428437e853109ba037c7c28ddb235546c684091a385aa32aa8bed19922fa0f6a8d0ca0f138646844d55123a2421a5c8915147948a33ec4e35123a22646641ed8089196e09948ae8d11224219e41d991230e1e160c2c490cd15c6468a891d113224209941d99123228e468e2ef91ab232e376e6ed8754a2ab455403a82bf1395451e13291212226448c889919907b6022465b826522ba344489086790766106c8a391b106360cc48d1508789e2421a7c2ca43142227144d686511f0946c617f90cd0b11448e8cc83db22ba19cc8914fd79fae26d28d5c9f3058e44ea889cd11224209948898503086e42ec8d5875b0eba160c65b84cb22fe050c8c551aba332433468891210cf219cc13291230e2e182c3af8603017e45dc16d908122220bfa889c3cb233219cc88991ab0eba160c8d7c4a7082210e28d6d08105f9444e27785090a1645b48bf88b9003a1a5c20d8ed72226180c8728f70a227444c2c351aba332106c89187170c16180c15e8015002230b47b888ab003a168c278865123533cf46304d119a220f528d3c9ef13b60b041a651a5850601a28d1c5df233e1c8445d88b310662c4c3aa8a15139226c48d0c44d1d65467e5259175948628444a5844d0ef625da763cec711d534468ba875f2332182c30191771a21467627785090a16466e45c801d116243944575199810e32dc89c5193a3261c828cbca1f13de290c4ed82c109e238463288e111295465603a89f2a32722cc8c8cb13230f252c4ff517584ca45d4284850b22ba01fc1e951758b0a160c0cf8fad196d448e38b85850b0602fc8bf512184ca4484281914f22ea42ec0a68359028a1d248bf858322460f141e49187231f18546d084d9099e10c48c5cf4b00d1448e890850322ea099485d814d22fe160c2ef83590e9205141b2914f0766106c8c583d9053e0204218806922460a0a7c2c2231f0946363678756a3170f3c8b79180a30f18048c0c01522cd45fe65b8411010545d63a091749e533ca44e55175a2ea44848a7918707b60aac14f917f214246028c4ca5b0ead2e9e160880d174d461e8ba9121229e0f6c8c2c08923070aac14f9178a303140c29890cd217545fe890917d8a0602247f9517b8d9e29128bcd1770df945d689082652176067c8ba860b0ebe180c8bb8d0f22d145de25584eca2eb44848b8c5031e0a160a890c7412241457e10a8282a24309948af917122ee45d41a083ab2272) (ReplayFast.packedGroup 6 0x106c30583d51fc14966226865124af0b1c6484abb8e3e22cc5db9255173e324c06285a3024e2aea92acbf7140d49363868764a4931a649248a6b2499494e031814301020982928c0d3173d26066f78980a49f20a44fd524d8ce61b7c91089469fc3182c7f088b8a49732dc917860b0ecd492634c8679235e10e42c18589241e0194255860b23de33c437386fd056e0bbc17e89ff248f28047b3871f116a229c922c4f113ed080e84b8202a4873f0c38f524182062d72059c0b3007948fe1638350a1ff43841dc90fea47b48ec24092210d66094490c523b8d620a9435b5239810a01a413080e322f21aca91bca2113ba2d4c4d752358dd609443595233829201fa918c7690b0648be26a8cb6a45b09ec17e5171a2e242ec298860d219948ae03a89e0a4530bbc17e82f7018a0c6c91489ef173e2792914ca6707722ce446b5227a102094413c8011213a411c8d682ff115e225415e831b244548961bc8350a4470ee457f52218cc6096c35950b18cc642c290bc13f0292485c034521f80ea27bc4f9921d949e33ca90dca05184627ea558cab116094866034826101c60202907c583241e162290bce8d00fd485686682fca4272fdc509521186a2476c5014f67857e3d9a907c1a1219946fe50991ff237d48365898c88a4170c944e15209a2161c7c4599207962648163a892038d9e27fa900d10b21d61c7c45d88b316d620cc5898ec30eaa1d448828ffd004a09cc8bd86bb12a227b45198a7519fa384a8b5d16b124b24948ffc3b913e124961dc911a805b04b4492802d025129ce4f88a49135e0b1c1dc871f1b8e29cc54d4b67858e0ee41eb8a671aba14bc7498b6706fa35b401a8a7e9c9727c47258a44a3fb27ac4f68f290c9619c28fdcf05087612bc2c151f983fe27728fbc5bd08a547ce15b86fca3a7182c30691d2a3df00440a751b58b66114a8c7c2651405461633283d5a156004a1aaca3d143643646314265a21a27f210ac3550d2e0f541aa91f30a1209948da90570a5616cc8ee8ef3081e104400d91ef230a0f641c4918f238a08548ecc33305f1463e13291b520ae0f541aa91f30a1247747798411081e47bc2d9918507b216fc00d8019231e47628f7c3cf237247bc56084d1002947d630084daa3e70d5413284af23e1471616891c4a3e31a5c21d435587aa09944bd8354a39f0a8c14f828286ab1a6433c83d506aa14248ee8ef3081e104413284af23e216e403491cf23b314242c5836506b20a0c37a91d8a3e31a6413284af07aa0d54208840f0a124774779843523e219e41d985dd028a05e42c58e390bbe44ec3aa88d716d637648cf51f18a120f3c8dc8015099e13a42c5816f0bb9477620984110a121adc6838a5906ca162c0d391dca3df0f3c3058014a3d30c844eb51e184ae1ada8ecc2831a1e1bc48e5c4db002946468c8887aa3730f3c1e880150c161b9426d4ef3834e46e21aac26523c23bcc82b852b07aa12bc1d991cb0cf238e41aa838905720a0c12b9175a27645d46eb8dd911662c4c3a9902b129646de86a89c2a277277c15f913a86ab09948f083d5239619e433985b31de6415c281918507b21c6c043814b034e0d548db51c585ae08528bcc7130cc647621aac2570e2e1acc37883549de70f5413291e1239616cc1e4852b095e19e471c91730b7a415c2818ef31401427e4ee805b135d3bce1ea83cf045619e433983c904ca16348e28373213e1c5c779875d22ee1bd42658d910505427e16c82d711813bce1e483b30e2e1d6c85a81f106de053444a90d5114938e6168909e9b230d942c54d8f834638e24bdcf9715090d561b0835505050f5613284af1b2219cc33c8d8f1a0e45e44bd91eb1de6012c28185b30a560f541ed81a3033247a409391ed80ea34464f489b513e6272c4f1899d102f088c2f4881692f734444bd81a7002947ae2928bdaa3d344d43878ae2a2f3363c6c8867304ca45e42b8875f0d6145e66c782651a2245e48f3c5b317b547964f787b913b545e61328d8f1a22478482b8d8f1b2219cc36f86b10d66121c13b91789a23142468851e3966600728eac27b0e8547361928afea26b1c5c30982d500fd344600c84891a21363e89a8d8f239a09928e7c6010c52343c00a51cd834e44dc1ed861505560a7c31486fca30716e40345135a26a363c0d386030c16460c00a5135a39a09948f085b3226a363a8e6c26523c2415c2d98d8f0c1645dc3af81a71e96478a8ddc4f114413f860408fe09b1f09946c780190a1247328ccca1d1296288a79ec84d16d64662721ca1f13de290c4ed84f118c219441608f3c9bb705e40bd82fc9b1f390c13291e10a5636442d985030cf212bc1d986971b1e0f548d88ae3087e0b4c6ed4d8f80ea27b44f789b513e6272c367832b1b1d3e16080899c9c8709946c891e10a0646e42de90570a5616fc2d986790b1a0ecc34b804b237613748bb84d10dea0224265876107a6162c387814f1c862b8c00b826705060dcc1ef83dd024a3e146eb91cf23a946ee82b850323ca0f2c8e391baa3cb140c8dc91e39a1e0f4a8f0cbdb04c9477e8818a0087c70f8c3214b33966631828e7c73f1672232a6edd17f0b1536461328d91239e069c2b88ddb239629648eec4d90029476e1bc89cca3b3030c03f51d593e229245e089c6967320145b5872113de2ce44e24d9184ca46d42d991d51b22))) (q (q (ReplayFast.packedGroup 6 0x38e40a685d704ae094c8bf40bfa36a02fc92e850323624a3c8f88f0500ca019c257929b0e52160c2c48eab1b56185400b80c101121b8494e4da581123692949c2c725254a7e87b8e4b2407480c90d529d84c21ad294dc503241e14c294bc70f0e564a5c14082f89c97392c46b876d1fae27fc35d9140a36b02fc92e85491e6a46c48da850325333c1490751418772450294bc70f0e560bea94ac503241e42ec65b808721994a4e19181e4a523153c5bc528f842a02fc92e91b10a061c648f887651e0a019482587630c1a182c37391eea4bb46c421e51e789e22c928d8c697017d393617e82f7066a03c2678c7150b123aac6784d1d8e32347205fc0bf1c9a16f45ed4e4da3ce02fc25786990cf2106c5ed852b0b6639348d889eea44f08bc52151b180ea280485cd1b1235a0b4c4574e4d8b1a415c2d982690e3e22d445d88b3117a231c4198b1310ee3b0c92e82b91c9a01d48ca88f7126a278c4f889e90e7e308c5c385e90db63ade75b8f7e9c9b46c484091ad21720a0c169807f0106489c7265285a506280a588ca0b146626fc4ea86511621479e10a80bf0d32479c5ed90570a5616fc257858d0cf24a3c5088a49089a27141118a0125121b349428693210222248f2c8c723c94a3e10a80bf0d32479c5ed90570a5616fc257858d0cf21c7c92e88b51176231c55392890d9a1b7c9428c81251b284c6588a44a50b0ae41fa83f105064a14943928b83720cf2944cf4b0ece133c8bb52878dce1b7c372801304cd4a168d683310e1e36fc3b2525d94061c7c45a88c719024974941d2830e7d497617e82ff05aa4972941d1db13c1479e8f380bea503318c4fb526980fe238a05fc741017d06764c78690817f02fc0ce92689c97451c3bd8e4aa1c301d48708dd8a4d343f41d4c3a91c9b1c7c45d8aa71fae3934934527782023572726ce4d0e3d494e3288325089a494a2aac55519f532ce93486cf196549a64f692231385494e93487248f0327cc52389c904b60b1c11186510f021f2a588c32b089a2c4291fc6f507ed48f63678b0d175d48e62a58fdca45348a438f8a431422421c50f5229916a22cc58d8b130ea21b3c90fca45146620a450e521993e6292c52389c904b6277c160832b234b229c5984b038e3e2c0c73b513d85f60f9c17e5135818a0bf287ec9c904464282870cb0d1fad42865258a470e3e194445d8781954e1e027cfc70d1d552d9e4f889e90b46279255dc25b21f9251e8708a4a9247308c4f443a993de0ee48cf425b89e2288a0cec0bf0d3219e43398215033a140c21b88f504b60ea449186b324422d9c5f590a10a0623d430a49238dc641740099047213a3b7491188ae8753096c34c8673033a140c47a86791f3e45dc55d425b8d3219cc0ce850311ea10dc05f8679042a02140bf825b22ee0ea44a386b3242e2fac2ef819b034a1c6c38b9135057a248c0f6913d00ea0fcc03f9239116a22cc45e88f7126a25b44f789e3136a27c44f489cb13e6344418d8269118e2c4c43b810f15fe0efc6b88e3b1d95251e12d85031d561b34378894717d6177c0cd83f507ee420418d913d00ea22cc93b89ee928f06548d283f721020c6c03a89ef13d236044f943a9810a08ac12d85031d5629cc36686f10d5a0ea45f585df128d0ea60a491a500fe0ea416981f095772aec53950a1a1423d2c13d82b921ff18c41fa50a184c2486415b90a10a613e7e28188f515761acc9108b6717d6365c298923d11c5365e3168a7296cf494c5ca825123dd2aee37188e294e742d43594947a436235c5ce876d16d61c7c7888a1084b718145f59217032a1bbc320419d8d3202fc33c8673042a106c8d78439128e1ac435b84ab0d9a1bc4370823f04b607b4755927f09de487c9408eab09de43f42488373218206742c385df03361d441fb88d711aa0c6c1988b9d16d6231c53992551f3e365a0ced0fd0aa2012c097819d032a0fdc18d833114e643fc55d871f247e22d445d88b30046203c4198b1314e23b0c2f48b66a43f43f4914807524f2487a8d2d217027e1ab48d2528187ea066c0ca8586a4ff18142c381950c8149f6074909091eb121c47a42b385660a0a911c2c7064a488a93dd23b11c523c624388f0a4f317a44f450ffa1fe27ba91fc71f173e22d44f2880f247d2d9e5b389e8a4ef33cc50a844d1e1d49d604088e2a4e71c7c45a8b1b249f27dc9278a02817f1d0405f52718b0a16243058cb6a4df0d441a5818b02750d261638348a4db194c75f40bf87aa02fa125c351069a0a441254fd3827e01a21eac60d010e08543b2870d1fa616142538cb70dbe485a05fc21507aa140c05f860324d6160a91ac011028648d4034526b8c06492c932c6df0ecd498e57e88f2a4b7113478788b2817f0f5428180bf14d645dc34c86730dbe488435986fd216a0ae415b82609aff05b46bf40bf8d320f5402585032176433429886790ce6085492d860b0ab245dc05f870f0eb202e437e92650286498c15b8d0d1dba004c38f88a91156194422692699176499e5538c38a4cb2e5415a91eea4c705b40b482fd24c30cec09240bf8096433438b8cf1017e05b40b480b9024a497492fc3f50de21d8a92ec33b05a6230292dc5032496160a926c44d187149261a68351076a0edc12388fb127229821eac21507aa4922872ced700263dc461690e500390f56285870d249a) (ReplayFast.packedGroup 6 0x1c7c45d88b3154e2edc61c870317ed2ac6339803f075600f405f80c1042a2ac455c84a70afe46bc4748ab90afe177c6de83711b2e095c0d2807f00d246760bb80c29b7b0b641ad88af115a375c8ce86b29b2f2ae42bf837104ae0974356806922460e2c0bb8da11b2e14c255cc58906be1ada558c03d0ce623d405f86df0c061acc8bb825721920e2c53948e985ae23a2030c60d05b205340309122807f00fc06083ab017e00f483e82570b0a052c2c18487042a106c5588369174247148d94ab1953e2ae41c482811562198c6dc8dbd00252ac645788a5113e225488181ff156100fe05f83ab007a41f412b86730d6619e48d983ab017e00f42c184870b0a052c83e82570ce61acc01f8679153e2ae41c4918511813ade875871f117622cc45e8833154e2c4c43b8ec3222e1d447fe86bb05321b1c39e802512a2283c75b8a3287570eac34c43d58dce47ca1d5c6730cf20eac1ea80bf007a0b5c86d50f98bbe18047f0d22915750f5605f803d05ae0f547f0860b0c0645dc14e4fe185ae160c6ba8cb704a643e26bac5830b0a129c0a28068875719e4339803d017e030420d91ab0bbe39b466a85891d5622bc45288ab028a0c8444a88a9075622bc3288863103a00c42ef87410c060afc45c88b10e4611347f088bb117a2dac6488b95154e21dc67e84fd09f609a43488e3b1aea1e4290fc2d90e2d47e61958cf2a1af435c35d8bc6957f290c51d89d9157e270a8cdc31d008604043be518584a607c201ec503087a1a5c01e4fd1a3422c7490f403d8a0600f421e4d3d91062ca435d921e978f47e44e34abf83fe3a2a25ccbc7120500f628191af0a1613bc38880c1083600f445788a5115220744318321089a1c9445a88bb11660afc4198aa7176e229c22e8bf719ba22ac25c86b10d9a3f4201ec0bf018219e401e8503219646bc2a88fa10082439421c806700ca1c54388821512de49ec57885030aa249cc872871509de1c441d881e9157e47d436690fd14021c7c45a88bb11662a9c589875313fe44b418488a68afb32c44fa403d8cf2142c28180c1083610e403280f30e8234f42be88af00760074452803d06421c9445a8b1b16a6228c09381c5118115f605f8503235e439421c84ab00ce019438a8711018208542be83b124f62bc22bec71506d615f431d4d3d8e82142c28184ef0836466c28180c10e8246bc05f841b12de34f455d9229128e1c7c45a88b316362c4c90f8dbf8d9e35166118b109a7b140c21c84ab0cf21c543868711017e08541ea87650c160a72474c25f06e1030605f821505a2030447484af0a56415c7e08d451c7123a60608503017e0b44474929d1a7a14a4397872908760bec38b806703ce084a69ec0c10a0614c407292a1017e23a494e82151e0a47ec8c28da111d2106c05f80c10fc6140c94e92a11fba085429891fb0bbe3c148c2896f01da36fc21d80671d56185404484d921ee34f40f38bdd13fa403435d90f3138d40364c48951141e244c4d589c3201a468269ec2d10e2e1cac8a48d3d057546162ef85031d5614c40728fdd05a21c6430587170c8e461445488a30cca11346e4885b154e30e47d851858e3225bc8c252a1818223a42a48f3501da08542819239017e4a74782843b23f63aac03384ab0c024a841098bdd1ee54a86168801304b20da41c38f72a53b0b443398679086e1c5c3958fc49e130b441c3910e91d3030405f88e90a523c2434c519d8d9a33ca850c5df21413c2633c8d25886e38e2474c0bf0182140c10a87e31fba14c407680e51a4a031434c850305a219cc33c8437172a3f147e0826906360da41298257115e22a4018881d10c622e445891ab1146225445585df0e4e19440218b6f117622f45b58833154e2db47848dc5217e23a408e4d25818202fc10a85030a62349434c50a1915e22a445181011a61349607280ed0a060b4433c84371f8a3f04034831b06d2095c12988af115646ac2ef8603075738fc45640c197b60eac21e80c10d2e1542060c3ab087a19e405f82150182335416890a10e5e153c69250a1842a02fc0608cd5075610f421c80650cf2401433990cb233a49cc850923d915e22a4455923d115942861688557253a439493d90a0a53b0bf409182f6a51f29245268a45142648f638f8651247949ee300829ca1430b442c3835f03e208648508a010e3e22ec553822f13fd49ce30187650e1a160a8ced0e519aa40144b7808324f50eae1d5843ca28b168c50e429d80262afc6de829d0df90d561aa8a3ea227230c53f50e5829618142c343ab8d2e0eaa55fd14500250eae33c80bf042a030466a87e305a2106c21c8065200a2afc1d590e5157648a49398946a1cb33544b788c0875702fc168821501821f8c66a8679087201948028abf0956019c339841b21ca0eac2ef86010c0a444c009825906e215f486d43ab99aa40142c1858709de467406283ab21fa280438f8b9f117626ec93fcaa719f5467616882fd06be43f450089ff233a08640f888c0a33b1c7c45d8aa7045d4396864923b0dc249fc4714abf887212ac92e8abea00b0b441c38f6920092afe1ea8439095619e433980bf19aa085420d8abf0e2e160c3ac860b1fc21bf485a8013053a07c255fc4ef0e1a46743b2860b0afa2afc872525d8c0618ea8dac6df21910eae5218b9f1439030616884a707563f0433c836916ca)) (q (ReplayFast.packedGroup 6 0x36847bc82d908a62ac26d0c2d704a60dc2558c08123a63682229cd3f05ae22ac457889524a622a21aec03d042a02fc06085710b1a106c558835d0e260b6481886b7115e0c8412b905723c50d76257857300ae15bc1b88d3f04ae415c229403d807a1424208835d0b0547f64f88a13146e288422685e9058e3c928b8c6bb14653b8e77189dca2b315347ee51458a9218fa880c0f11239428630086050029403e16887169dc7284c51089c7147e28dc01489ae9c97424c5064e19a28a28ca6d5c2d1070e0ccc69ec36905360fc2634ca0f1386276450e8c69135533c633c8433056741bc159806886bb1d041ae4cb38e323b8a1aec03d0822104c01f8d3d06ba32cc34b85df0a12006c00c821508363864725844100ca019c1778cf11b56084c93890f71c9a481403a88d710fe47f2725c215007a006428484111966104c01f835d1a7a386434b8e4b0e524a7c771c60b0c1a1d8c37380149c9732cc10a803d003214242088413007e34f470c86970bbe45c487b8e4b1b59386634b8e19088201947714e19a5361cbc2c48d7f1b5534f63a08cb30d2e38642208067007a14242088eab201e0d7469e86150112428269ec35d19661a5c01e8411082600fc70c85091d56403c00d844100ce084c20d8bdd21ee0d042ef895921d6447446b8751220a34f48804e19807a32cc28484111d56403c2c48145082600fc1ae8697042a106c218806921ee18547d882b91c31403e3058987002938663a683410d2e177c30a8cef05a23f041b482771f6133be90a895886bb1d0401e8cb306ba104428486050d2e33bc8ac858899df152494d4ca3941a458c50d435d807a18143008015196610442848589028a386410a8d1d082648ec34b90eb0bbe006c20d835d0c6218bc651844100ce084c80781c719de0b4419a891d018a43dc4fb84f10a3a21245898bb70f9a1d541858e8899df0ec41b4834121d60af44ac89fd220227dc677887aa01f0adc0e28bdd0dfa1b3487b875111ae213488e923699470d0400c841b086214c403482b5049e1bf4366900f038e48e44ac90f7223a328a807d06f201e4586387836886bb10442848589028a0d0468e86050c02005434b85df0826106c8b091570c8a1ca438b82d106ba43dc4ac9273242b447446b9204a2c3006c2a484310c8a01a411486f50dde35f2659c03d0822142465985829d7b420475e82fd05ee04fc19880f09d7b3af490a4d97941e270c57589aa996700f420885090032365c65985891d564582904c0c5235948062788a1ea32f106c87b85df21a6442c900928f0e3e3adc45a88c709461cfa8b5d0f911661c7c50050f996262edc9028a1504b62fda7e8d0f90c0a005415b85df24e60fdc840831b24323f444f783b9232d3f4690c871f19e622cc5db86cf2291306e60d89a2996732cc301860b22ee00f428484111d560054209803f1b2e00642c48dab02d23af4907821507aa463c373841b0cf210d43b1804b0aa21c3c17e80b9067604ac9238fd09967085401e8d970a1210447558413007e162400c8ebd1b5605a4659916b0bbe482487b516b8bbe45ac1f952738c020fd415b8014a2d70c6c8b590f6996710d400c84110a1216246d581691d563af42ef841b21f200549148a0519662802914c2b707e9365e3a08d96a43b27440ff89baa29345245074d97807a14242088589028a365c3018eab0c1600548bb921ca1af1c7c4598a7121ae26a44eb81010131487634c843300d247ce3739026a38b3f041b451bda38a0da2159c24f056545964fb8c77133d452e50788552293287487dc4f117ed428600a82bb1f61386614d8e18a0bf1aec86c4fb1899e136437e4d97807a104428485891d56104c01f8d970d31386612782a521f601a26cbc1450a12106c33c8435086601a487c8015049e0ad4141835d19131c6c69f4ab9a43a1d445218a1101df235c32891bc807f142475588f52476005201ec03f007a32243a080bf007a2ae47368eab007e365c077860b130e004a69fc6730e2d261e38c8d1e853b261c4d540ef957202fc060803d007e34fc6cb8e6d0b120d7c1ae81451d5633542ef834108361a5c8f8843d21ee019c25583b1042e03bc04490e90e1638044ac911d11ae1d4488286bb201903be14e870b1c0203bc8a585309b2f39b466a8d969a7f2ae401f803d017e030410a87491a7e46ac6ba82d720bd34fe7368cd51d5634fc3058d9705ae38640094d97915622e434b91649a7f39b42ef834108361a5c21e8d3f05ae0da40f7871712b21ca429880c51b2e3dae7b589d69b2f43dc88e8d9711ae32744e14d97a1d6447446b8751220a1b3c0ff8a0f089a2b7269fccd519eb22ac45690f311292ae601f803d157232262c184a723e12ae610a80bf1562322401f803d017e1a5c782858906be1ad436f8ab89913085405f8061007e2ae438c86df0ec52ae601f8697017e3c1466a889f112a106c06088a503fe2c14442878310f62c4c01e91fb0bbe22b43a886cd04460c7411a82af22912ac64b7857f11d10eae389857f19e907a68da90c919124272030c2d71a7d00fe34c86790ce600fc1d5803d017e030410a8ab100c20b5c12f81e903e1018647a80610bbe2ae4253857f235e0dac1b682d904ae01a46d0927d21412ae666a8eab0d623ec445788a5115a1b348fc40618bbe1b7c3068061244222bc44a88a9089a) (ReplayFast.packedGroup 6 0x15f41688f969fa3414c38b86810a1208344574f97807a3e3e79e87170d02142410688c09e7b1974798c65f11813af654f870b0e1a1c3c34085830b0a051475e820f041a01a423e923c9d7b234c75b83690766110275bc281076135f62da85b900d235f465982d1041e3f147b490050aae05346628f7909d20f8a659ccb3076645d2721c8a5115e225471fc32521a935f601e85b50b7201a42c6857d19df3f04168820f1f8a0bf4340831b018a197432f8cef0766467c39088b511662c6c5898c51233133be5b2814d1402320c00e457d93fe43f467786cf0af92afe140836c8883467c88189ff11662c4c4a58a04842b142400a814b0b1502fe3738766807b00f425780bf088200f425780bf1562085217fc3b9140908660259260842b08648d8841105fe2afc284858b003200f40b7814f032a02fc25786790b1a085420d84530eca1d9c38786cd0de235f41fb8ebd0636390c39288bb154e2ccc50e8cb1140d3686111912c957f08648d884110a120bfc2c58019007a05bc0a78195017e12bc034801b0cf219cc2c6821508362afc52c8a790de209ec1fa8d7c957f162c0b7814f010a12bc034858d0836099c6be82b90506420455f4d7da5022802644cfc105a2393210cc0bf05fe00f425782150d2e086421c87650036015c060822902de052c00a80690dce0ad46be4219817e0bfc01e84af235e10e4284858b02de01a46448f97043132261688c8899df2a9c45d91de8af7088c4dd4219817e19cc8d7803d095e0bfc21c85090b1605bc03491e10cf2163410a841b0af633bc10c86cd1b4222245538b1b1176440c8a74da19b4232c45088c63140d36865218c63143933c689690ee843302fc01e84af05fe14242c5816f0bba01a40a5840f0b1a08546788da1002a093c156828304320dcc39f88cb0eda2dac88192271495368627491f499e31bd415a91ca99df12bc2ee806919670ae483783f507e2071419e40bf85fe085405f8de5017e0bfc01e84af0d2e47c400c8f050b6616f482b852b0b7e140c10a841b0b1632cc677814f010e02148bb86ed1e964a7a677c34119e234fc67790f69a7f38e41688279238933be4fe895919de17a48b84cf1857241bc1fa83f1066e34ea659c0bf0d2e3c1428182ff0b1600f42578fed23e216cc82b821514b229e491d86cd0dc21bc413d8015032a0fd490d88d70eda27d4564c9fd156f19245d740bf817e1a62451d1711461114e36f8a5881831b943b340bf807a16f421a80c10b6608542298525017e19e433990570a5616fc17f84af0b1a106c3b2870f00ae012c05c814d0af2052c8f08ab70396049c8b988a304a607c41b4821906e62b246ec8a49142227144d6844d0e7e040482888c4959322d445d88c710662a9c8d0873f1426113432886909147225445488af114a228c111897f089a040482888b2956f4a2455d82b30d9a1b941298ed7115222ac3288baf161a3762229c699007a16f482b8503095e163410a86730cf210d405f80c1156e2aec564928f08a61c3c1b483730e7e232c3b68b6b2206292c508911514852b262d990570d6e15e46d08f7906da0b646de88b10bd222b255dc2b920de0a0a55bc4350b66415c28184af04a6095c2298057029a22bc45588a5116222b419085e91c7d114e22982d91a7d2ac634b844091e309ec35b462ba0de0db21aeccb1089a2b2217fc2ff007a12bc10a91f1196600f417f8697095e11042d985bd20ae14ac2df85250ae6085420d835d0c5644cc94b8b79253d18ae2ef834100ae3de416890f719de41bc70090a286bb00f417f8697095e11042d990571fda47c42ef821514b229e447886cd0de209ec30a819b07ea486c46b8b9d0eda3c444fa4355872a2ada17fc35d05fe2aec558835486bb00f417f85b7150a0d74305860d22ee47cc00a43558bbe2f648b5433b854a1bf217fc03d095e2aec31585dd02f605d40bc8ab106ba177c2c6841b19e2182c3069177002a0f5417f857b221a0d5217fc019083619e42a8804b0af60cec75b82ff1b3a049c19f4eb79c86335c941433b809615442ef8e391b3a0cec094928113b6287c63589ac99e3106c7f04abf8e36330a315cabb007a12bc220835d214200f431484af0b7201a415a86fd054a2ac4301862b1576177c2c68215083619e41418abf1fa215ec87c88c519012afe01e84af0b7201a41ae90a1056a18a437e82a50cf20a0c3668ab10c06177c678838f157243f255dcab1007a16f455d835d086a16cc55f860b23a645dc1ea918e957f10d48cb4abb842a00f42b990571ef20b442de835d086a16cc29585bf0a4a2ac400c841b1b3a2aec30591d322ee1b9c1ea82b5049e3e3c156836d04320dcc0258abf024e45cc86b910895770d7401e85b30b7a10d455885df0b1a106c86990f7251e442c75b8b7095630d74209801b007a15c4257841b14b229e4478923b0d9a428400a8ab115764124031827b0e86177255dc60d0bbe163412b8a8515761d4479e88d695630d7401e8571082648ec47880150c1a16f453c905704f209dc13d82570a56066c52c86cd0bbe163410a83f515620bfc18d8a051b5a33cc46b8f3114212ac65019283119623145b58b130e3e1d44525435d807a15cc2b784af0b1a085420d80bf00ae0d7455891f7150a16f469f8da105b2007463188ae956312bc21c84af0ae6015c2b790570b66)))) (q (q (ReplayFast.packedGroup 6 0x83c106857706e63f041c384ad15721cfc465876d1ff60f3c1e882bb0b021b9437e4ffba18a01ea266c07b11a6133410890571a8a41ca266c8d300f609f4140820b099a2d648508d7d079e0f4476b4ac3807a1a0403d8ffb041e08342bb8fc1070e12b42548ab90e3e22ec55390c5079e0f4415d86fd0d9a2b0c37291b9002236864558da1112943161688371029a15cc0a587670d9a1b9c3728edd044633c22bbc2d1196605142b9857700d21c5c25690c5079e0f243ad90f4a18b0da43b386e704c53fee03d88d31ff61334108905720e70b5c851817b1b2a01a41e484ad06e20f542b9814b20e61d9a851c2d706de0da40a283cf0792450c03482bb0dca139c37e44cd91a601ec13e8281041639746be90a107660f3c1e88e43002a1b9424186fd099a259a850c8d30afa15cc7f04ffb91a6180c6a2827d050235f46eb8fe107660f3c1e88b591dba43542704fe186d21c3c3b2407b80f625ee4bd87409db7021c1ec4dbd950a1d026bec2d91ff5342e8db89d8969b415c29a48b785a205346be8a9e8adf14242c28583028a11f40344219829a2a7c7bc836b0b16415c6a2817b03d312a42ee407b807a01ec0f4865b19de3f4484e88b70cb633bc7e8909d029608644748abe84330ecc89d41e980f6196c7e88cef007a08640f485810296069c4748b4d05a22d947bc856e969b069c55fc6810afb234c55f821083d3086403d865b007a15f41688681041e08340f488130adf0e447e090c909021bbc258871b0ade1c5a0f4c5df0cb63f446778015002245f41d9871f11662c4c0f4814507222d92488c331210915f632d8fd119de24bc2be457fa376484a2bec5df14f21acc35b86cd0afe15f40d38fb511d236f41b8457d8bbe004c00884e123f2225210cc07b0cb63f44677803d0afa160410c88b785a21a0410688b68433196c6778fd10b021a040a5865b03e6234c53c86b71222120410880691a160b5c4748cc920fe43141e3819904322d32685c8d31222084403482d702f60dba488c28104160dbc16c88ae8b03004476b457d80f6196c01e857d0d02083c10682d10b0222de45b85090a1601fa45bc71b1759160632d8fd105a233bc61680150022218c44a88a90062113438f88b5117622cc58d883316262edc53a8d0b09de140c5fb8f77116e00742f486cd0db6126c7b886b121921de46a285810722211c488846500863bb40e080e702f9342e00a865b175a41f46a284211ee217a40f44ced89e233722bec07b0cb63f44677803d0cb61c7c2be8680916f22ec5538d0a8afb22ec55388d314f21acc35b86cd116e0ecc76d857d02961c541b8457d8902234c76d814b19da16142be8f230bb93b6e0098011112a3b6c4544fd18dc6189a6a8cd071aa135162da918299df121c37086b099db052c55f903280f701ec87e4441878a48a203dc07b0bbe11045088a430d9e33b465844418bbe1c7c45d88b3154e2c4c5db87510eaa2e6c36789891226283c4e18ef9089a34c46778bf681df0dfc39f407ba1fa110403d8503007a03bc5378dbf20ae083c340865d0cbe22ac3678d4520a536fe296853501d615626a2c5bb20ae083c3408fc50cba197c18d88a911621c842f4925a81df35145088a43146a1b3c0778c229a8b1c7c4598bb7162622ec5538dbf1312244c50789c314662e1c2f4844d14ea34c45fb8ef919df063c38184fd033929be1688503002e053454f80e51afa16ec1078e388e4f3de482b457d97d60db41409056888301ec281803d0c3216cc59a8a9f0b0614b429a854b018a39ac2be8441132a257452389c9142a26c4328844d065e010c39288bb117a20cc5538b6d08ca118c34690bf023212ec24c80ff14de13922bed0530d02083c10685d708fa22ba220c2d10e36371c38b87270cba197c45d88ab24fe225203dc03d0afa1104677871b21fa0b447f0850b1fa21c7c586807b0e2214242858681041a3512677d0fd214233ba667c6cf199d428638f88b3176e36fc51985e9229136fe38f88b3162636fa7f0c38705a20b741a0855b00f6245c4aa898d143e27145248a43146a168c32886cf044633ec83a8889154e17b42f78b1b118e224c46c873f12961b041d983bf20b60da452f8163047e20ec29084710d4d01ee38f88bb154e01ec54f85830b0a0514802820f041a01a423e8d45912a33ec455407b8e3e22ec5538ebd228e22f443b88b314e22c4c45a88c71636199c2c6873f16fe09d403d83b30ea646643aa894b0db617bc4c48951141e270c52f832504460c44430870718861b2203dce5d11662c4c45d8aa7070e0b443338a6906d205340a28579200a35142ee820d0922098c14280810832110c4bb898912a21b246b5807a843b07d4161821d0f3d3e5e24180829f1f120c00a4e5d80ce397275ec9bf19f628ca6a2c65d0cbe02046a54441a1fa15f42208cef943e28445218947210d11062be844105a200f46778a9f1d7a3e3a677c57d0e3e22d4463844105a24a3c01e858d0e7e0dcc38d8f8f0b1a0b4400b850b029a162c65984a919dd2ae669690b4888328142208d451486251c3678ab89a8b440c4598b131a8a1d3c367914a9afb162c2548fc119672d941b782a304c515f66be8a9f0afa2bc427584e9191a05140348cb3041e40125a6ca1f138a28444ed89ad063a0afc1118b4c9b2f270c1118d968afb35f454f803d1d7a) (q (ReplayFast.packedGroup 6 0x43ec45451b5879a18343b348df8a12237a821d1b5208601a2950c3d122860054008801ca0871c2c2409042978327845e089b6a53f1834471529d844a1e9294dc257251229e4456528f86122172944c2571af94a060a68082a4ff17043a0503d890241aa435d03d0e8116c602a886b0b6149f612f81f08f4f1bf43d386b4a4f71b4455652759446096c8d450af9cb642bc53d518585ae4612939d1c5213a22b412e8d7ca4e30b5c1b75261857e19240ff831d19f6497e7308888a4b70a8c1b5524785821f327c1c2b70dc63e0a62dc58318b6161a91ec8912453202c18b522788f212c27b8c0151ee137463718dd0a44741bc1e283f49cc321f45ba8e6110b9487e00b80f0991f323c90f4c19993a283a124c7e71076092460c521b85c22e7a90cc9e90582275290ac5e9141547e60ca91eea3ef02540488624a3eb11342c6905704d2369c46b88d511b62e743b688c710ee3c442a2873f0c421b6c0c18f7ea3e7231c3628e12a3e32e743b68b8b1df2478e55685449dbf13b46874839812a023c76f4475889a3722206c4290c9221f44638ad30d8a1b1c62a81f90f1a1e4441c8e5b08ea21741628773088e10328efc1f90495474e170851c9c271b1c7094f0b8b5a3c2a877c4eb21dd30de290851901aa30da8e5c9d906f227b2775c7991dd547163318cef237346e4009435383e60d4a8dcc6e3244146de4f487b913a946c60e283f8a34312044b74e41803a168c458421985b208647208010a33f19842448cef1fa2085281dd03b00d140be168902f00d146663318fd1002515d6388857523c1435e27590d6a32f229c4445183857e1f3a8bec581029645de7bc8ac2999b198466651759b221ad28b5c6631b71457616c8218a2a71b64228868c869f33bc00a418d901e1b1c3ca8a7d0fda297c0c6834f03b60d3283fd05720fd453e12a915280f701ec34c513b9b4e27a2899c0111db9448e310861f030e1e64421849d09c5384e7868e12a21341bc87ec25d174143e67e082d106d60da40a290da9d333a643a9828b052a08d2877c03d21ad237e33088dea1db088436d8bfaa1c3088c11d50db84ae01a286bc481214716d42585089807200dc3484d858db6361262ac38118a93f7e13c8b3e9ca716b474d873e9a6749fc45d4d2b832a33860b481c6991b211c7ef4c758db2394a5a6c4eb00d1028636789ec80f702845ec807b1409222e44582810cb608341d284812091222e1078a850e910ea60438605191901ee050803d00f6222c1d4865b0d02083c1068a8520921d2424083a491170284790807b007a222c32d86810e821d0c1408a84911743844454a578ca61a32529c50314a520465ba8a5683bf11346708d32814301ec01e90a30cb602840ef8681041e08348248489211222b428590da83bf29344f9865b007a277c16083790d02292c4e489df065607cc69540a1a146196c03d803d01421a04107820d2092122440881df115d204601e80a12146196c340820f00f60834824848910221c6c91188950a1631d259cc50301da2d32408c87903bf142c16a90da814301ec85180a103be2922232c779108e11920efc9db13de0b041bc865b077220440ef4a5794ae2b7a408c9c5063a2ce20efc81111ae0d2c0ef8752814301ec851803d014143561bc82c106953bd63ce8dd98caa3bda499c2211de902866ec88b31626028432d893314cd02867b38dd71bb222d45ba9263116629c445d8aa70cb624d44b689b51396088c57f8315077e0284499c6cd12650286679868f1e0e1a4c4b986530ede028452b82e688cb118c232849909c9428e1d490fc9fc3140c2d99238875301ec1d44b45864a26d2445cf67148627144ed89ef063a33ec11183b911152b0e82b8bea8ceb2c3433a870b0eca180c56183871ed229a469d925e95871c2c3b28b0d0cbe197438987110c8e180c2ef8fe1029a3de41b58373214636fc5618a49138a284451a8a1f089a30e42d18b4511112b0e38f8ac3117622cc5538bb721a60ab61568a12a1a711345fb869109e215ea851c58d20ae2b0c52489c514221cfc22688cb21431db461c4ac3a2961c7c45a8ac3118e1cfc7fd4fe18c1a182c93a4b0d8c8e2c341d983c91fc13e5e1e883cf00223e5a7f0ca01149e1c9485088bb13662a9c8628afe961b197c32e870b0eca182c3068d1f0ec6138468680110d9a0c8439288ab11522ae65868cb0899b123466a42ad940e168c50541e1899a01ec01e868103c2083415683cf07920f4455c8f5fa2462a7a55cced711c50ab601e868103c2083410782d1099a01ec7f08fc1070e01ec156837104c62ae48ae84a50b110ab60a6814b06be3b5c11488e30dce0204156847d0dea3d7a7f0c2d119660da40a6814504c63b5c034915d010211f422a841883c300f434084cd00f6234c7f0821103c2428a862c2bf139e49344d941e18422005c46981e1079e0f241ac8f97057643b437284cb0df907860f082d706e205140a58eb7218a004c30580c0a18b1b9c15b82ac9fc3234c03d827d0502082c6be8ed71fc23e5e1d983cf07a238fa76bcf9722dd38fe76b8edd1c7e13827f0c8d31afa15f41b48fe103421c3c2ef8fb11a3e1d8c76b8edd002a1b34192872524b622a2850d0d5136d41ce3058ab29ff711345094ac391762a9c45a88c70e7e271c2bbc6511871133601e86810b1a01ec5618a49099a) (ReplayFast.packedGroup 6 0x1ec0f485df0c161834301843f0e821d0c54285c104fe13b438f86fd117622cc5538bb712cd10fe03d81e90c061a64306860b0bbe00f421f871f11662edc2bf871f11662edc5399149256a22ec55388b5118e2f046558ec518ae2bfc0e4c2b70e7e0dcc1fa83f107aa0cc4276806503913b161e58c578022315c76e4cab8e3e22cc5db9149117a21dc45d8aa7116a231c6558aff95fe0ab2539c65b0dbe410c76286b3244229cc7a58e3f87aa098221fc267087e29144e39253142510fe28186030c1a182c2ef871f116a22f44638877087e249c6df8ae320ae16ec15c839909da0a0c94386fc924f140c4938cab0b1a111429685590246048407483af87ee0fcc15c83ae99571cfc9558be509ba0f524b3c6cd0dce004400980151e2222a2493c3b3079638fa21fc6030e3e22d446385030c16115421f8dbf15c616342b886810e7e259c389865f06e632ac460443f8e3e140c21f42678a06180c32d86df0d66249c1334bc18e3e452c45d88b3154e2edc4fa8aff8ca2434a21fc8b5118e293c9418f670b1a1cf485b89cc84cf36fc49741e98d3200f403d81e91e424b3c5ec87410e864ac454285c10b8609fc14084ed0d021bf438587110cba1b9c3b28c3d091a3e8a0f4c699007a01ec13387650e161c343b386cd0dde1b9c37886df0dca1a045e0843f0ece1b9436f86e70d9a1c340f48b111a8a471c57f82811e292c462c2864105e306540b491ee83d307cc386871f116a231c8e38b1103d20dcc1cd82f10e7e0fdc2c691f90b0907a61fa83f1066234ec2c2858b02ea07a2588c71f116a2dd44638f671bae2c448d9873f05c6168c4e851b386e646cc5f251c793ea1c7c45d8aa7196227fa5e0cfbd087e1a04571871f116a231c5e091c717d6111429690cd1cd6065496951c78b1a16fc2dd8c81187a46ce1fa928b07e13ef62d98b35088a19046cbc19521992f0638f89f511762a9c45a8b75118e07cc5718f671bae4a0c2c68445018a0b9c65889d895c7083c82b8dbe84cf1a6401e807b25ba099c21fc9f1148a365c4e3426780f61a6401e92dd04ce10fc57183cd07962f0438685090a1641c483988ab10f23b746cbc71f18af194449d4bc195fe2bc42c184eb09d24aba57fcd450b7216d415c8b5918792b8e5e08619007a4b741d9874d0ab61c7c45d88b310662a9c5388bb713ea4b0c62b8ae31fb216140cf83d3050a294457f86511b4232c484490d319da1b440c885fe98af351410789ff0d0232c43858c56978300f496e83b30e3e3d9c6eb88b314e222d457f91b31b412b8e37786e70c8206641e944b98ca227fa21fc26700f60ecc34c803d0aa21c7c45d8aa7087e4b745e083cd0796365c386870f1f7a16142c190cd1f1e2b8c107820d097239040a18011203f11e403444b985ba1c7c45a88c70e7e12e41b9831b25493ef6387870d05ba1c7c45a88c70b1a397439f837309720c6c6e392a5210a4334751c4a90b1512e638f88bb10664b0c25c871f116a231c39f8275116629c458d8aff0d8219446d08e9b09ee0b1c7ea4da193ca15ec6e94affa03e270c3828afe9b2f41cc3b08011002600543668da097830ecc5288bc0887f00f438f88b314e222d41d9843f1f7a3d9c6eb8d9716ce3a8c18882231365365e38f88b314e2375c7b383cb079a4b7445a88c700961cfc5f286e520e63f6438585830d02132c0f986fd22220f947f18d97183646ce27888a69f7b231c52792db250510fe96e871f116629c445a88c70096163472e873f25060f341e58f671bae2f9437290731fb21c2c34081f30422005c21f858b09961bf488883e51fc6365c60d865109ed306e2bd8c1a97cb13841bc904684cf01ec1d98699007a143c28192d90b6616fc82b85bb25ba099c4f88a45138e284c226865104460c947de8c3884cf01ec34c803d25ba163438f88b5117622f44638b75106621dc961873f06e62f941078681239e1c2c32f876104ce46ca5f2c58d0e7e0dcc96e8269236e4a0c15c83cd07963d9c6eb8c3d24c641cc8e3870b09ba132c34092ab0c4a162c0f985eb0356057c21f83f9013e0cf408781b10f8e1eac53e80d90d822f944ec52dd8dbe4b5a96dcb671d4627442d189d49d47203c408912f0e223a8a96ccbeb088a067c86652d78cb6341c35992d591ca1a02969c12307ed4a9e12e86e7079e3f4495386b4a5a30a8c35a85710e814b3e36f8dbd0ec14b3650f84f110ba215c3e7887512aa28d42d18c9119fa11443108e8918b2060c4c152cb89fa17ac531501f943a1c7c80f89ec927722cc53888bb154e22d41928223058e24ea964c3b30ecd4b1e3688691058e217427d84fd155a298c2f58d30a58b0cac49552c3907225d2960c013002a227a71fc0111c7d4afe95d8a0c8e4f15cc39352bd8d220c343e64e199c32291295dd0fb14354ae650389cf256f13c492352b593c6449c5fb52b3975e2832958c08701121b941e98766987b47bc00a8c3ca55f3e3c2464c0989e2302228bc5170ce147560e186408843004c21050458a06161486685349d8b3b1430584eca087019403390429d8b1b7c3b087670e1641146778ec49b7b47546de403f8cc2122401f4d018e2205346808d7ca55b0f3c1e888e2a557187c8db5285916a231c94252a98d661c4c1b851d58dbe1c2c8ea86b2a54f1c2c1d587649673018c59c52a58e1e0be2951c011003a))) (q (q (ReplayFast.packedGroup 6 0x7242138d97081a0eb44f089f513ee192434d842909e23d9c0c687cf2186153c46584dd08164a0a1d6c4271b2e10344f081c9084e365c20689f50772192422689f7248a3fbc36683ad0a2e26647c9c2c71f253ce641087d08a2f10a47cd899e875b0cd42a78f3911021c2c1d685b9038218fa206c649039243bc34d855b0a2e23dc4b689b513ca449c49a89e3089a2eec8cd89cb081a48564448c38a3370ccc84083528a2f19240e490ef0d3637748cd89b9140e4ae44e7887b118a1fd4160837903fe1ee428b82e8a3373d9c39e818d8c92113460f842909e22eec90a87cd031a21245a989b2983f26ec2bd89d1243a466c4d1473d80960cdc0e2854f0256190c7f181a3247d063627884290c92307c417882d10fa2c6c7068ad9176e2ed43628c61126225a455b90ed17ee16b439e874f031948564cd899923eb0b040ff91f38f9a21ec5694ddd8c92012c199908121263ce44d089b9140e040427882c70446377480d515188523e6a849c1c50a9e04ac7f181a307e53ce6324844d21263ce4278928b18722244553880b11b24a8c6d350938c920d4c8a889ba86a710a45cb82bd0f9a21ec4248ad306a614725cbc42905f20bdc06281f3172d2ef62268bbc9b2f365c84991bf93ca278c4f48b67250d424e84988ff12ea282c50392151a06369a849c649212644c28a0c5e91b9144c64df8a19089a13c48a85093a12623545e150938c92388479c844d201b2f0c709c77b1871365e0e48697121e2534506898513d628c486c90dd2576215c5ce88c710ea235c67e8c04884f365c89881c90d2e43ac2138a4d22f643c48df4427a262072434b8da903921a5c8988d9723e6450428190eb21264adc4f6891312a2262451985e9192a47d403a91590bd211344e1898912a2244c4d5900d1f4e109c46286c71c263c345c3878d11ae2e743b6854521da03fc3cc52b783921a5c89886bb2281248e5d78aa711b2248a8f9cd972262072434b90eb23e629345108a1322f643c47fa5141948245044f551f383921a5c8988d9723e53e6e02183b906463e6a8f9d1f31c9643ac95b8a41242e43747fa52b79b521aec5198e19250f17a454951f3a1d628644f2890312f225045038a1b144647e42f48c23192a23548f99286a55f140c2d98549223300f42964fe9885244626cbd13103921a5c3c089258a0616cc59a8549228a365c29847819fd224943c0528b877227927f4d0eb0f024a2c7f789b9141e281c4f184f11fd233ea7f7cfef175d4aae16389eaa54727942bd82c7063214ec3e5528ba3f248d405086cf09e211348a889c2a50f43ac5d78aa711b21d4c6d45253a056277a91aca0f0d9e285290bd105148147e650e86cf144544c60e486970e32379483987610dce00f4898850325b216ec2df8c3d079a463a898c1c90e321d843738de520e61a5c8e886cd21d647e41639130a3f349143e58aa7175e27d28e8c3cd23a219d26e6c011002a37328f7c6e9124e47963858760a38f351458851b3a2e228da70bce170ecd466627585b515e1465e2759080a2bb0c744ed5151858e452e74f8c389af3160c6bc858aa1a704041918314a0870f2c1e685809f7b082c3404fb9938619444dd92b713653eb626a848c9987006c32e8cc299b325044bc8cd88907021c00c8483029e162a7d1c28102da01a27c0c64913ad2e9e5d388c49def135c26a841901053b160438fac9c2f16cc96c4cab9a8a161262bcd452066160a604d221246a02025e0c2ab079a259e82380150026004400e889f058e13c470b49278dd236321d6c6b304f60eb233ac3cb079a30b20f4c481242d07864f88c091441072603d8699007a07a40e4897b03c234341e792a712cd078603d8699039225ec0f481e118ae25ec32d86df0ce9078634c807b039225ec839870b19de078233acfb9233e1acc2c0825f161907260f4807b0cea182c3018d0d0dce07243a08743150a170413f915083931a640f48a1100f619d42268d0d050a180c306860b0bbe27bc4e2803d149229cc5218651058e30e45008889111e231c43b92cd0796140c4938dbf0b1a072233ac1e90cea287c4f786991422271401e807b089a13c45e082c70446280444a8581236a1b3436f8cf1232e290a5e0c9ef0dca1d9c96e8a43058e20561118651114e3e0233acc2103d201ec34c803d0cea290c328850313de28444e28a49102a113461c8a0111122dd444a8581079a46d43b286ef0e163ef434081f315c6276c18e8ade912b1b9c1e58766902b07a4524807b0d3200f433a8a430ca2140c50889c5010e41cc822870b0b1a16cc2268c390d02222457191e48ceb1b7c96e876683d31a6403d81e912f622542ef860b0c1a205438f88b3176e19d49539199002a4a8a40ac07b0c1a182c4bd803d04ce19d60f0807b12f600f438586751a3e20524b3c67503c1225634c81e912ce01ec44a8bc118af078403d803d0e16197432f86751a3e2c3440a4bc180f61a640f48967112a41cc38581e0912b196c36f8fb9233e1acc21f825f161a004438f8863006222a444a881d003a11341118325117622cc2788747154e29c45db8bf7032230e434987050caa3bdc6b684c70f392c361e8807f14df142c8ae496792f601ec4b3803d03c219d45378aff87924ab2537c07b12ce197432f8b0d14de020a4b3c65b0dbe15fe359825720fd10fe32d8cee83d3) (ReplayFast.packedGroup 6 0x12349148cc2805300a451f8a2113e23b3450982c709e2192417741bf8a9e38a2014cecd037e0c6c6ee802906660cdc7b38b4313d6275c4d48a0d02020de40074b439ece2d0c89389cb136a26743c089e29687192427887cd10ba2d0c43d87f5105a215c4448e9f0d8a2e4c9618f1d15ee387476489b91c66273a014c9e113fa06fc01486491bba3b342788ee3066a3d9c42e88891c3a27d2771c64906363b344258ee31f2500a601481bf1bba3b342a78f930c920c6c7d18ee397820ee47714fa3863634741d98ee3858e3a7e27886491fcd377650d89f706660cdc7b38c1f140d06fe0148ecd0e72153c0df89eb133a449c4f18649089a26d45a9c10104463e22593c4f10f030ca459341bf8f0206fa337c0d306f20b0427887cd10921fd45a9866f05d11e0676680290e72153c74f8781143626a45068a41138213c41dc8c5b889a316a3c0cecd00521ce42a78e9f0c922f043c08ee31f263e8c7b38af31bba1c342134fa38c9213c438487d110ba202c41088d50772040453383190d16150a7c9c2c716853b8e48189791346281c94582c7089a040476e857b06313b763248803100e201442e8aa711ae13ec27e9153171634bc5314e9f8e3234745df9073112a47425e0c25b142a26c42268f92968719244d084f105df3a7c70e41bf93fa00a476689f70e72153c32481bf0e661c3438782ef0b0a163416389f509e246fa0dfc7390a9e3d9c4e681bf167f0c7c4cf41bfa3b619244cf80d305ca1fec3fa8aa71c3a4ae2014c0290e323b345608de520e61b9c399831b037e0ccc33a83cd20462f040088015208e004c3fa8edd1256227a0dfca0300522efc1324029837e00a44fd42ef81e20be417d82ef1f4507961408068837f4214014c1bf0242079418d8337005228dc51889e9147227544df912912560ee45a18dd280533d9c59f8ee30b4600a20f2c1bf02423b340f28a37146228644f489d5243219242788e0d0f9e222446591b7055a38763248429156e38748614ba789961bda0f2c1bf024247d43868585174e43340f24ba7825e2e9c0f2ca3f03ca29325d3cf67167e2e9c520825b23ae28525d3d1ed1fde0ee45d387b8a3db47b44eb51f59d9a1cca866c5a3167d04867668af306661c3439c85850b06154c09090810902129423c86f70e020a8437640f1816a05ac0784121a54a0484866819f07e52a9615e8707154a0be289bc9cd058244dc50151eda50e273a89bd2831d06232a0dfc1bf226d475e32491bf885246a289bc9fb210b27844fb8a03140a0ee45c389fd11f625c46814fefa37e27aa0dfc1bf0f01363e2ee8d79895a1c02014c075005227aa59fc07513c906fe59f8ecd009606fc19b91ec837f397439c87330aa61c2c38681bf0bba33bc86484a90dc6162c6bc82f103d604920dfc1bf02f605e41f983f9024a44dc15b8d8e967f3b341998b3f0e712fa61cd817925492cfe7668af30e1e1c3438583331cba16340258553210a019425490c719de412491d86b70b1635e4366801705e22cfc726812506e603145f48fef226328c44f48a0b0c9244c27f7cc5110922c4c56c8c231fde2902794d0f124252fa651089e517d2288a766c18d1842326e0c68f2123ea06340e48f29158237941558719259e2f6402587410b82170c1e98ecd0332067c91480f319361cbc8eb4c9b99361cd2914c0190a163eb42c54f29831a3c848fa818d17b248aa014c64900ea405c4f289b513c63ca44f4899d085200a43838b249a2f277c50a89c904b6345a8fac86b031947ce328900d9d3e2eba7f7cab714293f76080800e987b01fc041808118793eae28185b31f5315242964fa7841a3eaa6cbc44d09e2316e11183ac974b2e94346492588522852491c27d04fe0bf2213c06500ce12042da8c5718b5103600892c0831b109c0e48bbf00961a5c0c68a1513e61034492844d232a27240168cbd058e088c4d888910a230c8c0808510881b072434b8427177e0634520864913e628544e48a23081a43bc12d892323ea277a491c25b14462904324919b140910360e48427177e06345118a4d1472168c50a8697148210a432489f3058e49d20c6c1c90d2e06344f88a13081a24942268a37147e192480689c6881b063451081c90d2e28fc3248a1313e2109c20690ef09e2248c6ee8a02924727745e382c123e510360c681c90d2e28fc0f2c64923f9063621381c9177e1a5c0c68925081a27f434b864903ca26d44f189e9089a17a47098dac83cb012c03a802d13ea26dc22683b9133e0b1c19181e513f500b607583350a9a00b2206c1c9084e06344928bbf0d2e103450689eb138228c42268075081626a41dc9292881b0724213818d124a2efc20689b91416278c03a840b13420ee4111810106462f0c52d8316881b19240e4818d124a140c34b840d11ee25b44da893513d2248c22685e90db6365c4e58f291f4e26742a68f67063a30e4653cca711113e9e2f4844d00860ca47d388c50fb21b143638d710ee208f26cbc44d136a102c4ce85179f5230e2206c1c9084e06344928bbf00ea102c226840d133226fc2f48bc315ea3722206c44d0c9210341dc822318720404191923c881b113480689a68817140c70080eb0a9a3f7494b9056831b07246cb8697031a27ac34b8a1b09e2283422689c10772088c1d689a90e7a27f21d6cc1d02020c8c914885e831b)) (q (ReplayFast.packedGroup 6 0x45e433a82c1257619bc27887d1104243ec960869714194b0627887d110ba324441088d5089a4afc50a84b9183119be16084f1192219bc22689a08ceb19d495dc1c5066e153c0258fe2a5731ec439c527fa1f627d28dbcc4d24fe46da95bc69725470cdc399527f85ba1924328927f252b27ac4f692938d2e12e214eca4506f20a72943cbab11ca1aca93fd27f25070b7403a527f8ca2192493a92678c1a182c8fa9266a4eb1834305923d8e32194432388e3247a27fa933c011002a004c4558a73113d48f668390aaa36f313491e91b698bb0f2c62e523d8bbe48f4924d127256a346c42b523f8c1618348fa9046a47b0b741608075247a177c305860d23ea13c4648844d115148f603a92378c1618348fa91eca44b30044d8520398b226c28fac719079642aa8f6c011002a47b2454c011002a004c45451ed802600728dbd1b713c1476e6208a92a3a3196c68351b7989a177c8bcc2c113ee13c483089f4a26f458c50950cf84fe1bf23dac6970f69433627d844f192131360068c9b189a19243288a43147a0b7425c4c4d801a287c4f782c109e21f2c5538a11089a30e44e24c278dbe1d9c35891af25ad209651a8955131a245c52485a306f21954329864909e21cfc46588c5119a21345ce880d10ee20a48628a8d14f61dcc3b787c5104a1f046268499184e10bc2a184df01523b2489750c581aa169428d4d6581aa146a3c7ca3509e235945ec8a488daf1b5c3c750358cc240d2841c4f32105115e6108456a17f2ec42e687409bdf0c4c0828103219d30166f78c049eff37bc7bf5039969e40e2847c2c7249133664818cd894e710fc5394ae38a062b8a10cc14d0431309e01c8c26a10b1c148624bbb88a22eea39ec73d037d1fbe04987ee9a7b0f1469e4cb385a232ca828c22320a136ae1e28daa9577019c55d4d3f80ce34fa825c52b25293c0e0d38f02a06b1c448bc50318ca242fa62fc58f18bd087632a821ca0470b049124fdd8a06412a7dec65f1f793f2e16e91729f8f0b4c8474fa3811240d2238c49508e13e4e2958fca9dd30b448184e1d88223ba26b2c2c10b4632ae6b287b8989b13c45ff861f0c4a17ac0d84be98da6089c8964be58146092a5e0d28311963d9c3e74a8f89ee2802344c65b111619f2006c00d1e421a223dac74300521d0432e8a85050209fc68a90cb0e011a260068ecd0e821704542874304fe04863808d8b09d900a693f8ad6801f2aa4349400d80523b34007800d066604840df8af30e161c343878689210216d470e468985ee0be410780f1195519d64f28a2313464a2c50389bb0af60404226901b075a201c38192668bf713f462645b1841a2f321bac689063104867668029001e00341998d5915e604843858be90bba12bc33d400d801e00a4766855b1ece003430c81bf0bf627c448d8991144227744d7831f020219d452691ff1aba2a3c401837506ee2c6c6009237093e16c22fdcecd09723b345f281bf1ece2f042fd896d13ca24d489389cb13da267445380d3063e04043da880310ae04643b58f650132150c6da87990446113402445fb9d9a06fc5f28bc10bf613c47b38f9313b2266c453810110ae150c22689ce9f270de42788ecd037e0ee454789ab0ca2229c44489a1089a3b8e61c8998951f034c18f8a8e8bf73d9c4818979128227449458a1d23f2268c1bc805b063e200c4028b75101e229c46b8f6115be435427d875703a209142fd85fd14c12f065e089f297cb06fc7b387191a3a3f1c44a873320e6004c0088be5002a0c6c8118eed003a3f74454400d801a003c0148ecd0cea293425c8a450ca247f233ac7191bca41cc33a400d80523b3425c8ecd001e3d9c0068ee313d2449c4f989ed0bd2382a771cecd001e3d9c00680749c3b1fdc2c142ef9006016a006c7191bca22543999073079a0c6c19b8be5002a408c00980111dda3904006801c801f280c01482ef001e38747668e9f13c23b4e50283b91b2f27dc4cf89f51b2e26da5e0ca470ca22f0274fc54f066a1ce270ec7191a3a1d8415582ed07a533863208ce10b0d003e177800f005112e632d867b0cfa46bc769400f9d9a3d9c25c870b0e1a186c0f580b91c3a27844fb899f13ea27348ed8101063e003a70ec54f0096049c0e081bb029e19ec00c91af17b6160a30dc70d0e161fdc2c544b99ece1ccc398831b0a9e27844fb899f13ea27348ed8fdc85df280c25c82ef00523b345c8861b13d227cc2f4920315ea4ad230dcecd005212e41778b9113ee186c27882c71c392e4632d867b0cfa46bc107820d2091186e6ee85a30e26196c32e865f0c362e4439f88c1066a0dcc06e82f8897300a476684b89c3b28e49018a33114e235225cc4b913c11fde8d7867a8cff1c647f5884a85df0bbc38c8ecd0fee19fa177c0290e323b345df8ac10dce1b946f283d3033e0bbc388850b0a1238d403f867d04160aec3804e0fa476239435b4ddd8b462814278900717852e464cf84f113fe281432885e91849186e16388cb118a2c4c901825b0c36291a25cc9f713f6168c25c91370cb61c0c33d841b172112e62d184b9226d330e0f98e0e97232e449414b4382ea06a233fcde50e3200a4766873315821b9c1e9833905db379438c8ecd0e662b043728bbf05da1c442858509178a01fa176c19f1de616142c584a9091a197438b82ed0cfd0bbe2c2858b0952) (ReplayFast.packedGroup 6 0x1a5c64d8fef178a1c4432e865f1e7a053445b8f79041e39741c78f03239e3d7a690c65d118122de16888b7029a36cc65982f301852f165e291e31a4246728f1c20f0cf946767e08069028a32ca7f7cc9b0d0a39fc34b871d00f616c47f78d210e16154c39b4fef85a23f047e282f9041e03c46594c9b93ee1a1419a8e7f10d613c464d8a39149a291c2d18651189a22244e4924d1429326e38e807b0d0a326c34b85b11cfe348432389fb0bd227fc4fa86cf1fe9348633d84a71a4139fe38e807b0d0a21ac168865b0d2e10fc8ba8fd10cfa08341078e7f21f23f0403491dd07b2204c03f850b01c2086273fc4811a4310cc2578cd51181326e19a8bf185a23f047e282f9041e039c03447b58d0200f433e468597e21c7403d8fef0d9a1ed43428c9b14721c644c38ac120e618347b84c9b8d9a1a5c3678e7f146610fc33e8fd10d621acc7b8827902963204864850b05b2326c40981a523391a1638e807b17e23fbc3da89f7140627348db897111f61b342788667140a17a436d86cf1a4227fc32d843f22ea3f4435886b3011a238c20d885702fe3204414853f013e21243428b5d05861f327f7c71d00f63fbc46b89fb184628148dbc719130e41cc95688e30c1a1d928c1cf7904c53fbe4fb84f117e221344e687b5249e106c8ba8fef13fd295e2278a56a2631c6489851758d2e33da898c98720e61384891c60d20c30f443b24fef8ca2460a702c719130e41cc70291ed0c1a37927c1c5a5035e1882586c3d1029623a4042860d161a3b4e24482149c4f122435c4e1b91ce121c3748ac522da45d2702c3cf25412fc638e807b12f62fc26d8c4870dc221bc562808297e3273450189f717e228144fe8db113f537763a88dcd8d9a45aa6d8c5a311f624e44b88d959a062e1c2f48a9309e22eec32482bf0f9e0efc43a912290df19844374bf18e3a01ec38c898720e64a7c4c38de507a22fc46164c9b810a052c2c2858b0952365472e85dd06de05e410c8c81091a006c1314c818912097c03f4bf1930e37945df914307a237325c8c00d0c020ccc30186970e722e44317862d17e20adc1fb82ab0dfd2fc63768db0904b04149204689801a180c412868896cf0adc3718f8307f2420487786f8904b003430185df09e220945b34beda1020fe2412c8250c92283471390fa96cf290450a8a738c923772344ca1b140e288c2ef844d0c92240c4bc8da71782325446b84fb173a1db48f18b8a8cff19fc18c89d1001a18142ef92bb25263d9c4ec8651259919fe00683190c0a177c7c089d109e24aec612899a863327844e68319001a180c34b8e9f1da50c6692489f7001a180c5f6407b8cea0c6450f89db146a13c433f8a4b00f6251c53986470c92194451e8a430d1229242d1808d200e215c70d875094e70c6433f8a4b13de251c50f882589e22f0233fc67f063227bc5b388250ca229cc521408d96360232539c6df236a29ca412ca1f146a27bc5b38bd91492168c27882c72352106c4f78a1f11161c2c41285df193619ea412c4f1058e21744124b6797b20b1c51e8649143e13c451a8a490b4646a42148a109117222c8398d0d208642aa445c76520e6410a344c88b0d1200f4340467f94020c6633a867f063232045f8864917b21c0c70289e916ce27cc7f789ea9c0b19d433f831919022fc432886490e06381434b8b91141e291c51983b9177938165208a3107722ef45064bf18ca21924933800c863332047028bd90632449c4f48b6713e62fc47f7c9e50d2e322c385900718962e444f64bf19fde27ca18ccbd91c0a41845f8800d1c0a185426c84cf063236c634b86f686330c642788e05001a177c89882c70fa21f3464887cf16522bec4628039089a4b0c81c8a1497e30c647028bd9066600340d381a503360fcc1b990811b622fc4830d1fd149936c634b8c8b0e1619ec8d784af1f3d2fc600685df09e236c4898804b0b46049439f80c517e136c62788db1184a269a6d8c4f10b461cfc46588c5119a21345ce8b1310ee314474492030c4204446d843199c0a288c00685df25161d5446b8b9d24aa00342ef8a2325161d5446b876d100a0b1c2bd83190a7a1a42702c00d0c1a182c2ef9237247e47d445484f11bbb0b1c8304c81801a272c03a860b0c1a47d4270467f93c219fc33a8c81139a21ac4fb864913fa1a5c32389fb1bba280a640d275001919fe4f086750cfe27da626cb1b118e21746408aa48cff003433f8bed8bbe13c45028bc19c0a369a33fc67f10d6273233fc00d0c1a182c5e08bed1a4219fa5f6c7191406443436f876307a61e9e14f82a30f4d2f064ea84f113ba168c5e0478f85521d8a33acc4d053a287c4f7878f0c0a1804301858100f619d45f6865114860adc37186f897db177c2788e0d104b215c87d8a108f1f0a744f78a1f0ab61e3c33a8bd910491e3e14e89ef143e1e3c33ac29d140119be96890aa853b313416e91b70cde0a74324865125290a7630186050bbe4ae45ec87050c92194433a82dd25762fb434b84b905392fb651f8a0d13520de487d885716ea2fb44e052d3838a153c7f152b985ba192432889fd0d2e12e44ff52498c9227f2337cc4d0bbe49248db8f210cdd45e695c8730a26f0ce439c466f858231348db86030c0a177c8bc86750cde44da966c4f10fa23244410844d1d124b0608089a08cdf181430185df05ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18146af88e30c361fdc6d1814501e234fc03484eb179e2cba6d1c2d116ca0dc47e0829b165d186e3028697067244dc399862d0c36022c14f86fe9abf041c2b786050c02177c34b854f1d3e1cc425c90870c361fde0458d128c371c3c3858fa10c36051433e8eb71f7d186e386870b1efa16e43fb85888adf1a5c0838fa11ebe15bc04484e907b229bc87a81c70b6a16e46a28fef1b160ce413b827f22c21cca0e3c6411a56071c2c281731abd15be0838f5f21e643d430d88e30ade16d42dc8d45198a3fba2b7ca9f1b463abc106820f0add096654f8259049e15be2b780809b473f041c884eb1b45186e87a86971f420ce447191370e661c2c386870f0c36051433e867b1d6e234c8d783690b0618cc68750f580961a5c7d0854f1d3e1cc4385870d0e1e186c0a280b903d619f4093867b1d6e234c8d783690b06022c1ec829f0c6e1bfa879d175235e467c5ed843909d618ec2a78ce09ebf1a5c0838fa1010e02140a5861b0e6243cc7af86ed0c661bda879d1751da63e648d78bdb2271421e8f690872139428668a867d082610e2843c0150022004c45490871155424e5ce91488cff19fc4e5505f866e4b4a82ec337212540ee32d91e096a711345a94c7b857e31ea7f7c20f19113e66769814b14de23a403f4ed3810a021c7694f5f829643942c291af0e2219ea795c2b70df13ca64e3822322493bc64e48a41197a0c740ff82bf24bd29fe4898951131229fa76ec90f129a261453f4bef863e2fba75eca5b1b593ad67538a3e9d5f0b4472681451cfd0bce1798e7e80b3197c02c4e7fa4b60dba702c7010dee0a8415d48b1916228826d9c73f20be38626d8c2d71d6936ae4d586bb135136962c58f2b0b0936568aa897699b327344db926113fd328e4db90f313fd2a263a4847d20d5085e140821695071c3439948b795061d4a456cef10e7d041e083871d00f622b445b82d117ba0e1c54483c919373f7c1b44b979f320fca544c8b7020e1c7403d82d1070e2f744568a891432286c4dd8a231fbe19241b483b3170e281c46b844d21412a260838bd9115a2a245188a370c9245c44568a310e3a01ec2788107116e2f7410a82131416019c8cd4a8989e222dc08383330e3a01ec168838705f203145ee88ad17b2328c7ef83690766326c2d18c5110922c4c66c8b971512285266cd21718462902651c4f106660b441c382f9018a2f745ec82151936168c6288fdf042621241b4929b1626305264dca3f14262e5e3248b96916f041c5ec88ad0e3a01ec45b8719079238148fa90730eca448c61685df081a3dc42d18c19952622a245bc8ad020e2f6445b89d1143628844dd8a23057e28642f4831d0c9225044bc8903140e43342268c951dba30e466c8889154e1db41e0887d11b233f43638c75184522de456810717b213c445b89d5129228c451c8a370c920afc42e87db100622244df912903fe0c7487686c7046a0c448a983c10fdd22de456810717b21c7403d83411162168c45b8649183217a468b4c198b462a4c2d1893d139e28544ba88ff1b2922de2d184f1121e25344c289d71482270415f85e9063a2eec2498c231a5e1b6c3ce92bf1946217c4058dd8916328fc509842912b122b6083871d00f62f6460c8bdd070e0ccc106820f0d2e322c6ac870b1b5622b4659919d029a2f8c33d86f70866020c37648ad8d2e083c106843f22ea106c45b90cb0dee1b346d288ad1162308c46b884d1052007464d91ec916322c464d8f70915b22b464d92729b4b22e464d8c2c9513168c2f48755151231426c7c48722da162260cc10717b21c7403d869718321c641e48e0523ea44c46ac90730eca448c19b85df185a3dc477685a318d530660838bd92526306450c89d1143a26ec511857b057e312c18e85e911ae382c402876d126e1a5260cc4f11832275451c8a33057e229c4448ebc9833363c34b8c190e161ccc39883370aa530662d184f1011a401c42b8889183217a452389c9142a19449264c1997ee306450a4d8f89e2277452282bf0ca21f444108f289a0338d4380401f909a1f3c28c82cb0592007a45bc43323ba43e2342c0132301041e45b868510d6041c8c743aba36628c21a7c2cb0ee5041e38e807b0d0a08548db8106842b0b44331825f1fa21acc370801302960dbc8d08fc0820f1a1438e807b05a2041c3858db1042a369438e807b0d0a0b4443581070e1636c41a7905d042a05341ec80111ef2133c87a434f842a0b4440981a71d5e0dcc1d580c5207508560a687111a0239fc2c541078d0a21ac45b871d00f60b447e882150032142c0a68db31ebe1c5c0438107069e03848e08fef0e564a245b282bb1b1e3c0a8e0c2d11fa236cc043850b029a041c1a780c51f8a0bdc2408373207740ec66a4bb989e22ee281dc58d13ee314442688cb238136ce67780109937053428582d1010e041c1a782f51afa204c64d434f829a142c0618db30431041e06e81070185085638e807b0d0a3f441688db111821c3492284890d0a21ac38e807b05a20d3c0438eab042a16342ef881306e63f0425788df088614fc8e188569b6321bc6d8808124d13fbe0a682d11f820bcc24080c31b66162a7afcfdf04260a046be4e7f89023f0264dc14d0a160b4483e8a6f0b160d5c240903a916f1c7403d91b7116d2f1632d82d1041a49f245bc71d00f61a1443582d11cfe) (q (ReplayFast.packedGroup 6 0x1c5a10cc6031a3a0f3c38c8faf0ec21cc401e822b255a134431d8d4504321c448b6820b2309086626a80590b1605340798ef683d7113429141b78332190a07ace7f1afa0b5c04040f38cba197c041407d820e1c7403e829d001a0c6433f85df0c0218141998b910d1227944f989e3208e27ac3248b6701423fd203ec10701e601f41688bdd070e0ccc17c80f5036e071e0788fdf06dd06de025905c81eb0ccc07a83c7070e2f7464592bb041a083c38680f11a8a32cc2c491af22e903d61c38a6907e60714078407d81e6041c7d0834100fa0ecc1e383c5036e012c45881c71ebe03d41d484e904321b840f583ec843343ac25c821924a61b3c30e89aa836f041c34b92bb036e13a4300843d07d906de0db91ec87db13a430086ff05720f946a28640836f3bb445484e122660404069831f00860afc11188ec80fb041c7d080f3036e021495d807d1f7e0ea41f686cd0dc643ac25c8219a1d608642ba8fe910f62b645d743ed81e606dc03e83ed020d12e650a89df089a3bc21f6c2b70dfa13ac8379223038618c431b806904b2220a03ec2b7020e1a5c03e8b2f054a41bc91183690e1e356c39841b7820e3e840798341036e1b3425c804b1162071c07a87f71ebe13a426a86e107da1bc401e90a320de0fc418d84cd07521d146d443a993a20afc1d447458e8a0862441d1bd15751d1687586bb0aeb275c27882bf20190fb60838fa1036e03cc25c804b038e03d43fb8f5f09aa13a41f6456f941a49344e044cd98d228ea10cc219139d12e6083869709721bb42748601087b13541f6cd8b05723514320858307da2a0a0dbc1071f4203cc03e804b036e071c07a8a6f021234e40f58f5e8753281c60f8a1a8433283c5069261137107ae2748f4b007a351432081c3244e01a20e3c73d0c0a417a0dbc10700fa3e840df80f514de042469c89151ebd03d630086051ebd01f608386970dee13ac83786f901ea0ae4469807d042103d634b90a081e7041c7d0856f01ea021407982d1036e1b8c15282ab21d60da47e084eb0b6a071c2ef843c836f041c2b780f301ea3e840db83b3053e0a8c37c81eb043213ac7e0902f239e07cc50290eb13fa27d44fb919115a508660838fa101ea03cc2b78d0f036d07ae7e8821521de19847e08d7d010106de0448455020e07ac7e084eb0432177c1d481b721d610f621e8da913fa481435d909311ad10f65108a4d142645ec7fa43a9820e07ac7e084eb0ded07ae1688b6506d205140a68fdf1c9903ce07a81071f4215bc1a080f30dc6099445840f3887a177c07983b3140a27dc3aa88d7173a49fa079c43d0bbe03d404484550096041c7d0856f068215d431884eb0c5218b41d48089226e1cc4387862701e6006426640f39b3a049c0f580f302ee39fa313c70b0c4d15d621e85df01ea022422a81071f4215bc1a086f7075306dc4588a0513ea27dc90283a911ad06de12e90ef15624aa40a681b6887b03d42b7857505462814687843d09ba1acc32389f713ea27f42148da3139915d607a808908aa041c7d0856f14de08648ab81b7140a10f64fb8cd913f90ea643f876d1fd2445a10cc085038e409c6a241b7a2d6237c04040f58ade041c7d08bcf087a03d416881b70dde08641ec8a6f038e16d42dc8fc11936322210cc03d0dde021c3fb84550dda066410a90ef11be19047e0807f251235120dbc1070ade03d45e7843d036e13ac27488e31f820b440a583a906de16e46a28fdf04ae331472641b785a206dc2ba83d9043115d616880870aea066432086430b6a16e46a2854f0e5e33146448209220115d616882199abe1bf20dbc21521de3f0487c86fd233e0f6415d928900fd03d60838fa1179e10f40db87450dde0f6404381990dda19043218ed30b7235142a7872901ea15d46d8821900fd1d160db83b3020e2f3c1ec81990e8a190c2a78d968e8b0d042b781071f422f3c4588a05036e0f640d1814b076613ac1d48d450c661d144fa89f713fa10a488e88d7230d1d1612b86b30e1640d439a80c5063627dc4fa89fd136e273427887448753052c54f90e5075216146409068836f041c7d0856f179e10f41a081b70dde1fdc0e3858d1162238c37089f513ee27f42148fe911062ca463041b7820e3e842b78341116206dc75782bb04fe09dc5d08264836f052c0db82bb04fe09dc1b64eaf820e1bf426e84e9081a22a48f684e10c9210a46d1c2bf2185071e0e3854f0c7506de1a0856f020e3e845e788b114de052c7cc8da913ea27dc6d18339021206a40db8f7d0e6a18e437e4da3820e3e847cc814b0a9e06ec31f8d451ef20af487589ff0d9e13c48064bcf8c021814471443d8ade041c6d18bcf07b2021c0a58eaf0dda3b4c10a843d1e0601fc86b8d451f824a22757c2d10dee13ac7e0901506dd2f3e0838da305a23e845e74da3820e3e84757913706721ccc386870f1b460f64043814b0b0a162c6a286330dee1c0437686ad04fe0dba7dfca21147e284c4ee89c7164e26ba7afceed2266103445491ed164e1382757c04b020e3e842b783410a9e1ce439888b10e1a368c1d983d9010e052c0dd81a30b0a049c2c685b50b7235140798cc525120dcc13f86f90d9a402c30d4da38e1e2f3e5e78d5f857609dc13f8368979f1be43fb8d8b11c51fde0438f990dd91ec638680570b09186e3d889de8adf041c34b856f0c02) (ReplayFast.packedGroup 6 0x22ec553928d25661aec12c49919182140c15a82170b66160c59a829d09d232dc70b86e705e218fc2a58f0091830ad410b8b350296140c2d98583053a13ac274848d1f1e1d7e1e780be853b2cd42d9925d0c82152c6954217831a0a740e4821720ae16ec4604217831a085c15a829d132222540e485030b061d7c9178ba7196d26460c6888b0e1e22541e487670dca45f214ec18d1402085e10b85bb13220a7415a8ecd1182415a4c8ca83056a0a7476682171322335c2dd90570b7e163428182650e7e478c107865f0cba0dcc8d18c3c9323085c2de829d14262914328844d13e228dc4c8891b0e3e22d445d8aa7258e2eba541c2170b7a0a7415a8ecd0b76415c2c688b111830ae4090429d831a085c2dd9057056a0a7433fc3c903920ae43b386e51c450a7610b867f031a16f42dd9057056a140c0e4918f086a2454460814d053a48a42c584cb0df609dc13f8d7c8cff063410b85bd0b76415c2df81c90cfe0ecc541918f15c61a0a541c18d0392463c33d86830cba3adc13c8d7d0cbe390a33fc18d03920ad42818a6f0cfe0b447e0836904f232a233fca4f0e4619fc385867b231d19fe3b486cd0cfe19ec02c8d208cff22ec553928d213209665078ab71475085e0c681c904b2140c15a85850b06085c33f80b90ebe412c65b924b17a614c41f083e50ab2220e02581248ebf140c15a8585031a36fc34f819f20891a7e61085030b0a1d9c37282f1208a1114296813f1cd6048c1d7467f842e06340e482590a060ad42c1875f1e0a48bc65b84cb0d3e220c38591e30cfd1a7e0c682170ebe140c15a85831e0a32dc61081c90b0a04bc34f88839d8a48c234fc70b149e3d9c39188b51176203c5538a031106273c4e589d924221a7c6584883949e2dd47a089e08ebf063461081c91722463a10bc18d0392308412c8503056a16142c18a9f02963e3c3af821707921d9c3b287599a9e1d623afc5031e0a46ac48a8d74842f140c15a858304b216140a58f8f153e06340e482171e6219ea10bc18d1842140c6df82b50b0609642c2814b1f1e2a7c3ac82170766293c39188bb154e43ac2b78a030d76342a3acc6e50ebd085e6108503056a160c2c2814b1f1e051454f87690e161c3c3af84791dae01a41298369042e43a212cc2b5112a06340e48c210a060ad42c18089196e02142c28dbf208a1b9c04483cf028a09643b4870f06d20ec41d48882856b06340e486030c161d642dd84ed20ae3b3c0c681c90c06182c3ac85bb09da415c54186e705692a0e306860b11c51d6661086030c1a182c0c681c90eb216048858b67086e2f323acc18d03921d64301860d0c16177c5418ab10e8a307a541c18d03921d643018a83172210d421b86030c1a182c2ef8bcf183f00444548013208e3dc422688ab103a218c38f8651116a22ec4598aa7258e3c3a5e7c6030c162f3627686e70ded2e4628184450a5a156406f8f3d0cf52a0e61085df04ca264438f88bb11662a9c5db8b908eb330840c68a83221618340c6860b150616040e486030a061d6402c8b671cda10d466a808096cf140c222852d0ab2037c829867a95631b9c7954a83831a07245418b670eb31d6438586030c16395a541c60d0c16177c55883c91a3e1d8c45486cd089a2a0a558c503156239b466a8b67086a01644604b679842177c38f88bb10664b0c4598bb7154e43ac2b78b6717212ac60c681c90c06140c5588059088a14b42ac80df1a4219ea15ac2b50df52e46875891b1426291451f844d1a622ebc77c927b17152ac6301818d0a0636fc6108a03149e1c8c45d8aa715612d9e35d8acf941e49344e14ab1a1d644342b74a839e1e304a48ac20b179922c6942871e829305246d248a59e2e14b2441c2b509da1bea3d3c2d11c720e3c13c836e8e8b182c30680148e6f140c30586e9090e36342c5866125011a2632482bf187207fc653468581be14ca176c54d066a294c01e873685b73c1435a418d85b646dc0c68bbf0c061c6436f876320e60b6c3d38744831b1c6483986890e32140c61082ed0a9a212c34b818d2246323c342475f8026459a0c6c2ed0a9a212c610868905b64a7c0c642ed85b646dc16d86890e8a1c6445286970e660ce417687650c1a48f444142ed87a61d7c17648a585b630848c748839dda22a482391330fef0b1c33247458e322b043b1860d07a51a2634487191a3e1b9c855829f0e8a1be428186fd007a13b429a84a5241d1dfe4cf89f50cca26da3a2c5bb1dbd1a2628185b31f56180c7f945178cca11343818c1c85b71a2460187190a0641cc8fa80132266005400888a91dda113428b8717057a0b6c37fc697113e1924332c44d04460c8c0808c0f18710b6e38c8af305b622941118faf0bbe355a28bd1f50e32145c3238011002a004c332844d191630e4452822306461dfa28bc647177e177c22685168d1318341e68de4890719f433d821100ce10e20b7c58b0b0605bc241467f85761bea30ec08500fe0b642664575996a1d42266d18306e112e62148c01134110f69128a22853b053414e8a9e875301946c9431981123b6a14ecea3198903ce15f89d6801b041c03e8603001a25ec38c8d1d07a20f3c0799073177e450c8b44219866a2b3a079c10700fa180c0068d1d07a21c647d787610432153c95684d509a233846a280f30a1245b45ed8fbc81e7162c0a6836301e6))) (q (q (ReplayFast.packedGroup 6 0x24ec49f482782de00a40b984bb104e0f2453788f9130207243b287670e161c343728a4f0cf60f243b2870f02de26441c38a6906d205147ef9004949f05bc65b858b0b0605146cc49918b4613c4875871f116a2c6c62888c710ba264439f82df13b1264642e86bb01e526061e4849f00521d943b3870d0dca221c7b848f98792127c01487650ece1c343728c2d110f052c3d88da508fa162a413c3c9225626ec19287670e461b3444347ab8642209a2b9c7910f1a1dcc3d581031ec912ee500816f097627fc4fb865113c20b1c5288a8e897705cc2b9834113f6280c4ff86510b4629444b888fb0e462a3c45a82bf1636231c39f8e9b097522c60a2901e82e72f640b9462391662edc2f5862321f6138a435c27904c505ce50089ff12f615cc458865109e21c8c459886b02e522c64358a4e913b0c342a1474788a21d1a3a2c6510e89209e15f84f68c4722f443b88b3176e17ac74481830c45209601c803511f11eae3cc8a7b020636d23a3c5e71dcd1d164f484f11c4119be01c80350e8d183650884291479182e50c8a651461127e0b7800d093d175604b89fe8aa313c404689e9012e28ca25dc6c120b50c361868690896f17ac7e7449f80521b9c0e480be86ab191c70140bf9a2602fa014c2ad0c1a182c01480130e8a00447b8816f0bbe34341aa8c2d1c8205bc8f680130022072460c871f103a00c445a88b3117a2c6c43b882918a2187c26e84b7176e2b5476888ab21f6127a25bc6df0ded127e27888b5117a2c6c453887710520b2410b800886ab00a4306860b17b2238a014c029055b05bc00641118b4613c445a88b3117a2dac58d8bb710ee33f46288ee71d123c7430f8621096e04420e5c4f1116a22cc42e8bb70caa3b9c4128e88805300a40e586eb093d072e0b782ad0bbe00a495381cb00f50a163b9889c839727dc14284f113f625c449c89e114060b1c2ea85a305e21c7c45a88b316d6072c6758bb719fa114422687ab0a810ab60148dbd0dd619ba014c16f001a12ec0b7800d005104460c18111130505ce4f09247139900a60b785df005201ec4fb84f101771c7c4598bb717ee27d2014ca010ae600a41a0816f10d60b7430685df02e61c8c18d83cf017641e20b9c4f1116a22cc45e8b6b1636231c5db887716b61cdc90989810b4620a467e873f042e416a014c16f0bbe0d5403d89f70052280c45882ad1c32168c278844d0ca24864648402986aa072437386f9053e42ac385802902e50d5650091030aa226440b783550bbe27dc0e488b511662edc413873693231c2c68f48278bbe13c404692128aa3463c1aac3cf06aa1d020e5c8b3176e3b9a0b9c16f13ee3d9c4ff89fd22e6192c54740bb809615447f181cb02d205c40b9908d01760daa3d5c71f117a21dc4598bb718b204140818a5f0f56209c06b8b9f042e10ba05dc0bb1b3915ce0b789f686ab2a142b983548e6f286487d8a0a8df7200c04c449f856e10fe0e486f884cf25a4752896484b33f4c561414f80ca11f403f814e842f127c24c861e83d329143258a3e831b22d45ba8c6f139905be21f82170dbe099c0b78259031a140c2d98b35084e29ac80181e90ec216043858c08887f085c36f825904ce3b3439b865b087e38d4359867d0df60a6c4724737842e096436f82671d9a140c4c88087150607a233fc3cb0dd61d9a133c16f04b2085c0c6907f254e1cdc133857f961a16020b7c259042e0634281816f0b662cd453590030b06120436f81c903d21d84385857f14da3024943445394262e3451f42b593c62adc4f5416f84b2085c0c686df039219fc15a8a9f02de196c21f8cf723c635ec33e86b308a62b0c60488e4953f140c04381e920ae16ec74684ed0df609dc13f827d14f2468c03f416f856a19fc10b86df04b229b482b8a9f1d1a140c044848702de020c35a8c4501ca239491642b5842e1b7c0c681c915c609642818991010e2bbc3b4870b03d2415c2dd84ed056a1aca0f4d00303d12bbe10b86df031a072433f8ae3132209649678503079a067c2c2858d11612b8e32d867d1563234c3594991842e264454fc67f031a072410b82590dbe29b4541c5bb09da1bda536c503200647ec822499199de1c2c839467f831a072410b82590dbe41fc39b8067205a19fc27686fb0e161c4c13f827d0ed232a47cb48c1841e39e239bc6e9090e2b1439b48a5956e28c234fc5fb10b907a62c181e90b0915c658688e284cf16f4536425984b206341338d0d0977072455842f18ca64332133c21704b20634306860b0bbe07245588745002222a40098863103a113438f9133015a22ec111841b154e2e2c133840c853b08fc9374259831a280414e841b0bbe09644fa429d842e182c30186df031a0724178860d05390bc682b85bb0ae213b435a82b584ee1bea14ec45511be471447180810a06229422242598e3e22ec41992c315de02b638f88b3176e22ec5538833089a34c477c8bf708ba3c3c05681050e0612ec6154217842e096428182b50b66160c6108b35031a072444a829d11821b9491782f11622411427586f3027e0f3403483f507321a7a460c5030b66160c70b876707da32da3acc54b1e750a7644a83c9029a052c93587670eca3e3c3ac4259831a280428182b5042e16cc2c18c2111823b344c88fe1053a13ac2748cb7091a2ce470b841700d21b348f190eb20f2) (ReplayFast.packedGroup 6 0x11341118243023e216c5538b8b19f61a4c20688270d9a45d435888c9235d023604688568dff00540098011090613841998739213a44cc22686ff111e208408f886d00fa15342a48eed22823dc237fc2231b121a4a241c2dd213a004c00a86ff001a090c2f98a85081a1a5c843865b09052a164548013002a004400e82dd0076199c7af905f1ee2163c54946ffa2661bfc38688a9063a113440b8eed066e153439c86890d2e103240bc223063a0afc08085171932026237fd133057e005400980111c023bb445488171ee2152437f8730902f22a47008eed102e44ca0e0c0e90382049a541c4fb0cae217253bca6902a2019465f4a6f82f6176a536c4ab095e1902535c54b1d75299651185a3149923c60bd86610d0212bc20888f100d11a862a683370e72285434b89c9089a1a2452045dd92fa00a44ca4007918e2c6c27982410a3209d40b184a10f1a1ddc02a87af10562264350800701ae0b7c53285dd10b9001e00380a5190d1a8658d84f30a3212844208429083a1b2453280d7014a028c42e86a12105299658d851909422a342bf8a7a949f069409549918d2e38a24c0cc17175d25ee25785d892cf152479a494fa026215a49fcdc11499249e501859313f124962c680290e82183247cca190c16146212dc25b00522112246c48d13fd239e1b78369033e022a458c3b306d222be17f89e09157289c51686bb1451222e0c0851d110f284c2148a3e910b13ac702484589e234d241fca030b3227da3d8c2ff1ba5027604e811c8ebf3de46c3836a8e8f232c4328da711f625c42c984f90ace1594342c73f092e056482d467f8a9a141c342467584460262311cbb718cd185610780688c23111c2258a6082270afc43d888514e21e0c3ff80990472044c173460d9c4a28b451b858f1441180e19082bf1f2117767ac8efe8aff3dbc16186c90ae3196442e44bb834a127a20cc7130e2a106224fc61100521852213c0190219108626884d90c850fb6052816314ed0f4e1998dca825b03b419a854d20aa04b2150c30d01120a8472b430d9b163402156c4f3145d078632d8681041e0834824816f895201a20a7c1851d7103065118925148102fe3068a1e80530ab40148603017e47bc1e980c10052180c05f816f061a12ec0f0867513b61c34213870f0e16410c33f814f0b010f4e0608a00861b030421041e1818202fc953857e818302fc014860323de02fc014860302de030433f86df24ca1d848da83c90e16309c31140c1817e00a430180c11d9a1b7c3b08fd90ece1c2c0f08c571a0e0f4a0f0c94f0df1030625d80c0829f00a43018c57037a19fc0b7908107ea0fcc13e8277227a0cc48748a79016603c40d440c1a54e15c205fc0290c0602fc372876701823b341f68ec48183030405f90730dca00a4274870d0ebe127c25d910a817f030405f85810bba27bc163816f1486287c2788651114e222450091b50d9a2c644e240c1818200a4301814f1d9a078437283ed0ecd078606080290c064ac40a7c0bf029e482c41389ff236a1b344e182230e4a22ec5538cf0829f030405f816f0052180c0f0870d029e1d1c47c83cd037a46d418686511fe20c6c1fb86f30572471a186cb45061a1c8a0a7c0290c060054009814e8e8f27844fb82c709e21ec20f0c1e10eca0ecc41f8fcd0e8d20fe27889e1058e1ec64538bca83c347b47e689f68183177405f80290c06078441389ff079203023afc0290c061d7a0f0c7b10052180c05f85dd11c60f243b2870b03c205bc00a81c90d76103433d919908711ec601481c90f6120a636086c30f21209e00a8011002622aa24fc49f04fa1bf20f0c4bb02de078405f84bb005207242ee8c2d0f6313a437286f68ebf35142c188b10b091776014860307a2052c89187b10e1a16d42c240bf8052180c2ee8ecd017d0c362788651116a22ec45988a7154e2edc16389e3089a0c3467640bf8dce02fa2eec0290c061d7a25dcf210051127e38587b4891b192c4fe4029855a00a20a7c0111b4a3ac4008814f091911c641085428843222c500417382963692014c16f084201ec2108173097600a4374847111ce127c3888926893f121c374816f14d639748204029893e108401485dd07660f343a3d047058e47348994551879a4992014c1730aa212ec210816f00523b344fb865b140627ec04688b50e8b2944391455182de108424f85510bba0f34311c967182517760b9802924c915464fb84f113fa278427bc2c71be510860b9849f005205bc210897b0afe1ba42438ac522da45bc2c58e5d028a053403488af0cc2431a210c173005210842a8870b0e1a1d6c27b84871b221ae22a8c1730052386c27bcaff084305cc27b870b124e13dc25d802902e605bc24f86df1f3230b4386870b0d66095c83e8421218e177227bc02902e61b7c3b444bb82e600a496744718e1636320b9c16f02e601ec0b984bb093e00a41e4888b0e1a1d9c37288870b0105ce01488271d9a05cc0b7855b11f213c40f0893f08e227b416389c3064a1c8c27b88b50c8e1542238c71f09e222d445988bd1636231c4498745176e21dc5ad88290b4647dc4128c510e7e1b04361816314fa0154422883f0ca2229c3a38623057e11c452f905b048a1b4c353493fa1d61c7c45a885d127e0b1c4f6493f90ba1aec95541e1948a19440f08c1291f305bc89589e51376)) (q (ReplayFast.packedGroup 6 0x3d607a8e7f03da0b6616c807e88e311c43e84c738cb619ec33e8e0f11a6387426a86b298df196c6d88bad0cf60b6421a807e98d31bbc322819b0c75315e37086e3002931468198eaa988b0b441b74c3f858e325a61ec711185b1acc26a86b6985714fc2a185e112bd309e2578532983f03a40bd85308253153419a80eb025130662a68e28982f21fc42687cf15a60b8428f4c1386de0da40cf83d8981317944fd4befa1f6273a5e9c549175e14c475d80e381c601fa5e7c2bf17dd1ede27981810a32310c06880c90f6d2f3612f927087771b6c1dd87529797194c7234011879a0f2c0084bafa09e42525d3c67d0cf6083c21b8068972303b42e48530971b11ec00a4b858bca28625bdca41146217945134509878e0da2041c3c700290206285850900ff01fc041808100292d9e06090e6964712943584b11827e1622586d06f078e0fd257aca1f0b3228aa577c5570c7d2b162f98a2c955317946b588791efd2a165898a711b4e14ec6ae4a77960236b2471c90115ea2462464ccfb1552004a45cc1f9000a31cc17181631bed22a6502802913f111ae2c9870308d5227e01a8037013121e63a882990ea9218e38c8fcd18ba00543038cc0903b17cc7fa45818be6333a270c70d1d3e48e40759297209d130e3a0867b095e2b5a1dac6b50d661bf420b84e909150e4692487ce850b3b143b184d90ec9087e21489a0838f071c17c42179626207c1c241cb90822c4c1c2419d85ce0b8c0b18275043d00c610b8518803b010c23240158022238a009c3251bf900460098015002200ec2c09133050a427438f88b314e22c4c45d8aa710c6207400e8ac50eaa1b6c1928223239a0c5c1c8870505960b2495e819116b90076142909d00761604899871f11662c4c01887510db6004c00a8011033a0074431881d064a3d1418581ca8063004c00a8011007616048998285213a1c7c431881d00621d3c0ef419d807616048998285213a1c7c4598a71162622ec553801500260044431881d00620c9411184bf033a1c1415f82c705960b2458c84e110f21b6c7848eed076a1dcc3ce83c101fa0c5a1dac19d0076160489982230e3e22ec55387050d22111c454419d807616048998285213a1c7c4598b13064a067453888b5002a004c0088863103a00c442e91cd077e0ed225fcb9b0db2130c34943b58a5e376453a879c87231c1c3818b190e9e47320cec703007616048998285213a1c7c4598b1311762a9c00a80130022218c40e8a7509fa13ec1c885fd0a7206721c8c28500760044009801509f613f42c0909d22661c7c4598b1314ea22ec553870310c620743aa88a9089a34c4348818f131d0a1601d85810052090c1c88725116a13e41424391a26600ec1928580850b00ec2c0828511761c7a142c0150026004401d85810722227c32483b5185a217443e874d2266207401887df154e12fc35d8b050c920c941118b1905960b246b18b8b098a0ff414286dc897f005400980110722227c324802904860ed4616885d163607cc25f801d11c600540088013058e21e415f84e1057a00a4542838720c912fe2cc8c3e876b2dd400a801300220e4444f803b0b0244cc25f84e106560afc0ff8b7b05c50e4600a801300220ed445c8391097f2b844714391802600540088391003a00a412184f30076160425f8f710b1e324c20d871f116a138415f88a7104e196c44b86810916019c10848978cb63b8225fc4bf0026005400883b51f4222e225fc02904860054008801310f20ed445c803b0b020e4400e871f116a13cc16388e310ba191c3288bdf104e1d0c1cf9048876b00ec2c09133002600540088391003a1c7c4598a71116a21044638b1b0052090c2798863103a00c42cc81810482324c0b18275094229f41da8879064a088c6e983431d92420c25f8566876b004c00a80110722007401482430076160438f88b5118e090458d818102c6166413a881d10c613cc64984a10f2a225c3c687bd0f222104333803106820d1c1ff8b85114e1b221c8c391002a004400988790076160438f8029048644cc431881d00620c944598a710446374c1da83b7058e2edc2f88ef512750e46464839083bf22cc5388223064a22ec553868f0e0a0c54188818f0ca61a4c7838bb70fbe077c080810316ba29ec78d89329193196c01480150026004436f88c90d6640b435886810916129410890b5079229da1c8c03b0b021c7c45a80290486209c32888e307923fdc1c84ae389f2217256ac1f91caa21721c8c015002600442708ee9099a054403183911a912b1601d8cf90b012a7e5bf8a8f93061882545c58f09e62c8a542c0150026004415f82c709c22d0443c486d8ca23f0a25ac2bf09691e5e42a811e8dff0b0427c813701f6031c7b087970ff9120e5458692881b24642f98df48817213441a403b8076238a03ec0671c0900ee454807d0e3200ec57984e12266205c9518eec807700540098011007644cc03e82230052090c34b88a9113e192422684f917163e24447810110423bb4633905f1ee101f600a8013002244cc24184e1081a1a5c454889f0c92088c84e8015002600442268b8b111e208408f886d00fa102c77686650e0e3072206c0150026004424184e1066642748998af30e721c2c386870f11521bfc15c840d00fa415c2a48dcb1ee2127c03485e90b06120467a440d9152) (ReplayFast.packedGroup 6 0x88c3ed88031112235411a852f21da12fc3f74c8f84460c747934c41810a304a614c0f7123130862819118951f17a44248b1b109a2c4c5af887319fa34bc43c8a8e97df0f241f94b998a9a1cd25bdcb9905c52cfe0758fba8a1739bc51c41498a0605242c5917f214d05262858019010e0522153c2a704552b0634b884a957b21046144781937e1e0451847b18f6228ca545c6e90dd600523d8c7b114392496372801091072cfc4e647f78bca32723d8c9ab145220d44ec44c385821f4225cc44d1f0e2fda137c9bd0be62722133c4b9184227e425c82670986012c137802d19de178457c89fa84cf12e413389f68973099c61084c31696286c5038a17137619242268c39111e20846338be1143109be137907709711dfe1dc8c3e897309bc59d82670986286c50389bb1346279432487f684df099c25c826f0efe419c50389bb1346274490e857b0c920ca402182bf15791dfe7b3826f04ce12e4324877f140e26ec4d189d1243a15ec194804315791dfe13786491ece2d2c3bf426f8986275c4e08a0d102e26a2133c26f17c2099a1c8ce591331099e3d8839104de12e461088831baa2d443a08f670b1a099c8eb89ce91071ec41c88c2109862dec65747b195c209ba31ac63519690e461378ae104de2d4438c91f5072200542878fa51566323c2ef84b91ece217442b826717dd0e461c8826f16a21c6428784b91842130c44183cd1f9a1bc436f8765191e2b843a085df03363d9c2c68caf07ee46a418d833719b22a2c10f426f8a1e12e4261826f0e3227d46208285158242fc49287b09883310413787190a1e3e8459d855319eb0ce439a4c4184de1c646208fa1167633bc2ef8ced8eca2acc1e88632988327d41378c411581323e61084c30c8e43ac3a086df1c5e1ac2560c4b9098633bc7b385df15822efc36690eb201931064fa826f0e32143c25c84c30432249414287b18c66220c36689fd085214644248ad9156d09be4fa8c2113f209bc3d88b3b140a278416386490be6458a3d8c4c313f909be261873b13fa24e44b889b7139a10a4111831d19ea1ec413744b9984212e44224b85970a285a60dca2709e6286a344c9bd09e626ea25cc4ef1842012c2618b4b0972153401684f919de289c4de89d30a720c7434444b99842100e383870309f228244de86651349099e6778b4b19de2f8462084c3184232bc1338cef16a2306c20184b898372ca460d91db1429306e1dc8c8e96534a2c51144b9857e12e470f89ba89730afc67582bf10ae387c25c440399de2d446578391100621f45da88091042201c4198b75163633bc5f087410e86495439b858d06e64b0c95a84b9151a20948628de90a32383418e84031d7d099e15f8cef1842130c38c8b4b16a221141338803113e2f8436f8bbf0e861d8c441849f09a60e7c820489fa1d6217225ccbf71371099e6108cef169621145a891f50e320afc65784c30e3a12e41d983cd002a1b945598fa5099e134c7a5904121d621741338857063a495467689bc84cf211415f889f06260c0c6d082bf21d621743ed82671a1112e66108b4b108a0e4438c84c30eca1d8c59484d9093e1bc436f819b0e8243ac1fb858d0f9a0c6c19b8849183612e46304caf99de308426189d701e627045068223063a33e452087191696211450d844d21f6120c42f86cd195d33e626189c1063a088c67c831107722d444f54cf989862f845188c21144e2834404882118cd0ed613d827f076933d64038aa70fbe200c43e8649136e088c61c81ff063a08e422c8b0499df27d426189fd184233bc2268649187226f44d981eb89f207aa677ccef19e313e44fc4cef911e20845fb4c2198420032670c6490efd2b5e5178a27141226f44d289e722a2285a545cced1516275456b8ce1139d33b64e189bf1372192c670c58f237d2a2e59381ff1516282a66cca27141226f44e989a5164e285a66bc087010a1bb266ac9c3222a26e2061c0c300fd323e4e589eb13d2279c4f185e103d52ca685581ed0ec92b5e75489d691071d8c0d387608c67005424f86e71581173e1e683f48b8f069c3b142ad855a288a1f3c3b923190e4656b87410e860e440338d790b9617042e784ad07ce2b8470243e78dee1b3442287191baa16342618e0516a20f9c1f587390b8e290430dca230c92345a2e3c5c713ae27044f5831d04460ee48c48dd28b8f3d9c32487d110ba2ca441088d50eae4a2c28d80c50a8203dc441855287232b5c38c87410e8605ec2618069074a0e84835827f115e3d9c38086f90d9a04842e385b70c66211439c861b0722235c3ab8be30c9221744448ab713e92f8e2f98a2687233d9c1c84ad78e821d0c0bd873115ae01a413f87010c66048256bc73300ce35e425683e71c09130e34b8ad709861c2c39987410e8605ec13f83e700d212b470244c38d2e130a56bc6970e022b5c34b87010e161cc43a086331af2048256bcbe315ad0c361868c8f0cf90e7638c839c999f18c41ea4cc5839219ea660c9c30d76270265accb50b9932fe366900a996b0e7c81041d98caa21740ec8690843f087c4d14ca79bda17a401489de993704041918c591932357264bc1a7093d323e150827d0575078616982d500fd002e59d87410e86002c0bd81e081c3038403f41ed8c0e07b2644c4d9093d321e2f987569903196c7164897895e225a0f6c6090029)))) (q (q (ReplayFast.packedGroup 6 0x2d2437c8d9d06e60aac1fa4d458e7602946a180d70eb2152c81484e90b1a379c15c8895002a173c1b9822d1691035e38e80d703da19be15b8dd881af07142ef80a51a86152c38e873b21ee08b467986cd01ae19147a5904e81af152c27584e90d32012c37c82b9056e01a400a81a50381029606b810f014a177c38e873b00520724302860121ee005415b871f0df2483445940d7838a043c38e873b0e3e22cc58980a5005243dc0e480d700ce0ae46ce86f924461b34533911a81af043c05280290e7643dc38f88b3176e2c4c45d8aa71712351432084eb00d219bc88b815309e20b641198aa4814b392c39d871f116a231c58d90eb171222ac120859909e606049218c9302c6029416f842901ae28ec4c287ad1051379e82787589bb31b9c6e0c6990df125ae4b58cc09aeb153c6ba4dbd9a3e07b43b046f3837a1bcc2758b0c9b53052c5344da39b4a35ac6d14da58d8a1b0451d4da390f208c2311c6231145367637c8d8b0dd9188e16e86190e76188c6ce88aa8c471cec1168e4b0c4633026d0c3371ab1367601480748c470b046ce892b0c461fd26cec4f91476319c453885694b7296c5e14d99897236ac8758c1b9982088c0808e4b0cca11343838f8892d736ac4b58f6b102e392a25cc71d0e76442c25c833713f915be2cc800689731cec885856f001a306c8758cc10446366487b90370a9e379c25c8e4a9b331cec885856f001a22ac8758d43220a2074725456f8ade35e44fe456f97321c6490b873b21ee228c61188d70eda43ac2b74b7380ea01ea2b8c2c90ae108c61188a3b0d8e29fa118c6c30d763b72116c22d198208c4192910a954b1aec36389891ae508ce2fe8fb6846308cc116918f1b320c6c0258e4b21d604a46a1800d1156166411884538a9e065a118c00d04620b1c03d8387154a2c6c33f4231908a46a43e88429104208c2119c22d19820c747b542319bce4afa116c9c7045a0c744ee422d938e3664192910b02522884509844d147e221c1198453045a08c45b98eb484672224447887d15f62c1411984629a9f02346a78a329b3336644e38323135d366666083231b55365e84083f307e2070c15c80689b2707b43b34d91858e0c948124d898e1a3ea22e7c1bd0b9d02c65cd86d90161361e21487031ffa07fc10081f91cb61e1c3c684a3093a148423380d300892d1e38f8b4718a9344619082bf0a5d2c1e36c8b06998715243984bd38cfa2e9c107820d17a53256309807e8aef153456d408d8a9e220203dc9e113c632544f2800d13ce13cc04682670d2e27c42cc807b037e3e14226854310ae216c58d8aa718c2106c8ba89ed0aee26d203dc08d192a27a403d8553011a27a403d86970e72212c1998d10992b32544e5808d0d2e26d411189e3025211344ce8f850646010c82889e10fb220b4579823908c61c2c6614c95811a1a5c4da89e1183232526bec65d00fd24d62c98c6c811b24d438c808d136a35f44f485491b0e27845bc8c951395361e046893518062782636c5e118da319a6bec93513d626d44f1802913ce13e42f08d7b844634d26bcc5491aeb012c0cb4c95933a205c4f1496d8e1a32d249ac93513d226d44f5808d0a9227cc32489e3089a30e44478821023e279c2818f351f5616cc94c493593c627cc2f489eb0c9223dc4b6844d192a47c44f9826713e227ac32489810db617a464a88f712da24d443a88d719fa38ec6b58eea811b00346ba808d13c935d64f5800d13ce279413389f10b32278c21484f30a321aec42489ed176e2efc2ef92b49a9f1784549408d93ce27ac4f989e30be62a4c2cc826713e101ee19b86190e3a099c34b89f11c52356439989e30a9a01ec6ea870b13ca023487d4d4d83f2353c7b743b580521b7c3a085cd0b960ed43a144e3962635aa217c42f1a9a138a237c5ad01a211ba599c5ab09422cca6b9c6c52225358e2f781870c41001e58d80070301356e16280cd05cd353e38187071cc13526827852c8f1f152c298815101bd0a9e153878f045534e607287169a6b192425c409d813a146a3a3c5e90e8d044e19181129a571c146ec43ed80460fb2690c5e91be12f4e0728bd28c3b051c30e4c47810246aa283cc4705ad05462828eba81cb14140a8407f81ca01fa0a0c14100fd051e0a3807e81bf037c03f40dd81ba01fa0a6c14d00fd02de05b807e82a3141c03f40b5816a01fa04fc09f00fd006600c8150802f005c0a8410d802e0432575c9c715d6284a68ec9bd0b3226ea68bc83f13f1344e51685e1146d343616b8bac98bb27e427989f682131c6462e87610eca1ba41e6803a817b02f40844d0b8a822fdc9604bd38b922f4a684c99f064626da375c7191bca1d8c37581ec98b7267c4db8c5b13e9254e4a98d9f00fd340652689f1138e326c4d74cf9a3fe427a628cd4518a1050e0a1807e99df16c407082f885b313c45af42d785ae0b62088c8b302222c4c43c4a4f864a22ec45981df154e29c45db90511872041438187051bb23a5c6b6879c913b057c0b386208e7b0dfc6b9467f8e0a11342798857111222720c4c04b0311160622684f91029065e19b819685ab113427c81e58ca216020cbc1c520be293c39e412981d60cd42a6804b025a32e409481970cfe043401682d5086e3e2c0f282fa8cff04a419a854d1972065c33f810c99b3478482b4cb5857e192418e8e50995f) (q (ReplayFast.packedGroup 6 0x12c59f8b548c372f945118267149a00345178599181a277c30d8a410d2e45e2606ca2304ce29340068a2f0b320ab450a89c9167e11344d88e9f0d2e03046068cbc97cb28544e4854f167e26c25c4c0df0a612d564d88a050a92065a59fc5110e062c7e38386648a2304042268223183a3e2442f87050a212c3e626888895d306f45864aa5833e005a550c2d11b72254a52ac337038a0fdc1f990c104fe01a40bb818894a71acc35b84d50915253e4a78ee6930f28944ea8987134d28ee1998d58931721245db8918930f13e418f82bf1fcd26062a48b78825b0cd42a6812d167d25b61bc8c7a81c30384061496b92d639fc2c2858909a600524b5c14b154122a61bf82731ee9212e17d820f16aa14cc17c843503c10bee42582fa914717842f488a8913f13e4921400581b200145f242158a0643e410a84810b76162401f814c8daf197452a43a38ba20e8c36b489d8cbe35f236bc5d1041e1b5c17e884b8e2629540f046d78ba2083c29586811f7a35f2077c59301dd138e0338a8689bf07b48308014898705dc1b641b78e32137c70a81b687c7167c3c8421980d2413c31d84ab0a5906de10c84df10960f8c6f282ab0dca1bbc0db801487c7086437381ec8433130c38c84df04322de46de83e300f60b1c67044c38e32137c39a831b09c636f403d83e30052192436b8fdb04ce1e2c324840309861f2c3e68821154e1fd440a89b91256284a40ac44d183a3b8a3c5c9cf133619944d946d7939a0f8c38c84df0e6a0c6c2718dbd0dae1bae0148cf08daf19241338a0300f61f343fa892b136d138e38c8dbd1ecd0f8e1f1879b0d9a0f8c37589fd09c6137c38c87351fb60c6c4d480f3138243ac0808223181e2c621f1c9fd07960f3400a81ed09be13a41f1903689c7137c38c8b7913f9137e27184df076615242a7878b0dae200c42b874d04b6227403d82c70e322a5c6848c8b0f6d1b5e271807b09be0ecc3a6854904b6153c40a82c710ba194436b89ab10be040440583130646270a431cc1d133d205626f85490e9a096c2a788630766316a3c5c4e300f61d342a4825b0a9e1e2c50689a9089a0b1c60e8857113e218c4fe478b8c3215242a784df0766138c03d878b0c921d3412d82c7114625ac44f478b8e9a096c401882f10ae222468585df177e1b5c3c589a1058e2a6c19189b88f173c746858649089a150c11692c315ee06443ce84650f1611341638815183a01124b5cbbf0bbe342a451c85709c601ec3a6854904b63882271c4df07a20f3c00a871903da2aca26fc4df09c51ede18e832313351b5e5078cdb1355188e2cc87b689c701ec375854f0a921c64014826709c629145148a1d1356029434b87330636262c4ec8c8b13fd138e2a4854f0ca21d3412d84e30dae188a44ec99919b626e236bc2c700f5188e3e888211a16177c3b386cd201a26e2271c65100f61d3412d8223058e1f443e58821154e342c2ef87670d9a44b226fc98703da379225cc8cb11ae35ac36b42978a921ce2124c6cf130103fe27c85f501fe1502116c691052e1a320c1c06509d612bc7b940a584ca392c39d80a5221608b4124854d1b56060c7b588171981092639d80a5221608b46608e4b03063dac875844d102e30e46d588891c0225b425c41839c96060c42d8aa7089a43ac34882231981060e39d80a5221608b40c18bf7049213e46d588ab1832153401e8a52849311340c18dc8845b1cec052910b1a8600344558599030636645498e4a83071cec052910b030643dc116800d0be622aa116c73b014a442c875822d114635e460d8daa84630afc0ff8caf10ba13bc65a422d8e76060c2f490f68307177c39d80a5221600a438c88ab1f5e01ec0558183045a1784451422d8e7602944b5910a83071cec052910b0bbe1c647d78029115643ac6a1859909e6366435d8e4b0852146442688cb04820dcc8e5833306a502ae39d8029115602948858719180612e46a18e4b0d7616646a78d750c463daa052d0eb1712369439d80a511461c7c05581830492131c1168dab0e7602944518e4b0e3e22cc58988bb154e22d44638b1b1b4a43dc90b88c30bde08c42d48d711e1a1cfc7b5911b02c63c245748d42849343ac5878e4a8307092439d8e4b0e3e22ec55390eb21ee2c1c39d80a51146392c38f8b6b19fa43dc0c190eb11762a9c84488b316262e2455280a511461c7c27188b2845b1cec05288a31c961c7c45d8aa7117a21dc4598b1316d6227435d84df049243dc1168cfd1b4508b639d80a51146392c38f88bb154e22cc589889d049243dc45e88770d76137c875908916da22d44638b890bde2a942d481af0e7e058c660822d17a909266d28b8921d60294451873b049125ce34c86f689bf228c875873b160e112c26f90f70d1a00a42638daf0c3d227639d80a51146392c0c190f71b4a2e2487582498e3e02ae01480ab1155060e51d86c3130a1c7c4598b1311762a9c45a8893118e43ac5c48da5160e44141178977193a252c58f8295088e3db44b98f0d049102ae2f08593116a22cc45e88c7176e21dc39f8275108213e42a0889d0c4247dc42e8567030602ac3c6834521590296725873b045a1c8445d87df198202946d5871d00861a6462782af21c1313e39088bb154e43ac62786f881af167c6b740a5838a02946a180d71bce1d6415c858d1a8a1c7439d822d0d32) (ReplayFast.packedGroup 6 0x1a04147c70b0ec9011e135874d16ea0de4160860703da1b9c1ea82b70c5218b431883f706360b9406280470d0214dc323828e808f09ac01481b3101e0de4160841b1c3a1fac5218a29141e13e402387248faf196c36f8ab0853b13e4453429389a63874340426b805206cc0488b75118e0de439d82c10e7e16343068dcf0526241c5128d7104d620a43d6832105ca229c062850f09de029c29880d9021e1562135c8c700520a4c5128d7103660de439f8dcf04d6348c39d860d14521f5c190865b120e231c1bc873f094602444078b7505822b7c172881104e6029c21b84350f1a294c3de829c8faf09ac01488c706f21cfc1498a251ae2241c0d98dcf094602445ba82c110ba0c844548f5c852700a40d988c706f21cfc6e7826b1a461cec306832106f2231c584890b12921cfc2cf850f094602444078b7505822b7c17282730f2a1e443f687ad08122174323856103aa204420d8a0b0e4222ec419855d000a092c02182931bfd15764078e490d461f5a204c55f1caa074481142938812118a135c0290cce231c0d982931456289405286df06f21cfc2ae858d101e0b043f588690766435411f86b30e1609aa496cfcb216d21a601487630ece1c342698e1d064242da3f5c6b50d6208fc3858cad06951f5e6ff8350852700a40d98091118e0de4160873f0d8e2c242518dcf0b3e242c3c8890b12922dd41908e8b1eb62b520d9c1b303e2029440782928ac309cc84b87ea84d709ac3b042938e3206dc5df86df0ec60ecc0d390d5047e1ad4269863284d71d8c1d981a721aa127c11f84d30d6906ce0d9850c83e306cc6a288c70f720a4c1bc81b303e209ac0db873b0c1a153421eca09054f269440b89bc85270de40d981f104d606dc39d88690c1a164c2a689a71416205c4df428f84b62172135c8c716361cec517893f0a92153c51185990879003e54b8223001d07c65ba8379058206cc135850d206e0c6c17280c515be07cc57e9179036e00a4048880f118e1cec39f82730b1a128c3068c110f2a1ddc29b85310fae1f0c33984ef0e2a039442e82a70fd607c411f834b06a2062c051813b16122524936426b83661c6428641b38366264c2a48b7504d60a3c4fe86970e720c6c56f81f305250a3e1358b751afa26da135c99303661524048880f16ea0de41608d7912fa2b7c17281f3018a3cd4135892b0526289c5e5894d07ae0ee414790d48527152434b8b171c290a3e5ba8d7912fa0b94051815703ea03140f98afd00be1dcc3f486c11e920a3c1498311100a235c3ab856110ba191c71685491e6a2f8a135cb7506f20b044be82e515be2bf4048880f133224b44de83d70772031c5e590d504d607446ff8a7b0fa61b14102497d85ba1edc76c497983fe26fa4b6c3b91d252586039813a836700340d94689863e03622eec337159906ce5ba88c70366177450b8a2713f21a244b0896d1349258634b81be8d131cec30687b88bbb06cc5ba82c10bba27dc50d869708be28640df89a3108a0c7c4538adf143a07cc64045dd918e0de412041b386f20b04324885d18ba06cc50b868916ea21f40ff8e5f05d106ce46387b909e6203c5ba83790e760b0416e83410c1a157c1a683b3243a347452a8c330652268a048c971036625e44be898d011e02445ba82c11b322b7c4b281ff130a1a5c60c89610bba040461892768bbb07cc037806d00d60144026804f0bba25d44b281ff130a32042c08a7e9b33368c4ca89931af236626d1cc031b332584194896492fb2dd41bc82c112fa0314808497d864236644be8b7500a20134036806f009e01ac6d18edd05822b7c3358ae29b3306cc4bc88c706f21cfc2c68d990889368e38e81b312f22dd4463837905820d046d1897d0a061cfc2c681c91b4a14d46ccc41b064236626d2c0c505d207cc3da86830cb6412a5d2c44d0d9e2e926d1c4f90582217432383211022106c6ccc721117620cc76141b3918e1ee4287859912fa06cc006898c9afb0c7449541b396ea0de416081b30a2640420d9c1b305820de42cc871d12fa2dd458d885d1afa033417481f30cd626140e48e670d0535f6160885d00da01ac026880f1afa1f043f4813b03ba408a6bec2c110ba013c5ba83790faa1fac1908c328fd719ac7a341b38b321774036806b009a203c5ba837905820cac1dc82e521aa44bc0668513027621743e187eb03b901c619483791ec22b9416e8e331d7e1f1c6be8c7900e200d419488bd16da06cc08d4d7d8c3201d45848029128910062008ea09adf010c73b849d10a135662cf8b488bb7019c03185da9a9f05341b74d45805214326a1c2d706dd33fe287800c99e314344e4832b149533862868a4a99b70c944e44c478102311c736858885bf0b7c67f4cc1918e3152627ceab093e160a166c64f059a1f321a3c7770f221f0c3b983ff068d24fe49f873f14992c46040817b02ee2c4424480c2989b16cc0a5860517d5306e06f8532981f006c3318a52981b0a040bb806892d702040a68589207a25aa5f2cf3722c92cfe79b87508ee32f8c63b89a88d43038c298461b85ae1c5a286c9c90a1a26c459f8a1485130a2436286c70ee114364e4861b0252277c18e8a050a9a0cdc28686a096ab10d4686461b821e285430d8a3904ce29345118995123e25740068a2f18ce15bc42b484b81d6212a58ecb1d1ced186e50a89c90c36))) (q (q (ReplayFast.packedGroup 6 0x31405380af15ca3a040ab80cb1362288c1a69023038a152c1488f35142a012c517812701ee2f2c33a8223076e1dcc40386110fd22a9c0ee8690815f029c5ba83790582011c00181b314962724962800503ea398c16e807512ba00940488b1b015e031c3c88e5510ba15747ae40c78ab633c417280c50942167424e80c714460ab428c40c799e2272450a804b160626c40e2854b024e03dc59b8674815f2dd402380030366292c4e492c5148200140f98a2f015e1b042cf8a46815f011c0018b750366292c4e492c5148228bc0e482c1000a07d4731895d004a07cc048878d0cfa191c34f40a7808e000c50240718c222e2a001c003036601c450040738a964802038c1b3000625540388005004a024440788c706f21cfc13984a3014e0ee486a81d100e607fc7ae86a3000a009446383790e7e128c13980910f1a011c16082dd047e217403a8e5b0fd501ce46383790e7e128c0028273004a02443c881b312aa0b042b0840900e62172053c1b3101e2dd41bc873b05820b741a081530b52056c6088a35069a0c6c0e283b3075d000e5ba88c706f21cfc00183211821000e001899280e70014463827306f21cfc2518091004a1e543f687910faa1ddc3e1880f0582081435d824b015e04ec039818b0dd5000e16e8619014e375c001407180e2011c9414071800a06cc04883790582031c03883e3135a07cc0ff8a3d16ea0ca47b08d67050d101e3288ba4850f101c3608286880f07fc0fd8955004a017c5418f5c87c701c40d989c4850f2eac52140718c322dd446383790e7e029c1908c1100070b040488005004a231c1bc873f0946158442e84ef04e61e543f68619101e2dd417285130b5e0f8c2af8003128201c412540a7800a231c13983790e7e128c0128091101e2dd416092c507720cac89782e518223d744088513014d031e30c8005004a02445ba88c706f20b04143873f094609cc06392c507720cac60887211eba2dac76040c78366031c49483e3039226921f1c005118e09cc1bc873f09460094048840907c5031e1bc82c1155e031a143c1b3135a27140d98005039228ac0488b7506f20b041948d671ec2101c50884a10086127424b8287089617dc36c84c9105a1182143c1b3000a07245ba82c106f228ac04883291ace3d8420386c103f600944aa81f517961dcc3f4880f049604d453d88430ede284402184a10c3239144c7882721aa0a1c11d87e115f635ba203c955004a2f2c02f40c7800a231c13983790e7e128c012809116ea0b041968d670e4216bc1dc8406814f157c2d7400596ea0b041bc82e9004630cc048880f118e1cfc2518165000a199c05380c70eee3d743e187af0d120cb442e86a306960d440c580a30afe04ea344c091118e0de439f84a316ea0b041748023000a199c0b280c71eba029c02381b3101e1a245254811901e0b04344c85d07721a8c86a40c796ea0de4619832103660b044078e93008e0ee452540a796ea0b041bc82e9118e1cfc0b28c330122203c28980a7018e09b474983510316157c09d87c10f5a1a22063c0a70a26059425180230eee1ebc344400596ea0b041bc82e9118e1cfc0b280231866001428980a7018e1a223d4cc570d65031e46383790e7e128c0238091101e0b043d487af0f7a1ddc363826d1d2629041a883bd0abe04ea002cb7505820de417488c70e7e05942518023186606cc048885d000a0cb40638955187628f2002c2c1014a1a6c5ba837905d230cc0d982dd000a47a451e457f84820362002c8c706f21cfc0b284a30046024440782c10d8e3dbc3bb87950f861ebc3f68005049616642bf47eb8c3216ba2cfc65b0f6915fe4638c5506f21cfc40782c10a26033442e813b03164354897896103b9102646383790e7e167c2518091101e0b04204857e8dd73d2486a457f8ac2217211fc091118e0de439f859f0fd620a2023c02901222dd4463837905821cfc251823f008e1b0c375886915fa2b7c1728c111052015444c88110afe24b44a28241128124b616087eb142e144c0668efb10b915fe36184a3000615fc3f58513142d2046135823f008e1bac434881100e121a616e8dd680e3231c28786c306f21aec39f858d094618640488b7505822bf456f82e5182216bc06288291c9214c43ea854b0fd6000c019892900e208123f5c4a30122203c1bc82c10aba102442e46eb847e011c01481b3058221a211fc6eb118e0de439f84a30052024440782c111f624e44fc885d0c8e24fc2ae89ff0d6608fc3f592c906951fae1608379101e09ac46386eb0366280449f80910e7e128c47d8939005227e442e855d13fe1fac39d8d170b1a181c30492211c3a0394496455d8cb21b0c2ae493f8dbe229c4ff4811a0e20392147c6e703da0a3c37280150cfa20443404869853a28aa413c955122e29823ebc1b316ea28ac4de92c5144d19be3b3801116b213a415c83e5209e1902207c7630ec20f2c0f64047808e029413581b3101e1b7c207866f1b25103e1d983cb21aa07b411f8fb30ec1011e0d98b7506f20b7402381f318661f5c20746298cb62a02207c3211485011e1358047079a0f2c00a81ed16b213a437282b907ca1904321904f081e4794340440fa3d646bc20784da808f09ac39d8047112a49943b386e5104e18a4408828f0cf920460de8a6d00521bc437785cf0c82190c2928a6e8c53) (ReplayFast.packedGroup 6 0x1344c74209809a2ab20e8c04d14c500b6006802d1f561a8c0e890bb0a92259c79087190e1a4abc1048f050b06177c2b0420982d61c340a88baf122a02d20e8c02d001a15247d586a30e1608249578151086e32045e988d303a108260068fab0d461c2c7828f9f0287315c358413f914627ea016c02d0e1639a409f802d0e161ed413e8067007a048209fc143005a003438c870d0e16415c104803d217610dc03485d7028a04fc298872d05420c341ed8d7e84131c3438588d10cf5050e016800d0e1e1c34385859f0412415c01f88f5189e1204034820b01da08341f1814309762b0a105c00d005a1c34385820920ae23d462784810b3e01a438c821116e641fc0a28c9711d10826016859f0e321c3c107827904160a0453c8d4f16e500b600687190e1e1c34385830f06ba1b8422a82590412313c8f086b7216201ec707827b009601d401682fd1f26237c03f4209861e0d7462b86cd04ce1c64286870f0e1a1ab4104814b06e20dbc1d981a706e616142c6900b21e228fc50987510ef62ada104c30f06ba1ab478284890dc2096403384ed0dc6003438c870d00f60a442998075001a1c3c385807f041243a2148c7190e1e1ca4396870104fa09fc17b807484b30c3c1ae8c570d9a099c00687190a1a1c3c82b8f9f09023c14356844500d2096459c80e91992177c03d82911b4e273c34488d686bb0c3c38586b10e160c3c1ae90c9001a1c3480e8f0512ae1ca437b435d8e161ac4359901d22410c3e13383ab04ce1c6428685e9014a284c8bd8a451ff60d7483a830f1b291a263b68b9d08ea2adc4d444459e0a111206dc70b0cf610dc21a81d10cfa152438c870f0e1a335c31b904f175e14c4664817101b518de38c870f050209f44738369078a36720e8c70d0e16294c35986a318ae074448a8c50832f065c62b45f78e1642cc816904f1b11176e34b8ba68aff11345dc41bb8a1a3d9c45789b7044622da06dc4210c2e18fa007c697001e1c2c31b817500fa3d4c034400f8d2e44dc0cb873904ce1c2c2108015054a19ec33e800f0bb6036c5ed400f83e606dc2c6831b0d9a1c3c827828111ce22c47b3807b0376271c7fd800e83770c6c52e89cc832f153c025819704ce06dc366870b010e335c0dd85f70afe1cac344863f0d461a7c640867b11a6387435b46a38b66003234fc1b70a1a27f44fa86cd156e2a9c46c8b3e8d131c6c2a7804b032e06ec286870f0bbe18140d381a50342049c3af88af0eae235c3b689f518e62b222bfc1bb0a9e04ac2bf87388bef06ec2a783351d3e04ac2bfc6ef034a190a284c3870a1115860528f288abb25bc2548c0e85771bf468782ba8a8b3ec431d4183830614b221dc04d006611345288a4f0e49060e0c1843a8a27068464444df858e27ba26eca4b13de28f43248bc0899301945294461870e34f2225c1e701ba1974109440980520cc41c382d116820f242048d7f0372006400b80dd05f110261c38bee842b00cc43c8cfd153d06fe00d904880730784677403797922cf201ac65b22ea1bdc2748e1d0d6100ce0df894509f2102401b8033006a00e410a89550896151c42d8833154e2e2c3488693129a191c366867b08361bdc26e84611279128e02685930e7e15942b38275092e05647ae444b8be6178428681b7129106fe0df8955042b24f401b803500721c7c45d88b3154e2edc348870319b906fe2048215089606fc49c444b801a0a5c18d8967018a00dc0198035007224a447681190e0e34143d94215801a00a44ae8409006e00e44a485e90896216c42f8b9d154e202c46b869512a2128c4948b87076600a44ae8037006a00e46ab901b1262085403d44a38a9a38a449c444b805225744a485e9006a00e42a24409806e00d401c840912aa112c4a68b8b111e2084412894109462514014803d12ba3eac4a485e90a89128e2048955127a00e401b844b129a2e2c4478821006a13e46338547129217cc0db850c8897102434b895488131c740e4894509f2215478e44078e22197c32e8c1a869f0b241a743438ace0d0c3aa430b809a2edc744810316260b643aa887906163cca1f1c0810286030a1d7cca713a904f612f8257028e04f423f8068869b0d345708267147a0e363a08743074212a444b434d84ce28443a182671696287c214864915c2276c1c689ef17b20b0415684f30f9a271443d8ca086572a34081898a855b099c515429180f6299c46b88d5100a06cc67c4287801a2cfa11fc60d1a262884443894e846f16ac6dd420582020c5418b87070326316204ac3a11751024e2e28f50811f36f468f86e509bd01be0018b3080db0504034406b8b323182028c70d0a9642440748bae809b01344b2404f8b1a314c805404d809a263438f804d131a0c9445d87df04090136961804d12d220dc3c18093011e0c74870404d92e225d4111804d0126023c04a8c8b0e32265441c8407106e26243c18c8103e608da026c06b00da013c037804d00a23b74324822312ea20e42268b2b10590816049808f21c107d613d85cc83bb11ec35a41d1a46618142c2415380060cac598413b90621882065c1bd0c6e315c37e40c7866246c2057c25706dd029e55a88b2812314cc60f897a800b1134080831f14e22edc04c8c1d1ec611d443392ca80070de416082dd16ea203c0488047000a0094001895d139233c403a81f505ca)) (q (ReplayFast.packedGroup 6 0x1c64016800f1baa14342308a0b09c21d4446b8b9d0905138638c802d001e3754286870f0e161b3428584e1173a235c89d8755070e40b46ee83b323b22d942eb80b50b3f11fc35844e19416120e23a87370252269a230c4f90e3200b4133800f1baa1434230875111ae23545ce8bf717ea284c47f89a1025215bc5034461866613e438c802d04ce003c6ea850d0d9a118450992350b26120c43988d517862e1c03d83b3070e2e5a241c5930e3200b40078dd50e162af2230c33309f21c64016800f1baa1434387870b17ee2ef442b83b30772210403d8a6908c21e8c1c3812f06d215b40f1827919be098a229c4f90e3200b4133800f1baa143438589dd13aa164c4e78bf710ae2e7442088d70aca1fdc611846919d227621d6cbf714110dd65ce88050caa194c2498103052f0dd42a3426f8b3e1f0a028c4f913a5003e028800f04de39d42e6426f8e82003a10cc9cf0a22266a007c719001e012c14b8219005a21141378d0b10b62a9c42b8b1b0a1a0eb44dc89c71a3a3354549851908a627021d6c719001e012c14b8219005a21141378d0b10ae2c6c5ad885f1016216c553850d19f60eb44d289a1135e26ac2cc85f70a32114e20d9174875b088c080832306160c541e083bf0e0a0b24165889884df1c64007804b052e00b4422850d0be609bc5048511134902760af80d101390a5e229805084fb219446588d70ace15946d386848433003c028802d108a012c22981ba83cb124c1484051936e27d4007802d108a01440f241f18d8a0a420f2c511133d06ee4dd89a30a22281a028c54f001e014419a87390d2e099c01687190a1a3cdc4fa89f71a2e2a4c4fe419787b60a4206dc223089a120a028c02d001e211402889cd13fa26dc4fa82bf1161014638586970cfa1a5c007870b0cf6014413e8e05042213ac00d843880a31a5c59788d30a9e1ce418d800f0e321c2c33d86f908721b340cb801b042218dc0dd400f805a1c34385854903ca1a5c10c80db03e2014433d867d122a10d413e80df0df2003c29841f181b608640f286970a9244da06dc219005a1c646bc84e10cea088c06d899b139e100c22683ac81b71c6401681e5043235e4133861709c219d434b82970636143415f8a97100620140f888d700f6036c1a78a09246a321a33ac26f136626644dc805b193211d230bc6fb138d138638c850d005a08646bc83b900f6036c30b84e110be19d41a78a0f08061944384467593a6047c4e746178e0a1c1c15f89d3139e494c2f98cd089c31c6428683b900f6036c6bc821909c22764328878a89c3202c6bc81e50d2e0a5c18d84e1134226e4080867489c31c6428683b900f6036c6bc802d069f100c226834f102e452c32889aa869f11344cc89c30202194423840db8432079434b802d006a320446980da843307942a4870d0e162e442ed41e5869e1384016870f10c60ccc0f282230432476417b81f31fbe185c50689a10806192419188b9046a0abc1f883f90766066461f8f5506de01ea45cc70f0fb61f647108a7100f62fe41854617869e079427085f6843315243868b91005a1c648408399012608640de83eb1f62185a2fbc2230e3200b428684030a2226944d485f31a6907961a784e10e3200b428689bd04de27044dc84030c921134668925703ca1b3403d85f71385218e4db89fd069e138401689f50c92100c2268c39111e2084431434f8a920d3c6bc89fd13ea273422689b7114719243868cb524290d3e38c850d069e17cc27c88a3139e3e044cd8b531365228e15f897d114626844d4899911631134324914a91470afc08088a30c921c2442e880b10ae0c5423a82231371228e4e08817141922663b78f88869f1524016870d144e27e44e98d7912fa257c4de8223069d225e6a88c128df7284c4d7881713b90d3e65a86fa861704041918316806700cc1a7404d80660c2a002c04d000901c6019804d00e1209e0268826907301347ae4837809a38221a3c033009a0d1a418c033009a361a2b7c033009a15ba144c04d051108c60198230897300cc02684b8905b00cc6574829809a00cc6b9482580662a3a408c033009a293a003c033009a001a403c04d11711fbe0198aa880bf0134019805e8c2300cc02686108c4700cc026862283bf00cc02681de87db00cc02683ec8fd700cc0268f9c8d0b0134342419d809a067200ec033009a0072101c04d040515ce019804d0ae517fe019804d0bfd02b602680ac8fd301346f745fb806617ea004c03300111b2e02686ca803f00cc00f47d5806642ba3e4c04d1fa91ece01987ee88cb013401984648f5f01340198c368f3b01348474799809a00cc7644795806601346ff42b1806601341584793809a340a3c8c04d20b513d602684f48f1b00cc02690388ef700cc0268de08ef300cc72a477780663dfa3bac04d0066354a3b9c0331a551dbe0268b5c8eaf00cc5eb472d8066396a395c04d1cc91ca6026803318e91c06019804d132d16be02685ae8dd700cc0268eca8d4700cc4c1469f806601343e44689806630122cfc0330ee91586019876e897b00cc02684bc89db00cc3b94493806629ea222c033009a297a1f1c033009a1e721edc04d00661e621d5c033009a1de21aec033009a1e4a03bc033009a01da187c04d0f2901560268054861b01343c842a1809a29f2148c04d0f19096601984928417) (ReplayFast.packedGroup 6 0xb428184890cc23364755403d807a463c016801b007a31340a58029078e36a40b9819b17d62b0c2c685bd0b760e243158277039206e40a483f103560c6c0f7872f024107be0528a4921e22e0c51b41c9878e052c0cd8beb0b7618ac0e48ac2833705cc1e38da9005a006c0a58503033607bc7558c4708fa14d429683b120de18ac031827715b6048c1f741ef83360f1c0a590570b7618ac0e4c277161905ce1e3802d0296140c2448eab1fba415c12b862a805b00b40a581731586095c5f5802905ae3de41e38c4103921c2c35986cd0b7a0dcc1d9858d0052280c8058a048393052c0b982d715863de41e38029039200b412b8c4104fe140c2c587170d5210fa0e4c14b02e62fac2de8ac300520b5c7bc83c7005a095c6208373189a0ecc2c6850d14061cfc4628b13027e1d520b9c02d05ae140c0d381a50e4e150c755402d85ae052c043850302e6069c1b8861d03de072401687168393140c16b808702e6069c0a583710c3a07bc38b80290e3500f60a58503039200f428582d709c23de41b8870b20ae2b0c75581a50a8618740f187b48a87052c1b58f79090223a458880688a1710d432e81c919890ec600d80850a06415c1318eab0a6a3ed423e906b02ee41bc1d841c982960214281802d00b2072482b8ac31d56069c230853509c211f4244806904c605dc7da44e180b2343430e44618a0610d468690ba839300b40a58503039210d416b8d0d1de63de20e4c503005a01640a581c91ef21c4c1688abe8393140c0d3869708c100f60d3850309c207240a581a71586068c281803d086a0b5c48a80c289c3052c0d38beb0a0614ac0e4c1c908c3021c33d8cf70cba05ca1e9c081029a162212cc2590ea90e1636186c105210dd651a89470bc200a4515432b8ada15a43bc859506190a9e6eb915d138908fe1068f6881b30afc16389dd168227c2048c705116629c419281df0ee635b41f1402191662edc45d8aa7001f4af42a1400784ce001c5018007001e27ec010810f001e1c641338007005a375428688fb13f2249c27c809113ee0cac13e8b9d18ce27d2048c02d000e27e447d8021021e003c38c8dd50a1a143c04889cd01b227d2048c0210a9a099c007802d0e1e1c340484021801e1c640038267140600b46ea850d0e3a0a9c4fc823f13f6164c01089cc854f001c4cf423f85ba003c38c8007005a143408089f913f623f45ce88d70e8d02467c680eb0122456210ac70f0e161acc12b862706d60fcc6bf81b90d622e34034402f863e0afc46b88d511b6201446388770ed603bc39f8777077e35b411388b6800f1c640168267001e37541e982dd057e001c01786170a9a18345108ffb129e3c9411f841b0ca245d4522402f801e099c00382a707a61c640168a1309f20b746ea844d0a4628fc4c88616800f0a9c1e98719005a003c6ea850d000e085401782978a1e15344d089a711d60362017c719005a0a9c27c850d17760f4c15f800f1baa0bc4705871d09c200bc181810502060a5c43c83e309da1954648846115210a5e46b88d50f9e231c4208bcb0caa1cfc2b284ed07020dfc24b830c805f0f4c38c802d001e375415f850d054e13e470584e106ea0c744df84f9057e1c64286870f08be01ec14b885d0fa21f3c46a8823119600ba14bc4f90e3200b40078dd50a1a0a5c42b88d518fa151a14bc4f90e3200b40078dd50a1a1c3c46388410e7e159c1b9812f070a0dac46b83b3100a2e7414b437587a61c64016800f1baa0afc28682a709f2382c27082dd0e1e142c22f807b0bae231c5ba884110ba35c439f80ef24c6159c2b2849706e60a44097838506d6235c1d983748baf200c42b88d5062a151c3458c228a170f4c38c802d001e375415f850d054e13e470584e10a16192442e880322520c52285c00f12161c640168dd5057e143427c8e0b141611342a38857118e2dd4420885d0e7e22a42b28497070220e2270c215000e0f4c15384f9057e00b4007870d0e1616346d785930a6214b44d380e9083613845188151086e294c06f825500d1138632487cd12f221ec582421587a60a9c15f8719005a003c6ea850d02020c7c27c8541081a215c42f885d10161a1c18a4021857e13e4705831f021e2fd4230802110ae19244638841094503662c980d910ae2e74463887511ae1cfc07787ee81b30afc2c9846109f23be402e88fd096e036446a88db118e21dc6b880ef1c7a3a4206cc103057e2e1c43c802b060a0f8c3fc87ad09da07547ba82e707020362003c3d3054e1c640168267001e1834003402b90ea0852003cdd50a1a00ac27c8bbb000e286492a8a07173a24d45de88d719fa061c1df86a2800f0cac4858737000e215a195c32b09f22eec15f82f108c220945a786550c9209642768d2f10f20f8a015c4f90a1a043c01581ba88c313e4551885d0f9e0f0442b887311aa2fd410a42a787a60afc38c802d04ce003c6ea850d144a28b415388450c1a285c7058c6b14522094630841b14122a4c8ba8a26854f00b41e98a0908c2289c34b8c19054d11860168a09089a003c38c83d31baa148c20189bd0a9a228a229c6c704610f4e38c802d001e3754387870b08a6274c23083d30bb6289c241c649141204a422689a51b92216c5538c3913791186133802d08a628b40078a250e3237542868845142e0eb442b8b9d1636231c3c6445388a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c0ac82750c16346447f830f0c9220643e78bc1057e0e0a00fc1f70a1a179427985a30eaa1d446d383b30d9a01ec00f8849109a207c46585650ace189c052401f8a1a07dc2f28da700f61d443668755076613cc2d18617003e219446585650ace189e39f8469025e0dcc3c2401f83ee168c28685e50ea2185c34d8d6b10f213cc00f8a0d1886223428c8445083a20ec43084730aca208c36488cd04ea1cfa00fcd6b0bca21e42798d1911fe1924446801e8c2f48d468c91048c17243c41c401f803e0f8a1aac64906fe26dc15f831d03fe217441641f783ee28c41aa8a0a83ef27ec35481f68a27001c74743558a1e0034712851283ef27ec1aa89d50a1e269c505890b000e322c518860b001a26fc0238e250c92010c27988f9164a212442781f303ee1b144198bdd10a2241403d87d510850d561aa850f001a011a1aac9a701a613cc0c086171092214c34b87ff057e2f3c1aa87cc8c2f269c3c08a0a8a27041c549443d82e207321c8c39113710d4e13380ce85a7051c1b540cf887a003428980cf0a9e0b4c878843d06a628fc5098a210c1a2a4a067c353147e284c4e382d3149a10f451089af164e277406791bb0c2e2b1468081c71405185e21e800c819f10f40068353147e284c21e8a21138e26bc59389dd110e0b4c52680cf140618341998d19109e2a7475a8f9b03e61e8c4f84513938e10f451082d3001a033c2798353147e19242898a4d110e088c30b89dd12b20c743bf4617800e2202289c9af1406284c21e8a2106a628fc0038b79138e2c9c4ee443d94260d4c51f8649087a26bc4e38b1f0a21120e52d8d5c88e3413c29b443d800e380450143539406001c34b8af306a5036606c885c85a70b4c5018a3b000e0d4e39983370c2d0b4e0db8a130052011c27c8d130d2e271c6bd8a3e83670b4c804410783660d4c3a6810686a704fc0d98109087a001c2ef850d04b600a42418e2500f619441a98c8b075e3d9c6554353821202920d9c109027e001c0d98329991602920d9c3af027e001c2ef83291baa3ebc03d81b31112200c1608c03021210f41a9897d0ca2088c54b83b30ece1b343474329805214342ef8109087a140c1a9807500f61b3c11186bb21ba0ebc15f831d116e0ecc0038059065234e416b84351cd10ca63898470821304fc2ef810906521432083c1071ba90ca6194807b0e9a375409f80070bbe3b34579807486531d346ea80070bbe0ca40064507819a03540f24483800e33b2238c65d029a45da1a9c353137d10f651983538bd217842868029008d0ca6016850320fe36c462b8257199a141c35a8d4f203a433a183c765124a1d82177c47111120c1c5c542e997d21dba156c1df0e490a264528a0a847b1c4429841898c4e364a055c1b7000e2d047d785130739011e4fc80ab13a6099c51680cf000e06244d2823d14521efc36f807b0ec6011c1d982ee847b10f451382670511062621e8a271412033c6018a17085206dc133860d137a02ac4e981ff0c92479a055c267145a033c0db843d144e27e45048189134a300c2048a170c1a01ec54980ab0bbe04220c4ca09137a043c2018510819f27e40c4843d144e033c50b823d13a60ccc4228a090c920d4a11ec23d00f61c741568a2d06f21daa067c71d055a28b411e807b019e289428689bd087a289c003898113a60de41714189887a033c51289f9000e06244c0808d047a2b5a0c4c483145a27e411e807b137a10f451389d303fe1f5c160880303121fec54e82e9134a0ca411e807b0a1a38ac4de42e9887a289c0038e01142e3a9c5044189890628b411e807b058226f421e8a2703fe27e41b980cf144a2b7c174831b065203140c489a4890727e40678be1144908f624183730e6e274c11e8a2d0ed714344de843d144e0b8e0ff82bf063a0b8c5ba86c71059120e39b89f9090610f439c876b0ee60f1487e476b93f2033c512848318ae0f1c0de876b07e91dce21e84830e6e27e439c80cf144a1d1c3b5c2af0e6e274c4de831d057e033c512843d144e07fc3248223046a1f6c43e8e6110ba2c1450b84ef083615246a447478dfa13a42758ae900291ce603382b904ae303c8af4737887a033c51289f9038f0b440038333070e2f749488981038d120e11e843d11550a2635d8a2c847b033c7d08a24819f1cbc50b89f9019e120c4e940cf800e1cbc50b8a09137a38044d28043087a289c38e82ad145a241c0ff83290e6e1f743fc8239047a033c14447378a1a1cbc50b80071c0226944de8329087a289c0ff8a0900861c741568a2d120e232c46b86c71ae21b1415087f11e321f6c3f0887d16da2e1c6118b630e511cbe30c8dd50a1e21144de843d144e088c69a8a088e4f1e4439f44838c3210f45138dd509051c668268752887b10f44fc46fb87b60e1221ec0070d52322c21e46a9800e4ada21ec43d13a5115e22b8e308d0b106416b463785a23e5230ec089010a127a2fbc9c5135a1444508400f8e0e2b645db800e8bb7159c2ebc84110ad16564d285e1134d150e2d486208a17001c168825f1a710ec61d8847289c3039429a443f80fe14c21f7c0eb10963f1c07243b1907611120fdc00703df152470a41c98cb61ac20dcc0ed113a422c034419b8cb6383c340417381d205f20a4c1e1159504860fd837f1d1500f67e08e7e805b00b4281803d0b7a2a24755403d807a) (q (ReplayFast.packedGroup 6 0x2d7c0cbcb33032d0aee1e1835d10350aa6072843e807f00b401f82d7029a0dc4796825d00290a162de828505ae25aa015cb6b03f600aa143c1e112a50a162de803e84f321d446588d719fa187c39f8689093a1e4213bc7030c8e2af2135cfb1256109961e883cf002a1b941358ab309a6099435a426b8e161acc132c3570e8508c62508838845708ac2ce859912060a82115c907142e16ac1504229865e39ea10fc9a513ce0c9c93b421385722c320fecb59002907ee45e887711662c4c6b141f796361c0c89585190a36100421286550a0d04e60908223027106b63458dc8830b06b4064850d13ea00244fb8185089a041c2a6899f08ea267c47d82dd10be2e7440588d717361d4444182bf0a5e355c178868703a213f464841ad801227dc0c280c9020e15344fa82dd000e06b44fe869706721cca0c2c9f5030a2b041328ac113fa2efc2ef81ad805207ac0234185936e27d447d80c913f61cec28681ad008e249c2f281f70d3613e46338935177a215c42d8b9d030a231c4208aa710ea03bc39f84a321da1dda0fbc0c913f6179465141ad801227dc28180c90a1a264c03d89b7001227dc0fb81fb13fa0b8c1bf81ac83f7001c34b8c6e83ef14340648107194506b618e8649046103260db850d011a15244db831d03f627f43248452813b152400385b31f56140c230815100b20532046c00913ed00d64ec80d31355002604e850f001206dc2868007001a011c27985990192322c34b808d200e0a1c366803501a317cc902408d813a00240648697000e1ccc28785b1191602340db87110e26196c32e80d1035a07f410981f705e6030a0fbc0f1028207dc30a8e38842700541ec8d5f1b1507f60428cd70dee13ac8658fc11826051c3418279196506b600481b7013a001c0648c8b0a1e003402384f3011a07f2068c0c90cb61c4c00481b7013a001c34b850f0b62322c006804709e6023405c810b010a068c26681fc8193143c04e8009001a011c2cc84f3000e02340db850d01a22bcc1998b79014a032443288cb11ae09041b981ad1b36087c1098bdd00f617cc1a141ad80ce0ae46cb81ad0766339437e421f81e20dcc0db850d179a487c03d81c302f20d0c1fc85df0dea19020fec8af18b507de0338884835b18e42758bec81a300240db809d000e143c00680470b32023428689fd13ea10a46308849176e2f92064c0470b3213cc2878009036e143443f884d173a2ed428d85190ee2087c33486c7019203443e782c90fd5062e0bc864481e71acc7ff86fc813b002400381f70bba02743db897d1365027667f80470b3213cc0c5809d119621fc42680f3035a19245ff89a8835b166427981ad13ae273c4cd89b30c9e07f474e40f38b3213cc42681ad10fe1f3c07982bf0592273c4cd89b315a607f60fe8622813b062c0048cff04520d04023859909e606dc286824104ea08ac13588f313ae273c4cd89b30d8a010c04e87c884d7029434d8c5504d60afc3e787cd0f961c2446b887b10922a9c405852f07222e4c3948b1884d7243c0798839094246a2115ccff008e090413a818b014a1a6c7c08c550c9219544878a0d1352270441c86230942127458e4229808e1664279807b1ece08a43dc873f11e6275c4e7899b13660df41bd86c50852010c18791a919d61fcc33587db1e3108a67b3807b001206dc28688cb17ce20143e786871c6d07de00489cd0316143c0db850d001a27f4023864909e616641aa873f13ea232c2148c1683cf001c67a418b99fe011c2cc84f3001206dc28680071c2a153c2f98d0b10ae2e74463884111ae062c12041c9845208ac154916a835b009c011851e815711a44b7401f800e0a142e386328013007c004850f000e02ac56086971fd502ae052801f0012001c5df86df0ec6069c3198bbf099e134c00386df0ec61ac435a8fb10cc609dc81f80ab057504e63d9823a80130024083801f0052011c0fb85a3000e06b409c8c671526215c4fe826b00f61efc05241398052011c2798a0d11fe26e418e8138835b275c54989ce801307dc004810f020e007c01480470b4607242bf80230359072600f86971b4227d20d6cc670ade215a004c107003e00a402384f303ee168c0d681c911e631dc080885710be2c6c420880b0a3614642b280c907fe12540f3866713661444191822300120b2418a41e7803e00a402381f70b46041c27981ad039231dc42b88410aca2c6c28c84950a36034406488f31f02275c42e8c2505921b1c1a341c9835a041c00f8029008e07dc41a8849176e31da0d6c99b11d6143c083801f0052011c27981f70b4626644be81391352154c5604139857e0bc4324852303fe217438487cd235211443ed885711121ffc424842b096e356c8628774803f143c0fb801f001a1cba00fc1c911b621dc46b884d11aa13cc00f81f70b46146434b85a30a1a231c2f284f31082159424b873f04ea159c0ac8667004e106c14884a31a2a19ec3de846b03ce19743e7809f068a04e40d6856e839307dc28685e509e6156c00f850f0b46001c0e48519083645d49028c8b0a260cdc64e87b08147028c0ab8138839314342f284f30b462124426881f11961cfc0c5c2750ace05642b2849708d21d543a8887903161b3434e84c1039229fa00fccff008e07dc28685e509e6168c00f88d711aa21344638841014a1cfc2b28567092e) (ReplayFast.packedGroup 6 0xb1c4f382f510290ac608d834311662edc51284b707061b0453888b5118e241c54182b113ce0bd44d28c2b12be316454d84491eca17a415d42f5870e0b441c1873b0236011c51583311e120be450b860d19090ac625b8f0d0d8615ca10dc11b144a1b041a188b5118e241c383884509f613f42fd856104363c244f38f0d0d860a4210dc11b068622f45b688b314e222ec4198383144a26944af8a9b00863d946e28b630889081e53882c9043619643cf831510ba091c17a41d5937a0d0c4598a71116a0e0c16e81f3060e081c10d81d5062a217415882f592be211478489e6840f1b0c333890705ea081c2fd87d2860f011c51582bd058e279c1c38f6905fa26944af83ce85eb21b41a142b1808e0d0c1e68a2a839f2d2c50b415393f2054c38681cf0bbe0c1a0e7c0471456046c4848a2d07061c8c4598bb7003613bc51481cf144a241c2a082b113a61c8c4598bb70a822dac67e88bd10ee29c445a8b75096e316408182bf0f9a2a0c45485610ae61f1c73e42b18036011c51584ef1452257c07583311e1226f47e389e71b22289a0a9c0471456046c4848a2d07061c8c4598bb716262dac00d84ef145228944838a2f1dde36041198cfd05620e1200dc1530036198c1f582f513cd0fae0238a2b00360ecc16383dfa39a26f21e6c93b13790bd612f91430dd21aca0a9c01b076628bc0a9834311662c4c6e6875282a70f2c4f3401b823628940238a2b120e006c5138909145a0e0c39088b5117622cc4638aa716260bd4517888d02a6274c1e689e70d8e35a47868828879b097c31b89f885eb0bd49324153808e28ac1c1872111662c4c08d8a25111a22ec55388b5118e241c36380031ae2279c41485ef1bb9006e17a92650cc6006c0238a2b0796279c12f806111d20dcc0b681530aba019c14f8b952002274a1e5ca2f0706011c5158721116629c400989bc86731b1c414431780c223a40d0816d002d0bd617a811b0dbe183a17ac663003645ac17a89090d62134c24584a9008e046c516838314561c344f38723116a1ac400184d313a638746df42f58cc636dc8b589e70cc61acc16381e30d62387448489e70cc6011c5158a2d07061c8c45a800313a6184c34084ef1bc6289a08dc11b13f10a7e7e084370d02083417a84e0841311341ed890d08c9069e2268651117622cc5538bb71df232c434886d10411054e86d8a52827b0aac0d384d90029046e504811b008e28ac513813d0d9a0e0c39088bb154e2ada08dc11b02a628a2138c2bf15cd054e1c1804714561c8409e86cd1571046e09e86cd008e28ac08d89d319ce1b7c32d8c57145a28bc0de83830e4233cc45a85df118e000c4f383c70de619042c6873f06e60fd403086f105720ce433e413d8236274c0a98be1145a04f4138829f1452196c1a188b50006279c0308ba10d62234c036836b05ae2964340429f8686054c09e89bd17c228b408d89d3116a22ec0018aa713ce33ec51787671b260f54318844084e32f8451680a50236274c5f08a2d02a6289c1a188b50006279c45d87df027a0e0c5d0825d0e8e0abc4de81ff1e8504f65f08a2d0236274c09e84eb20de08764f38003116a0d0a09ec37317c228b41c18153008e28ac37e83eb056e26f46c98a2f0e422d2445d88b30b1a2a9c5898bb70c82177c0238a2b0eaa241c50483ad1a623be45cd844d0e0613f40c7820b0d2101b612e8257027a005423d8fa300d907f60238d111455054e0238a2b0236274c190811b13a6011c51581fd145a054c274808300de279a0a9c1530df907f610e81fd145e011c515874307660e841ef85cb0c82177c5b0421d8e8613ac1d04083878a020a0fec153079a0f2c0fe4153843a0a7c08d89d3008e28ac27486f5137a00543a583c7145a054c4f3421d843a0a7c0f685df076628bc3aa8b15068508764de82b907ca0f840238a2b0236274c32186410c6a413c5168a1704e208744bf427187660f244f382bf0006200c54b402180421c9208dc383008e28ac08d8a2f137a088c39088bb11662a9c5388bb704e20c5c2ef81ed0dce0adc22980c7085726944af8d60862f1d9c93286cd225a28a2138c3b30792374c4f3421f89d213ac00a9081112a0f2c15b90fe82370e0c0238a2b1602046c3668a6713ce0e1c0238a2b0ea60ecc1c1872111762a9c4de8271043e06f44d2833107e5087e0238a2b07061c8445d88330fbe22cc08d86cd0ea60efc3a88317043e2822138cc5708c1087e0218f13085609c43d9411b8706011c5158721116622f45b6843f08a6031c4d2821f141226f40218747088206ac4af811a88c333ec5144453a10213ac37e443f808e28ac1c1872111662edc45d87df120e0abc4de8a09085626941988391108a0eb483188108857011c515810f1b86040410f81f316de0b441c3913488031b141504317808e28ac1c18721116629c41e0875503220e0c18b83f9844626f21e7c0c516dd087e5388047043e28aa1e1c04714560e0c3918b6b0e76241c512860d04f10e460e2854b009632e21c1c04714560c944de43558b462dc21a3c649016220a21a1c0470e3e28aa19cc2dd04210cde081876e8457058c3e4421d920e011c5158a2f137a22cc5898a71057e2b9c68888b5118e315445d8aa700062c6c2878121044633ec25f84450fce08ac1268e95043a1a7a199ca2700522902179c7231166))) (q (q (ReplayFast.packedGroup 6 0x3cb41e9836710dd02de045916b000e02dc07a87131c4e0b5a07acd9f029a0dc205bc08b22d6001c05b80f51b3e02d41b840f581ea02dc045916b01ca1c4c16882d70d721044296854d15b639ac26140f5816e022c0b7916b17421acc7e0906b20de1c4c33080b50ebd02de07a80b702df12a435a40b7811603d479180b720de2e8207ad16b01ca001c29a8b5505b502de359808b00d234fc8b580e50e26198432d907b05ea079c2ec408ba0ce02dc1b280f501ca001c1b18d9f016a2eb40cf816f01160bd40a0814d03320c640db81dd0bb10bd616d8534833305bc05b8365000e0d8c6cf80f501ca053405a819f01161ad42458e1d095214d20b7c007016e0d8c07a8d9f029a03945d68141016a0d941ac808323b21b8416d87390d6a05bc29a40f5800e02dc1b18d9f06ca36c4331850309922a9205bc00701ea02dc0cc8db104be2f346078c3d0106099c1d4428584be15720ccc267033202dc132c0cf048706144e641e781ca15240f3821d1e5e306a0ccc0e5016e03d400d83b3000e2d2c04183c9019e1434121861b0332191c1b9906f07ba2e6423d87350a92183c4c3813d0b2632fa121c083000e367c330848506c21ada0ccc3c901ea0f1c04180e5000e0b5c30d836f04ae1abc35581990186042c0038e0084630394085854d184e08720ccc0e300d204f42678199209e183a0ccc007096214a48ad860e827b139c86840b7800e0b446cf813d070e47645e680b7192904f607a801b1676033c00383b3027a1c4427780e50a162f347e08aa10d9a426c045819907a214343a988d711aa1db4420855d12de0a7c23484a5046204242b28593051108c62a4863c827b001c1688d9f1b62403c6718c950186068c09e808b0d6a095c1ab8e8681172a2c045413d8d5e31147e084a9094e14d207ac0070052140c0168db1027a0f6407a82a3188a3f042408fdc827b140c0418d8f090e16ec82b858b20de095c09e836f0e26363207ac0070a0636c4016802907660c641ec808b01ea2fac2c48489043a08c42a481e6846300b424f40f58052143400385031b620a14067858d0b66333407a83730e7e231458981070ea90876072854d1711086e26d8014842b232c5ce891883fb14b42bb853483ab01ec4f741cf854231fa0d6c65b0d661ac480e90b4834f227433b8d2483371c0c3368b9e82a7054c072414f8e920dcc85b41398e92048e5d082570ba102b6056876282371b7c3a182650ec641ac056c70b158e1ac2024c6df0ec61d9c37e870b1f62233a023c2c509d9006e4fc8049145a2d440248a2d039e011c515871f015a289c5048429023628940238a2b0c92279c00d89d3120e22d443e8ad3040207e409187870f121cb43958c928247192445a887d15a607fc45d883316ea2c6c2148123008a0cb49288ae51061048e32488b510fa2b4c0fc8201117620cc58d842908ce118c24e84470f5e141c2d288310a3902b60568049145a1d040918a290e860e8456384af0335048e0238a2b0036274c4f382c10ca2211492140ad80922d2c51640498036274c10e811b144a012451780ad0bde011c1a188b316262824446801b13a622d44638d71117a21dc45d8aa70fbe0e0c51589071b0a048c4de84450446048409c86930542116c02185a70d461892091c01b13a60afc0238a2b0e9e0f7a056c11b00920d0c4598b13141228bc512888d0036274c45a88c71ae222f443b8a7116ea0e0c48388791c7607f415f84450e7a0a82024c04702360e0c515801b13a628944838723116a22cc45e88c714e22db443b82bf03aa35c40918049015a043c2c6873f0c42187c1bf814f093a20da091c4fd09f6179c2f5853b03a20262056c1d5008e28ac1c18723117a2db4459801b13a6241c02480ad145228240d38d30809313f427d8bb714e2046c5128907134a10ac02d8867000a088c11281d10bf601245b140ad8dbe1efc0d68a1703aa13bc00d89d3057e0f2402383831456241c50480ad083642dc296853506e6048c10a41d58036274c15f804714560e0c39188b3176e22d41e488a7145249942ef83ac835b086c0238a2b0236289400d89d307061c8c45a8b1b0b46231c0d6850f120e1cfc1bf884503a9086e0238a2b0706046c5128723116a2c6c2d184a118c1075658d885d0a3619543298506835b0b7c39f401b8462011c51583830e4622cc5db81d5145206b436f83c90036499442284090bbe31644d2401b83aa28a400d82310436090c1c3870b0d621acc265848500da01fc5349111254908c64f383cb13ce0b1c0238a2b15c228b408d8a2507061c8c45a88c71e1a2c6c0ea890705ea285c306884506aa3184675837b04610bd64f382c704361c3c385804714560e0c39188b314e20754514801b05ea443c4af83f906290bd636f908107321acc5918e3e8437086c0d642bb870e0b447434243870e0754514808300c218dc534825d00da090c0a382b18cc21ac20d6ca2f15c228b40238a2b07061c8c4598bb714e22c4c16e811b144a37546c08bc30786279c78489a5035a10aa10dc04714560e0c39188b314e2075451489070f7e1b7c4f387630ec20b1c1d980110bbe0bc425987e8840f01b435841d58d360754455804714560754513864b1676279c163924320ee21120eac1d515c228b20eaca09137a0d0c4598bb711762a9c45a838303aa081c10d82b10e0a) (ReplayFast.packedGroup 6 0x211489591f9152a26ea04ec353001202cc4e689f7025202cc4cf89b7013a006c27c851113e902760558353001202cc4fb8549139a0b4400385030b663eac04e87170826060a059c0ab06a600240db850d005a35d405989d913a215244d9822320ea177c2f9801b1e6a39ac59a40b386a60024003898100e3003403840ab84ce033c004802d000e02ac05989d913a226cc3288e0104321c1c3c540b3800e099c067802d065102ae13380cf020e00240168007139a27dc05580290a1a0bb44fa9205133e235c5ce8474815727ec01689ff11f6099c06781070682006c49384f913ea319c6368857118e21042b386c102aa1c9a04fc1e310d5022e5fa899e80c300241a9402f811a0d4a016c02d005e018400683530012001c70a854f00e321140dd406381063c52030c353001200b44fb802f06a600240db850d005a286c4dd857b1206071c4e88d75243a281c15f831d05c6268c1c0837f0086044c647877d0fb203f456c872917f500be016800d00361a6c1a0800704ce033c30680091206286403089bb0af601c450d80630c92274490e82bf063a1efc2868b8505c60e041bf882d10fa2dd45e5885d160a1b14280829100aa1f94249882b0f4a201c216824d005e21e2038c061000e196c045850d00e21b34359916b04ae322c1088c808117018400387be80e3099c0678009005a003434d8b850ea22354463884100122e143338a191206006c42284a280c700b4030800d05a20e1c5ee91d91fbe31141b4850901e205ac00c8aa501b9018613380cf001200b44fb403b93ee163c4fd402d80760424016850302a6022c07288e9025e0c5c27780710d9a001c3b2850d0ea2235442080ab0ad900ee045802d01ca23a4281806102da005c0ca8285062e4512016c071000e36c401d802d028e315a016c03b0116001c6cf866106ce1adc208802d1e46360a016c03b000e367c1b386610d6e104423f8db1005a0b4403181fd20ce1762031c03b000e367c1b386610d6e104416885490a66027c56d403b800e022c03880b71b3e36c401d80bd016614cc29a90670a92018a059c431016601a2031c007005a367c03885250bb211fc03140bd800e36c40458071016e00b400d803b1b3e0b4415e866107f62b6c2a6809f20ce042405e82570d5a01a424884310d0a14b4543858d0dbe110c36680071c02143427c80cf0e3a1d4446b88d50aea2e743e7884104ea27f42a385670c9e0c0c081815903c902f6330836d0d6e2b44208852c805b00b453c409f800e367c0038e0106a60b4401fc0c9139900ee003808b00e202dc3308db1007605dc0bc80e902e20db401f80bd04ba1ab404f852901ea038c00a800718d2330a071c4d909a218f204fc007011601c405b8d9f00c71a1426b84548077001c0458071016e00ec20886ad1e4614d201dc007011601c405b8d9f05a2198435b835b00c600ec8338a8b0dd2033c22a84190a4a05f40da82428077001c0458071016e1984031854d017a15246d886b7005a006c6cf835b24761b34286860f1baa00ec3a4817d019e06ac62b81b50ea2027c46d403b8a4a05d434281a909ae00ea031c0071b62022c03880b70cc21adc01680630a62413c0ba80e301eb1b7c30781a918ad038e00d807101ee1b7c366840d0a1902de16b8c9f0c3502ce38982d708224782043c6b114b211fc4ab806880e302dc038835b05a2022c043813904c9027e43b8b8113f5021e05b807106ce0b5c1688713000e022c8b5802d04ba095c072839d010e183c04f854d017a02cc56d8171035234dc00a40b3800e01c4389808b22d6039405b8257005a0b5c043809f0a9a02f41ce860f06ce097405985350d6211fc2428069168600ea059c07114b20b5a04fcb4b14b214b44ad84a90d61021e2a4904f14b214b2038c007011645ac05b802d04ba03946cf8d39175a1abc07a836b010e01c4154852d0a623fb425580b30082038c1d4839d027a027c85e860e81c7001c045916b1a72021c6cf821d016e01c402080e50a6202cc0718bad0a5a3fb425580f50d5e00b412e8af90f362d2c30781cd013f136c0d4803a80e3099c2a480cf0212001c045916b016e00b400d8d391b3e021c10e80f50c8e039403880c3192a1d7c1ce850d013e152408082971335027e2a480cf0212050400d40718a92033c0848007011645ac05b802d003634e46cf8087043a03d4323809f01ca2eb407b810b034a05fc3b4807114d205060cf859303322752038c50d09f215040b788e310b6217c164830906020efc55387bb1d8e27f403889f4810f022c07a836b06e6001c8b580e51b3e02dc016801b04ae16342e8904f019e021c0a080c301ee12ec3b4850d042a1cfa0cfc50d019e042400d808b14d20664479805110b209f20ccc2bf02df13e479c8540828302dc12e80870076001c045916b005a095c2e880f506d6413c0728d9f192a02cc293875f073a04f430781a8827b001c1f48734810f001c045916b016e00b412b85d101ea0dac0bd8069209e34e435780e51b3e021c0a08c950ebe0e74307813c8283039411880c281eb02dc003808b22d634e43578d9f005a097412b8141028e01a400a816f209e12b407a416f800e022c8b58d3901ca367c05a80b704ae0504034825d028e0054357802d047a14d42a484ab01eb010426d879b0c1d00b612e8257005a41fc82b801509a6)) (q (ReplayFast.packedGroup 6 0x34014801b0792016c93285df017a277447989d70b2602ee38f88b516d6231c67e80bb0e7d02f6014801b09f22cb405e8a3f1a4647a439188b5116622f45b588c710822edc43b8cfd01de159424b8bf70be203260e7861e817b192425a40b3802201240068029003628c44fd84f90c92016c25a89d480b71b7c3df870b22d6007c5a0401180920034014801b00b628c44f486490021016e02d80490052006c05988f713e227ac27c85e10c921c7c45a8b6b2486231c67e82bf161202ee3628790816700a400d84f9009200a400d80bb0bc202ca05dc4f7147d02ce36f80490052006c2c9802900361c7c45a88410ace04bc0598a3f0c920362059c8410ace231c13b8b09068a217202dc04900b5023611686dc80b700a4046801a80230b1c44f400d800e012436f80290036004402d800d011a280202dc0490022016c57f80290036021c046c9e113fa0b1c4fa807b8c9213e44a1844d00f5021e0038a0080431134010407b90ba0bba02dc4e90c0e004436f87610e1602240794011800e016c00884e90dbe01244b9406d800e28444ed81eb1479016e36f8d930092001c15b8dc080931b7c014865b0c521ac4024806d00b649946c984d30c120f5470e821f125d016e36f804900da103c02d865b0d624b743ae866f235d01b6024865b0dbe1ac43148029216a13a470e806d23a200541e892dc80db001c02486df0c5242d4274865b0d6200a4275841509161d343b38d93076a177c318862d0c120944043842704b6012c0368a111492287c57a857f0bee0314093406d8e9a096c05d4049809202cc02dc6290dbe45ac32d86b100da00a41e48b4124ca15f41494049817a023403d865b0dbe1ac431480290036407402488e50d02129c8d780b324ca3d2c88883b30ec2371c034870f1b961c944598a71176e13e4685859500b60eba024c62905460a6c02440bd8cb61b7c358901d011a18a402580b324ca0f542a88f4b22221bf4472826107ca1a04086812b235e14a409240b38dbe196c358901d216a18a2046c65b0dbe1ac4314802909a6187470e92d480f7196c36f86b1203a01ec0038a1108d200a400d837509f22fdc2eb807080f718a436f834d216901c60038029003613e41ba8a491b9e1592030c0072215014616b82d2805b001c38f8a48803f081c359400d8312023a004c007149243c442a853e800f001c00f805100122604038802d00f60034014850d07720184059808d177a26fa059c061001a00a400480710a1a00b403d83b9003e0144094800713022ef44d3408d80c214440384061801a00a400480710a1a00b403d83b9003e001c0288129130201844cc89bf089a040469040618e060034014800900e21434016807b0772007c0288129000e260403089a7089a384c5c340618e0e003401480090a1a00b403d83b9003e0144003898104ce033c0838e07100a447a006c01b003e014400480710252001c64584f9001a26a428889c0801b099c067801f001201c402880071302041c0168a7300f5002600f805100e2001c03082671916033c0068009020e211450d857b1a69018600f805100e200b403d8007036e0d4c9488009134626ec59482c71a8e0c8c18988091042145a028c00700a20234398405180a200a4006802d00f6023403085b300e90236028800d005200b403d854900e901860288c210019014603080b30c3201444e8802d00f60b0403888451bd62fdc42b88a710ba000c50e8d5508ae033a028c01f1696006c05980cf0c32041c00f871d00a23384601802d00f613e46858857000608644d940518166006c038802d00f60ee404680cf08be01445de40b38036007c016807b016606dc28680bd00a235d42f9899b0772326c33a40bd803606dc286802d00f60d4c0018857023e01c2059c061003601c400f802d00f628644ea8b4b09f2033c083800310ae2fda038c07100c2281a046cb4b003d01c600f802d00f6001c0388a0b036e0d4c70089810a92143439a89a11ece273c1dc831b00063f92038c01f000e3804016807b058e26e44d08101064601c400d88fd10be202c6634071805a01ec01484830a1900fe3ca809c803f099c067824304ce033c046801f007e012c096402f8052006a00fc03f003e099c067802d00f600bc01481070806342c2ea8856805f099c067803f020e01c200fc267003e033c01f8107005e01c2055cb9d04f101c6286802d115e342475e8070805f001c19a8b99005d027619585910ad100fe1a9800913ee00b403d81b70a1a001c2a487310e6a0c6c01f8335115e01c440288d71b4e177c7668f3680e300b403d82c7152e3a146ae403f807e0d4a00fc1b7005a2efc36f801e805b02f405580710166033c083809d00120afc01680070192270c4dd88ef1c0226e44cc834f08ea00a42868b9d11ae12e461140c9813a02cc0678009057e00b4064800d003628742c08a06819302f4055809d057e00b40038e01019226ac4d08651069e00a4124850c819302ac0038e010446027418e80bd00e202cc0678107057e00b40808d57102e0c5461a8a0f100a229c46b84030052143491a8c22817b02ac05980cf001201c404e82bf005a001c5198a19137e19447008a0b0cca269a059cb51015702740c2835280e30d4c01680a5000e07bc0558353001201c2055c09d06a6002406481b7057e00b40038e01001a) (ReplayFast.packedGroup 6 0x622038c141028a338401784f900e1032609981350df501c60a28ce1010e2d2c07780f50d821b0c055802f01fa03bc2c9865101ee1f343e888c510e22084411873f18ce01c42b3815908da032213fc5651dca1882133c10705f1062607e80cf0b1e13cc0a08e8323520bc443a8c9118be1134228818884b303f407b814104b1094e3a08743040641aa0a2c10301ea19440038145019e02ac2788a94848f040c89f80f4828b03d40a281d5000e15540814145852603bc04380ab01fa03d400381411896235c40281451e1202ec081822321a5051662588d5118e235c3b680f7017a35c470583851a8217ea055c087027a2d4415f80bd01560cc40818145019e1c1c38280fd01ea03bc2d1840919c22c3c67d4145827a02ac78482bf017902ae38382bd013a02b407e80bb027a0afc05e8387015605142c6824704a609fc1224253813a02b409e82bf017a02ac0a283a3048e0af46ed8267013a02b409e82bf017a02ac0a282470b1a0e1c05d870701fa019c2578fa704fe32ca123c231045a01a41078abb04a638e40d7c6d700fd0516055809d015a04f415f80bd02060e1c16582c901760af407e80f501ee1f8c07786c3048e00bc0e08ce1051606bc2d4838509260fec0a2836b003608f42698082828b05140a6865f041a2e541298aba851700bc670832301fa17bc2f6822319f603a44488aa700861e0c46c823b12960a2c3d941af81ea1b0415f82c701fa03dc0038c9d0aea236c3c88877035e150a123c2bf017a04f43f180ef01761c1c07e8593048e2d0413fc141025e176c5fa4247827a0afc05e87e301de03f42c980bb0e0e03dc67085e504f22e7462c40ab857e02f409e82470fc6033c07e80ef0b4602ec05580cf01fa03bc2d182bf017a0e1c05d8707057a09fc17e8141048a31dc09785da84ff033c07e80ef0b4602f438380f7018a03c428d8b41109a3384132c5e504f102ae01780ab19c1091e09e82bf017a040c1c3824715c203ba123c58d019e027415f80bd05960b2416380bb015a03f407a80f70e761b0c3608265005e33840038223048e17bc2f6827f12960ecc1df8b65025a03c41fd81b3029909fe38388d711aa21343b688c70a36146434a873f07fa0fb2123c6c1193a15d446d879110ee3e0a055c2bf01fa03dc0a080ab18ed09166228e7f013d02763338061013a09fc0ea409d8cce0a3c670806101fa02742f2808702631d0c3a082030741027607a866700c20a3c04e829719c2001c0988ae1010d04c632583e711aa238440788d70eda0ee47bd88dd0d7e1af407b80bd044a1cb4148837707ae0d2c0988245171e184407442258c96091c0fc82250f410a5e1a0813c813b199c14b8060807f2104449809d0ac6157c01f409d9082203c1a886a5048e027201fc6a70aca091c27f803e851f199c030828f052f033c149cb4b010d0a3e0a080fd005e163c142ca9301d109fe5a88086833306644d7427da032005213dc14704f622d445d8aa7210a00bc006829d13b109ee39080bc84ef0034052400185860002007c705001d04462f4811084e31134408426b89e6222a00fd16b003d099e2ad85d8802f156c00b40198ab60062132c55b0ba509862ad848a84a3156c24742498ab6183a00dc5890035090e2c1801a847b161400d414d829a006a118c5bb003508b62df801a843b170c00d42198af2006a0a2c1450035052e0a5801a842b16f400d420788fa006a101c5c1003507f6302801a83df180400d41eb8b72006a0f3c5b7003507962da801a83c716cc00d41dd890e006a0e7c47900350736244801a838f120400d40818102006a0e0c5030035013e256804e8003000440341bb864209c20dbc325055906d65f0828e834b1cec6d9419f820a0cda0cccaeb01dd016e02d80f683131264217405f865e2f52011c0230a0d0096012805e830b009c3f54183804a080a0bec0670f4d05ee198839082f30b4428441778a9607020bac50514d505c65a281d482df2cb407b416d961603da0b5c587003505562c5801a800f001c8834153800e45ca0a3c007054d05060038374827f001c2fb413d800e137a096c007104d01ce00380728257001c26e4129800e2bba05fc007017d049e00390428237001c6df4113800e2bc2086c0072171042e00391a68213001c6544107800e0cfa081c007138903f60038a3481ef001c48b40f5800e290a079c007067903be0038a4881d3001c50840e3800e156206cc0070aad033e0038a1e817b001c4ed40bb800e26b2059c0070e3502b60038a3c811b001c34c405b804e318c481404988e615aa014c44f011a295a008c0e500fe0aa48e48532801b001c02480ad002228f43248029003613e4006837500b6137c42e885717ee284202dc007009202b40088a3d14021924014801b09f200341ba86df1492373c3df805b0e16276c35882bf08d21f444118564815b1b7c08d87410e8602cc1cf80ad074102ce3a080b302361b7c014817b074e09fc13d826b0d6619845ef86b48167046c36f8bb10e861d041d280ad815a12a48204011809200a434d80b3017a27f450189270022001c32488fb0052006c3a68fcb057e2d24390838106fe1b1445a88bb11660a44186885d154e29c444d8779044a35045c584c51ada1b72008c0b3017a003402489fd002200a41a08a03124e23ec09f80ba817b02cc00883410092)))) (q (q (ReplayFast.packedGroup 6 0x240436683b30245022e5028087008208542e882690b1a2be483b808b021e054c58089011e3e1d3c14c8723117a21dc4e689ff13ea27ec061816f0daa07ec71e8621088a057415040c382a62c044808f1f0e9e1c8c45e8877139a27d40c6816f13f607ec71e862102be20da020caf920ee091c3a4906b072e021c127824902a61c8c4598bb7008228e46338a148083054c39188b31626093c4808f1f07661b348b5821b05ae06a4298853501c63c1425582db04ba0d7c02080c309b609f20d4d16b01be06a210dc6610b3d06a6071843d1cd62b6c7a6852d03523c1425582db04ba010410d424f838e006c0a6c14d0296315a123c007140a093c1238535083641dc0a98723116a21f44e689ff13fa192c338874906e60634170889e8117054c045424fa0ee054c39188b3048e14d478282430bbe481a123c74906e641dc0628153031b063439141d3859e15820c1c1d30305022e4fd808b0e4508e611c802e811722cc5db808a847308e45db808b13f508e64599078846b0f4400c42279b3e325417e4093838a152c04942198bca33ca0f6c1dd0485062e034891105f203640c541eb838e1ada0e1c1b305f2039463281e08373007c534414d835645ac0a641b5801a001a0d5c1cd056106261df86db044e1c620b5c4210e8d05663898661029a0dba0a8c25723c2020c10c862a828b0774041412983ba40ec4b7812882671ac481681c700d104a60388081023b07740f78242821b0e241c58bae819322cc58985e50b2600aa04ec1c704850256041836a80f3053411e40738be643ea038c1e503d601a2032c4e909aa47548c54025856e0cea003c071004a0254064808700c2001c081838705a200bc67080f5013a03a444882230f0601cc03c806500ce043405d8043064608e40f982fd01e2487c659410d870e0714198813f01060fca082c043064608ea03cc07301ea00bc670809d111e2db4168807905720adc48880690252070c09f801480f303a4081838705a2031c08280bb0356070c021832300d20474107920880e70e1c168802f03ca07ac03482b9041e031c8d682b301e23f2490f87471f5a02043768fb102a9001e0438071012a03240178ce1000e03d405e82bf028e01cc0f281eb20de01a415c8103044608d45554073817a0afc064802f19c2021c0388095000e03d401280cf00f20ecc0868073017631ec3fd8aa7013904a60fe81bd025101ce0e2813f00e600540fe81330c8213ac837407381d2071415b92231ea201cc8f9413f89d207bc320410d819200bc670807907820efc1d980bd010e01c404a8be101de03d407b837307020e141ed84b3021a071422080150267052c0fe836b0e2a08f2086c10d002a06f408cc0f307e5043615b80f307e101e6064802f048e338201cc6570071018604380c9012a01c403081e700f10326043809501922d4407740c9819233840038025019e03d4328881d01d104169118b0d1b3a1d1c00a86ef1f621902064c0f50d86009406780f701921b44369869d01d2040c22686510b3213cc111858105920b2c7c4800f0cfe041442488410d3e06040ab90828193025401280cf09e603d406482bf017a021c204813e8193194408c4095804a033c07a80f703aa04f404a80ef021a00bc27986510fa2208c0648119819e00bc2798a950205032636886d30d3a0324841410d821a075467083b901ea04f4708410d804a13c4067409d99f6040a04ac07117c2021a01cc65900450096043809d00e200e4086802500ca019c27585c5175e18ec25881510382134c1284025821a03d404e80390ca203a4038809501de1b04012906f027a04643408407026504661408c0d08e1009607a865101d2009405d840702f61a0405e810303e60afc226858115ba0704727402581d2009404d410d81d204340384025975203bc277870709f213ec27e81e30a6a031401281b90179009608080e9063e00943fe8b6d0232010c08140259ace0b9c0128102821b043438387030a9604ce05d81278cca040a086c54b0176026e288810280730274074807101ee10dc04a80ef024e152c05d810100720dcc837908103aa04f405e8003063e200c42b92771536026c7b18ce1076e00bc27c86ff1b6a074201cc54b017614a421b843501d200e408680bd102e040a01cc54b0176040c01c8ce1005e13e42884127813a10dc0388133028a33840ac8b590b9e049c00a86790dce1be20acc2b9056e413c03481ed038618fa093cb590b9e049c00a81b507ea333c3b34145886e10d407a874d000e00e4081822319f62244553880b11b205143398159031201a4141816b0a56043405e8147057e2a5c11ac3b307ea0fc40e280f282d705ac0de81c501760c8c71b81d5049e1d1c00a86ef0a8906260e185c902d70fd431f83b3180d056615c86f5209e2e540e18644828b10dc21a867d0e22197c0a282b9209e1a8403441458df2367415582a507ea0a0c8a640398cee19e40f9874d086e10d407a8103044633ec448878300721be46ce82ab07ea0fc40e181c5174e03ca01cc2af057208d4034831b0072051a099c0f500e202740998437012a03bc84080bd20de075400188d501ea00bc0e081e319c214c41f385df0c761d642748e6b196e05aa099c43720de04f40748581020502ae2f98da6813b01c457c806080e30514670807101ea0274055802f0ca2) (q (ReplayFast.packedGroup 6 0x13c4670864901de03dc5dd81f510ae222446a823311860f6c15f8e8311961b1c62a81f083eb21f458d88c71a9a21743638c5503e9014e0058053143628846aa82010016186448189d114420114503420b80aa0a44423849309ca107c223845c808b1c7c45d8aa711662c4c46180b10d8e20cc22684b509f613f45c58707031e20a41ed84650416059c3c3832d0089063e2fe90df031e34c2100c277144506167b788c3118e1b1c3628003108217cc06b8901052220a43bd8493080a3dda061c4fb09fa030a0b3c3811692059476a40c380aa0a444158493085a030a029c053001a09ec8758603005d016e2cc805b03d9014e10e80531482283438f88bb154e445c34d800b121e28fc278871f116a1eac58d8c4316ea2d1c43488a91071014e10e80530e3e192445a887d176606140a38d4c80a7002c30c891b1426221c324871f17a222d445d81ff03f2080458d814f10661c1c418872d00a61e1c42187af10a2059c557804484931c8445a88c71a9a1b143638c5505221cb468d42478c9202c46888828830b1b1c5a386c505221cb492182c5030a486c7fe421d93ae08744ef41ed83da1c7a0c1cffd04e6060a10ec00b13ba23cc024871f177622d445d88b31636231c5538b13176e394c1198338842f1c8c4598bb7162608cc1794203976e29c458984f116660b6411982a1037611120fbc723042a07b62b788b48337002c852403982022462005c00b17c200e2065c0cb07e904c60418015037a0fca01cc00b15c200e4005834d0072001a045ca8d030900e60058b4b03da085c0458203001607b47b38131028e1d043a184f90b1a0dcc1d0849103361c9445a88b316ea21747dc92631cc60b9489581f70072283a0cdd1a513d9022e0058b4b0262051c00584f901162d44006819a8117002c0a380750e4622d458d8b510115085e13d901684070e3400541ed96a2002a0e5ce630d9504de2058864826b04dc09a812c83373d9c0aed0eb1891054e01b871e826304c40054151886a3c020a5c65b02a2077481d40a389e6163c10b409d839a055204bc1ed047a052c00a408b93d227ac4f28a9913c5012627889d08017002c043403f9636091c546826e8017002c024827b005e00fc0a9800d13ee27fc15f84f32349008e011819b05cd0126043800b001a1c7c59d800b005e022c45a89ff09e6025c4f0403b8ca20922019c4f316361464211851b15da048c420885d058e00cc3e0883d0146012201bc58f0bca13cc45a88b3117a07ec58d8841162621dc01885190aca21e47ab83ff0761002e0438a05006e051c005815d007e23ec4fb89fb0076273427985e51d2a1c8c15f8dfb116a07ec42e82470caa194c1374037810e2814005815d007e00dc4fb89fb00762784279874507260b4445a81cb116500de005815d05fe00da005c25304060274005815d2455080e1348086813b094c1018253029a41ac5e68081013a08745b4825d02b2341a10ed06b06da095c10e8748813b0534835809d02aa095c0e68d428407080c0e3824f12de020204ec09d047a087610e806884d328140ae803f04d2054c10a872311662c4c538827d115e3d9c4fb89fb13fa27344f086490622491c6b4888d09e909f601f815d04d2054c39188b31626085412989f713f627f44e682bf04fa0efc1e082818c921c8c4598b13116a22346a692430eae111213ec7530eaa1b342ef81ab22d601e410e820300d204cc835825702b109a6129815d04d222bc4fd85e921bd00ce3838515006509a60a683930fc6311410e820321b5094e129808680631684018424789e62c6c1234037806e27ea129ca0504a61d144598b1302ba27ec2f2920484a7094c4ff4261989627ea129ca0504a6278446489b684a334cc3914249916a217445d8aa71166003c470857105d1091e420851b01463d3a112c4f5251d0276101809c84371acc35888d3235e39e210ac16f11e507d6162818523a619c20f3c4f30b3635920aec15d010d06a60fe87a882bb06a40ae81f5217e3e8432d87430e82079c69482150b9907d60ae90bf007e27dc4fe89cd0c92180a0f3c74103ea1d0a0d4ca0503ce06a210ac281185a1adc478826083cf42fc0a341a99f4222bc8c9418d829607f411e415d83ce1d020a7c87d163621748e98ad2809b13c4026413983fa0052091c4f30b2d038e12f8050811700fc4fb4079810201e201fc08715f227ec4fa803f005e41dc0a98cd2807f00fc4f08af9140a41dc4c989cc807f27d457c803f13f6281483b81530e3e22cc589808b04322cf43fb86cd076627fc8b581390cb641ac21b84e281172be401f89fb0e3e22cc58988bb154e281483b89cd11f6054c10a81c101161d244ff918720d622341178c9d12ee0a540c9843707c6111c020814e808f329450740418586011a01fc08713fa0104006907715f2054c020827b20ce3d9c39088b516ea416445d8aa713c2192442e802f1796203c45f89fb11f627fc1128be90e860dcc07185e30da21af401f40e38a0212f43ce40c383f23ff2045c2150e92093c8354041a0ee2be402080c3140a021c04581c081872814043804103822be477780e520ee054c39188b3162637744e682bf091a250a045c153181229da020ca05008241dc045808702a61c8c4598b130be636b2045c2150e810106020808b140a021c10a85d1072a41dc0a98b011e3e) (ReplayFast.packedGroup 6 0x319c78880290d9a08b4099401f8cb61d4400f875480af0184502806100ea00044f08723116627ec589800900ae03947778ddc80af06b436686e30ea21d4c2ef85e50766025c0c2814d00ae027405b40618e4601844e4891f012309c450a406180ea1c8c030890b141609c44df406180021c8c07c88b316260184048902b1b01024639188b3162622ec553888d021633ec0b78d6b01222b3a085cc4b1385018603081c1005206140a5822d00d103e647b89b504e2278a065ccfb030d01862f2865b167a1d4400fcddd07661b34816801f04221b5c5ca82d707160daa004c26113fd0016116823100d100060008005001a0182002c005001102e682781c5012641bc0348177017205ca044c0890dc21d1a002c001000e00040028ce08047078c0144005800a17cc011406da09e0ae41c480ca804700040364005800203bc05686c50d8e19240028619017a008c28781e3005207541608003111223548a988c3020607fc49583b914ba1fd43aa80f90f9a14e434840f981de02f40ea8379058203dc2d78c1102b61fd440687cd2046042c27d84fd03ae0ef40964005800206d400280098002021a002c0010282338407e80ad004602f40048649000e06644628b130eaa37741d980e501f200120ccc0ef0d8a1b1c35d83410c9203dc6b882910fca0afc0c4824d0332235c46a87cf0bf607e494e4199911a34bc1ed400981de1aec004400b80160662100c00b1ff507ee005883e83eb002c13541f1801646ea0f4c00b14c9079e00581e883a3002c89241cb8016438a0ddc00b22f500b6005802c833b002c8a3419b8016246a0c3c00b148903be00580ee82cf002c4ee4157801626ba0a2c00b1441030e0058a36814f002c52640778016284a02ac00b147d011600589c68083002c4f840098016192405e80ef01ee0754001888911aa02c44618d6900ee11143f6837905821b1c0048d710b5223144568b7b101a055c8ef40098d8e1002000c00b000228fc13b800113fa00040048a410e4222cc5db811f14190026004800113ae008c00581e3147e290439088b51176000c55389eb222e00a60e0814d000a051400d4009800227f40058001146228fc52089d7121e008c86e87231b0222d445991050d9e231c4208003162627ac3aa8ddd0766039400284f9094500160c2814d20de18ac1b5825705ae01a40e6822d00350006053800b008a008c0048721116a21f44638bb30d8e01540b38a391ae21b1487b830f11420a44186872111662edc45d8aa7116a2dd4324850f0d3600a406185fb000a0002014c85d15ee00a402041678e4222d443e8bb30e4222ec55388b316261b1c53882bf02ce091a02ac009008a1c8445a887d176622f443b88b3162622ec5538b6b13be192405886c513aa1b1c1d78cfd068e01540c3818f19190026005804513ba002c526872111762a9c4598b13118619240588bb714e222d448d800909f613f469781d1126e349a004c64910ba3dbc1628008830b08c412740098016293448d800904661dba022c045014f09ec3248725005e13e405340f989f22ad206bc6fd0e8e13ac88440bf8bf20f043aa40538e4222cc58988bb154e014c1be8d5880a71b1c32480b110520ee45be4045833603e405f8023008a281439088b510fa27240ff8b05118e1b1400189f30d8e2ecc45d8aa70fbe014c06b82a10fe23c6450a84591979014e0e081e3031a014a022c0bf033603e439088b510fa2ecc01181850d8a1b1c30c850f136e07fc1758649008a030c25a4053811a315c37b86f909d2014a0c2c721117622cc5898649154e02c445a887d176622cc5db8b1311762a9c0018619030a07040f1808d033a06340a68c57047a1be40f78052833b192402289e2830b192427c885d058a06120cdc721029f26cc4798271139d03e605280bf8016271c39088b5117621f45ba8aa7029e002c4ee89c7178e2c14250869b017e002c48d80f90395053e0058649149a45ec58c40f986ee39ca05fc91b017d033645a800313c102fe15f819c80a3014400a4053856e0052011c147004606d401180cf017a07c405640238046274443480231436014c50c8a0703360034511800b1442274438f88b5118e1b1c6b889030d8a0a843f8830d117a21dc4598b1311761f7c5ba887d1376487478c8e991242010c375804101f207ea011c1470016014c011890f147e436451889d7141a1c8c45a88b3117a2c6c4638cc1162629c443b80a50e7e1a6c006837f107229042128c7103f62dfc29080d303761a8a011c053004602fa026c00b146e29345898d6b123643c402640bf801609ec4ee88f313aa277c4e785a30e4610a475688b5116622f40fd86c70d8a2d243838b1b162629c443b852116fe058c1508ae70889022e0058a028047008c017800d014a002c2798a37148a1c942c788b516363dbc35f81e701161462011c723116a2c6c5ba80bf0d8e033493180230491033639188b50e0a1c1c0fa40bf80161c8c45e887711662c4c45d8aa7116a2dd448d8a4d146e19246a688c3057e0a0442e90590bde061c0fd872d1ce2169414840238e06193c32682370045014e02980ad019e02f407480bf057e06d40a3800b0c3203dc0778ce109e219240a791d704021f3479f882f111216ac43d86c7019a2c1c56981f9041503561c085ad01aa22b2100c3810b5a035459041f18016))) (q (q (ReplayFast.packedGroup 6 0x29c445d8aa7118e017c0098a390666272465e8649058e1b1478686c716322a5c15084c50f31004e39088b510fa2ecc4598a71162622ec553809300262702049c6c70052004c4df405f80021c8445a887d176622f443b8b6d11662c4c45d8aa713e626d44f489eb1fae062411186c70d8a35ac4468ff910520f6c36685a910862d240d5837302be058c0f089e1221e267402f813a80f3056c1eb40758b260992036c2dd000101961c48d7680c3394c10b405d84ae01c2021c18d023a005201fc5fd077a1d52000c147000100de08f8a0a8053231c7868d69068d008e4fa843b136d000600081b5000209ec006802f00421c9445a84f920d900864898a0f0086270a00fc4f90041000e1b9824113ed000600f8087003e338405e80f701de000c1a08023000217cc27c8029019e1664074844d21f6253c42b885b083a2104553856508d20b540ec80f5007e196c0bf81428053008c00f8003005203a401b80bb09f2026a01bc075009600da00fc023003e281402e89f4809326dc12889fe803f007c01a404384e21c9201ac91f142a1c9413889c8803b00740218221051a1a4a00fc023003e01744e7401f8006008c014806f006a1c8c45a88b3176e007c08f88ff00c2281a00fc0010e4622cc5db8b1311762a9c0258037008e0f1c0de801f00da01246054037837a024c10980b8806b008c0378003005200dc01a810f00de1c8c0fb8215140e09c44dd40378046000c01480010e4622ec4598aa716262edc01b804799aa33ec2f98046806f196c62b801f006e40b435885df209e11ec03240758a960714049804b20de02e422082b902d60052024c3c7037a13ac8378118806b1c8c45e8b6d1d8e22ec3ef88b5006a00dc04480cb055e281c4dd857b020a268a01bcc57002a020c15b80d6806b1c8c45a8b1b00b200d40c04003806e075405e80ef0006200c1608ce11c56040a01bc023006e277c3cb89ce806f00dc024806f80ee01765bb811e809301bc3cb89e2806f00dc05340238046021c0118049005200040288006804701240118029000201745028a230c32014452386511392096c39288bb11662a9c5db903115ee285487d85ff0322337202ec0490052000402e872311762a9c4e6805113b233ec4d9405d80ba008c04589f70e4622d44638c5516362d6c45989b70242080a02ec00100520124028802300b21c8c45a88bb16362a9c5ad8cd519f609c450740599376094450e40518cb60534094808300a223a462b8081031a07940a58070809301240538ce1006e277a024c0230092075400380010cb602f4077800311aa0ee43a986cd0435012601180290092059c0a2807703e201041008725116a22ec4598b1b16ea20cc5898bb709363a0487d805d0bfa01040cd83bb088a011473182a08093186439188b5117622cc58d88c7101e20cc5538b13176e016447989d1139601244e78e5307762ccc2268bbb046633741ae84450756085c0ec87c3108e0dec05484e508ba09b420e81d306a1016639188b50006449c47b809513c9008e0118087004628140118029000201d439188b31626025c0f181c10166481402c85df0f1e08f40a88078812f078c0e0818d0cb6315c05981ab0c3501d60118723139a033404540238052078c00081c100ea008c0ea80ef017a33840748003089a20bc444897701ea047404b865b020603a40f181c101763acc20d85350d0239ac46981a90479008e000802900ea008c05380410e4a22cc5388013008900de03789f2804700a4000872300ea053c39188b5000627cc011803680eb078c0e0818d00ea005415b8083016601643c780f307ee0fc4086906f0c7218bc21b84b1040e01e203ac1e3038207bc12181cf00c9008e0f181c10c32008c08e8075012f152c3ac81750a6207f48dc80de80eb1c8c45a88bb1166000c3ef88331626278c4da899d14ea11340c78043003a1b6c4998752806f22d445d8003154e278c0508cb113d900a6000802900ea00dc05e8ce1010e033c00380fd01de168c0ea80f70cce025c46b88d511b621344638cc110ee1cfc1b9837f0139025e0ea865b01fa03bc2d18667111a0afc6b580d5012e096405b8c22812f13cc2f2875110f21b34358846904fe159409b86a2806f00dc502803713f600a401b89f7012e022a01bc0290002199c01b8a23014e28e448f81e913be27248ca8723168e22d445d88bd16922c6c3ef8aa710ee09d41b982df013a291c36088a720620e14150872d0e021fc45fe40378052026401b89d50186242c4df8721116a22ec45988c7154e2c4c5388c55225236146888121097e065a065c59909e62fcc2b7403780520264000872311762a9c06981cb02ce0114065872303361a6c32d8037057e47341d980510d9a06da069c029012e026201ac8bb154e034c01a810b99f6266204cc9d1028a240c50c89bb0e4222d445d88b3117a231c3ef8b1314e221dc6b8888d0af63614688812101320f6c14887b30f8a08ec6388115036102de1d986cd00a1027634d8839093a128430f85190bbe13bc2798056812f044439140958e4622cc5db8b13046622d44638c5516ea36143d588a905e5018658d8599180215ba028c14d11d21acc3588133035609740ee838b00a1015e0a68155039a077416b80948053015c0438057000201d40ea80fd19c20504003865b003e235c0748b9d0eda) (ReplayFast.packedGroup 6 0x202ec3870001016e107800080a70834000404b86620002021c001011e1c3416880eb212234fc4918aff0eb62d5a020c02101150046059804a80130084045804300120014008802114a21c844598b13008202cc068802380020b4432d81c9178a254a004c0210012016c38f88b516360184011404b80960002004c00100220084002871f116602cc004804b807e020467140099626002200fc0710079006e030801e8023008404580110036012c020c041004207ea025c00100422944002805300962d22008c0010042006c00280eb0a96017400082d1209e02941c7892304ae453c60988970022105c6e8405d8002152c0758005247214dc0728f0512de029202dc00103c6070491c404b814a0dcc0a6804b0079014e0298004807b0004168803c80a70004168858d014a00f60a6803f0079012e02e8c4480371c7c45a887d1766006c04889c88037008400d871f11662edc08f89f48037008400d803700870084502401b8002001401082d101d6006c000822d04620294034814d02f9006e000808d0382046c0598f050e2e090c00d8fed0342127c267807c80830084087804113ed00f6040801b0086071c01e4037814a001401b803f8002053401f403780021c7c4598b13000a05341688081006e311473f8b6507662da41ec875302aa068c36686af039a0254099403f84be2f3433181eb1f8100de000871f116a231c00283731f822dc40d2858d049d00860008005081200840538037007e01ba010c00100420cc40028bf105a20e1c17c823f01ba10cc0628f09021e00dc02581c509d6110409884770962014c2c68a2319b6320a025c71f116a2dac58d807b0302240a01bc001004200141c382d106622fc417c823f00ce0bdc225808101661c5a015cb1b118e017a010c021007e0004002840900423c241c3810f009600ac063809700b600da015c71f116a2dac0154021800200147848331070e102401080a700aa012c39288b30126031c03c8036812701340a24021800200142048f0906620e1c087804b0e4a22d44598b6b16362c4c01581c5018e0fcc1d9803712020082015cb1b014a00ac03d8aed120501ee0f6807b144500ae0008005070e05345348bcd16ce0ecc04090df0bbe015a007c1af000100160028a51001d00160078dc7001e00fc007802b012e0014087802f0b3201062798c93004e07b2015c02b000a00bc007807502e2024c04c832509f217840069259138500ae002802f013a010402a802b00ed027613b8004813726ec19789a281330c944dc4097864a26ea04ac0e1000101e645a88b316362edc614807880f715bc0148a18800b003c0028a5080d70c9c0ab4005800a003c01fc32500890016000800f000a00fc6e38cdb021e05ec029c71f116a22cc58d8bb700c207b4027c11f140d00fe0008005001e0c6c6e38cdb038a012c01b91b107ee0dcc84083b3009e13ac60590de806f00040bd82b7057200dc0388053232e044a01bc1ef027100ae163807a800b003c66d8037012a003c6e3871f0126336c087817111662c4c53386cd01660c6c00280350055001600081c101d60bec1078005000201ac0e1839b007d02560078cdb1b8e0c9438f88b3162622ec5538833021e0254518913b14160a244618d2f098e082204ac8b31626223445e8877116a203c463887d021e2ecc04a8f0d077635a43518c710dd60b1c4b64095801e49e44f190df060a34c201bc71f11662edc01b8b6b019200a419788ee805717a44598b1300561d442d191f881270c944df4079800205ec0e28145024a03140fa407580020cc42a583ee80d7000429a85310cf210d40a4405380020cc406381c5056e0ae409f83f3002a068c0fe81250226039c5a6402194460304035401d889a17c400e401f8ade27da00ec0ff0039003e007800d005e00843928651116a007c1638ae2803f007c4f140358002196c0d586b103c21c5c04091af1f4d004e0a280a70186054c3678218801f00d40098053001d01865ad890280a71c8c4598b13015500fe0008ba721521c4c32f889d055214d433b8aca801f0004059872111662c4c007801314ce1b3436780210cb606ac35886b303c2071c38b808103823e9c12a91af037e10e2014c06d00e9004e07c8720801f003c045800f140a003c4fe800f0e4222d445d88b310fa231c5538b1317661b1c00989e1007e0d1c78589f680270004007872111662c4c32488bb154e02c446188b510fa1b1c5d988bd16da203c00980530052070435d803f088a0d1c3f3837d169216340b2815b02c227ec91c899f022e03ec03087070a7a092c1a881d7171501865db880f0c92217416681db0ede0d24346874f0a7d004e4f0800f801e010405380550c920b1c39088b511662a1442e400f801e29044f582c7077247344e0400f801e27cc324872112762722007c00f0c921c8445a88bb116621f458d88c7101e2a9c5898bb30d8e230c0588079224e01844f2400f8002003c0098721116a22cc43e8bb71766014c0bd85f310022672009c06d0e4622cc5b58b131e3e24043a7913b02da164c13c400f802607040f186490e4222d445d88b310fa231c4078aa716262ecc36380b1001e01e601f882906fa01e439f400f800248e44ce8f85176e29c44f182b508ea11347b1874f001e1fa202fc06d048208ac0c040138e4222d443e8bb31166)) (q (ReplayFast.packedGroup 6 0x36001800700060034366810303aa3384074844d044632ec533400d801a002c0598034801b002c32d81c10166024406e8435039a0324824400b8006021c0018ce10016003400180050be6033c2cc828501590036001800b001a040c06580bb09f21444074400d800a0024001800b015a338407e800d068201e402e8013019e028c42488c50d8a1b1c02f40138006001400480fd014202ec5fa800f973a00a2006c00319c2002c07e85e509f204aa005c0030016003c001800d019e02b4324813d0206088c278885d11121a4422680e8801b000c005800d001f007c003400d8006002c09e80cb017602b4324812701d1002e0048003000a02b467080fd0016003c0678793001a053460a807c801f002c00d800d8006001a005c00303aa03f40568ce10206088c0a08bc30256235c402876d203614f45c54009800603da002c0ef0007000c007808a800700340078005001600bc004807920f222d458d800301be03140c089f68007003c005800920f222d4463800d000600ba006c00f002a00240028079002e003438880d5017a037c29a85c50129003600b8005001a003c00a8013012a171406940178016003c00482388027001400a800b0012041c019802f00f2037c04c808d00a6004c07582350169004e017807906d20dac13180b5010a0062006c00d0015003e002800b0792031c05c805d002a002403c800d001e03c4061807b015234b404f87670882333c30e400f8016003400283c9018e02e401780150012003c0b481951a76005c00c80cd004a098c03f80a8801f017403c83f508820ae46a5809f00f602345ca400b803a022c004801d02ae002c035872511762a9c3ef80a7002a001402e8045033a088c0158011002601dc11482af0e8e02240318c5680170074045801d002a011405380210446002c2f981d080170014022822300ba002403c81c90156002c0f9800f00f5008600a80210009007600e80091b8d007600e8023005a009c011402d940a1c844598b1311762a9c45a88fb13fe461c328822f01620f041124023804600b2019c06700b6024a016c01d00922812011c01d002a001401189f6803b1c8445e8b6d11662edc5388009003a143c019802d1d8e00dc4e48a4704b6088c102803a806f1c8400e8033001222f45b6802d1d8e22cc58988bb154e22d401b8c9d0ca208bc4a580b10326089201bc8b3176e29c44e1822318ee077c3a7830a80670074013c005002a00440048721117a2db476388b5118e2c6c00283410b3213cc12081ed1dfa11bc2508096803b0054002872111662edc45d8aa710661f7c0198027005a0084665801d11662edc45d8aa7008d00860e080b30042035405e80410a6900ce0048721117a2db400a8ec7000a22cc5db8033144600dc50c804f00a100de5b5800500520042019c015000a008e0598022805b22ec55380091362042c4d54015801200540ab8037028a00b4006806b0e4a22cc5db8187005e13cc0cd8c2f007500b600a802d0115007e00f806f007100b600a803d002a029c004802d00d61c9445a88bb116620cc5898015006e00140a2805d007213cc02a864910ba0b2400481571636048c470869b03363d5c0c480bf088a00cc2b0859b084601b44828076807301e40a680af003d00b600a8037028a0154016804d116500de01c8015006e079c0c3800902ae066c035804509f20404111815d036e1c847c482c905961b4c459876f176e03fa01ec00902ae029c022819d154e22ec63c4039802a00dc01780a703760154004804500d637e201bc015001201ac01b800d014e055c3908039116500de006800500360184002401584ee005405240278012026c02c8a228037070403c805d016600840738fdf0035005600a803700121c7c01388b31346288c01ccbb7007100de002814d006e00f40218070806f00dc002803f01020534004805d00ae01f42ef8dc707661c8486f88b3139226c453882230615010e0378257016d00de5028037002b001400a804300c1007600489c91362007450a406180f207040c2814d012a02dc7ef8098802b0014015805d00f202cc6cf806118ae00548b580e500fe039c04780d11fbe019435a84cb2221018602e80c1078e038a015c3c504ba031a013c4f30b3200141a0871f16e2324c45a8275004e128401540438e3e22cc5db8009140a00e44cf4041846208b404e805b00d1008603c81c10e2d006e331815880130104004874d000a006c021825b001a0084528802f021e1c8445a88bb11662c6c5538bb700c215bc4dd912b143a088c81891a50ae21a44165876f033e17d46ef401b80120084528802f021e1c8c45a8b1b0036008406b890b137e10ec50540d7801200bc002800d004201e45288723116a210446385930e7e0dcc06b80eb025e2e8a036c06d030500060c5800081d7091400040e7844e0002070c1b90001037e133800081bb0a1c00040d792c6000206ac1a70001034e14f800081a30aec00040cd843e0002065c17b000103264608000818f18dc00040c383660002060c179000102f644e800081732d04000407f80fe000205bcc45000102ae5e28000815334fc00040a19e12000204ece39000102660848000812f01b43c840959f820002049cfc5000102463098000811f2474000408d81da000203eca69000101ee17e800080f30b44000406f871e) (ReplayFast.packedGroup 3 0x606d400180870006001c008805d001e01e4006800b005600140008c570dc206f437988130262190c02580d8800300ac32d805d00f21ac481680e10e8e020c1f283e109d211ec000400580060014004805d019e166427980790682338407e85e501462124462887100620904310815f012d0046001800d19c217cc081800f019e13cc0ea801101b603a2008c005000617cc2cc84f30db21b6c0748073089a215c42d894f10822a9c20e8f4f03b204d2007c003010e000c005800d19c213e4007800301d2040c03a85110175003e0018005001217cc27c80e901fa003c5fb400d8006001c00680110015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h51 h52 h54 h58 h59 h61 h64 h84 h91 h100 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z4099 u32 32),Z863,Z863⟩,(R u1 Z1649 1),Z2410⟩,⟨⟨(R u71 Z309 71),Z3780,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),Z1886,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R Z3916 u100 100),(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u27 Z1323 27),(R u57 Z2083 57),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z688 7),Z3999,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,Z2320,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3623,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z905 51),Z4121,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1698,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3824,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u54 (R u6 Z1924 6) 54),(R u54 Z2706 54)⟩,⟨⟨Z566,Z3938,Z566,Z566⟩,(R u27 Z1379 27),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4020 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2340,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3680,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z4152,Z1013,Z1013⟩,(R Z1745 u100 100),(R Z2485 u128 128)⟩,⟨⟨(R u65 Z412 65),Z3866,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1223 57),(R u7 Z1974 7),(R u54 Z2761 54)⟩,⟨⟨Z612,Z3957,Z612,Z612⟩,Z1428,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨Z778,(R Z4041 u84 84),Z778,Z778⟩,(R u27 Z1553 27),Z2363,Z3445⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1051 u69 69),(R Z1822 u52 52),(R u121 Z2531 121)⟩,⟨⟨Z453,Z3897,Z453,Z453⟩,Z1277,Z2022,(R u120 Z2835 120)⟩,⟨⟨(R u6 Z648 6),Z3979,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1465,Z2289,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z821 65),(R Z4077 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1618,(R u43 Z2383 43),Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,(R Z4104 u100 100),Z876,Z876⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨(R u71 Z313 71),Z3786,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),Z1895,(R u51 Z2610 51)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3922,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u27 Z1333 27),(R u121 Z2107 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z697 7),Z4005,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,(R Z2327 u125 125),Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z4135,(R (R (R Z948 u84 84) u91 91) u115 115),(R (R (R Z948 u84 84) u91 91) u115 115)⟩,Z1707,Z2463⟩,⟨⟨(R u1 Z379 1),Z3837,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2738⟩,⟨⟨Z577,Z3943,Z577,Z577⟩,Z1389,Z2158,Z3086⟩,⟨⟨Z735,Z4025,Z735,Z735⟩,Z1529,Z2345,Z3412⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,⟨(R Z1025 u5 5),Z4165,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u43 Z1751 43),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z425,Z3875,Z425,Z425⟩,(R u57 (R u27 Z1231 27) 57),Z1979,(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z619,Z3963,Z619,Z619⟩,Z1449,Z2261,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z787,(R Z4047 u84 84),Z787,Z787⟩,Z1564,Z2368,Z3472⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3746,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,Z1852,(R u54 Z2547 54)⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,(R Z1294 u58 58),(R u120 Z2045 120),Z2846⟩,⟨⟨(R u70 Z661 70),Z3983,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R Z2300 u61 61),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z830 65),Z4082,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1625,(R u43 Z2388 43),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u84 84),(R Z4110 u100 100),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u65 Z1673 65),(R Z2430 u107 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3792,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),Z1905,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z528,Z3926,Z528,Z528⟩,(R (R u27 Z1344 27) u59 59),Z2122,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z704 7),Z4011,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2331,Z3375⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z959,Z4140,Z959,Z959⟩,Z1724,Z2470⟩,⟨⟨Z391,Z3854,Z391,Z391⟩,(R (R Z1187 u32 32) u56 56),(R Z1952 u118 118),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z583,Z3947,Z583,Z583⟩,Z1413,(R Z2166 u122 122),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z760 u32 32),Z4031,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1533,Z2353,Z3420⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3713,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1034,(R u51 (R u43 Z1763 43) 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z434,Z3880,Z434,Z434⟩,(R u121 Z1249 121),(R u71 Z1994 71),(R u51 Z2818 51)⟩,⟨⟨(R Z628 u69 69),Z3969,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),(R (R Z2270 u100 100) u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4052,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,Z2374,Z3486⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3758,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u54 (R u6 Z1073 6) 54),(R Z1874 u5 5),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z469,(R Z3906 u84 84),Z469,Z469⟩,Z1306,(R u57 (R u43 Z2067 43) 57),(R u120 Z2892 120)⟩,⟨⟨(R u70 Z670 70),(R Z3989 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2304,Z3320⟩,⟨⟨Z840,Z4088,Z840,Z840⟩,(R Z1635 u128 128),(R u43 Z2393 43),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4115,Z898,Z898⟩,Z1687,Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3817,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R (R (R Z2697 u84 84) u100 100) u115 115)⟩,⟨⟨(R Z551 u44 44),Z3934,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2138 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z720 71),(R Z4015 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2335,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u52 52),Z4146,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1741 u100 100),Z2479⟩,⟨⟨(R u65 Z405 65),Z3861,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1204 120),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨(R Z601 u5 5),(R Z3953 u32 32),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1422 u84 84) u91 91),(R u43 Z2181 43),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z771,(R (R Z4036 u84 84) u100 100),Z771,Z771⟩,(R u27 Z1547 27),Z2359,Z3437⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3719,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,Z1803,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3884,Z443,Z443⟩,(R u121 Z1261 121),(R u71 Z2004 71),(R u51 Z2823 51)⟩,⟨⟨(R u6 Z641 6),Z3975,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,(R (R Z2274 u100 100) u107 107),Z3254⟩,⟨⟨(R u1 Z806 1),Z4058,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1585 u91 91),Z2379,Z3508⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),Z1880,Z2583⟩,⟨⟨(R u27 Z477 27),Z3912,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1318 u122 122),(R u57 (R u43 Z2076 43) 57),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨(R u70 Z677 70),Z3993,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2311,Z3328⟩,⟨⟨Z854,(R Z4093 u32 32),Z854,Z854⟩,(R Z1639 u128 128),Z2398,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,(R Z4100 u32 32),Z866,Z866⟩,(R u1 Z1650 1),Z2411⟩,⟨⟨(R u71 Z310 71),Z3782,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1105 u118 118),Z1889,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3917,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u27 Z1325 27),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z691 7),Z4000,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1502 u32 32),(R Z2323 u125 125),Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3629,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4122,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1701,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3830,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u54 (R u6 Z1925 6) 54),(R u54 Z2707 54)⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,(R u27 Z1383 27),Z2144,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2341,Z3390⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z1017,Z4159,Z1017,Z1017⟩,Z1746,(R Z2486 u128 128)⟩,⟨⟨Z417,Z3868,Z417,Z417⟩,(R u57 Z1225 57),(R u7 Z1976 7),(R u54 Z2762 54)⟩,⟨⟨Z613,Z3958,Z613,Z613⟩,Z1431,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨Z781,(R Z4043 u84 84),Z781,Z781⟩,(R Z1558 u32 32),Z2365,Z3446⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R (R Z1823 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z454,Z3898,Z454,Z454⟩,(R Z1291 u58 58),(R Z2034 u56 56),(R u120 Z2836 120)⟩,⟨⟨(R u6 Z650 6),Z3980,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,Z2294,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z824 65),(R Z4078 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1619,Z2384,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,(R Z4105 u100 100),Z878,Z878⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3787,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),(R Z1900 u69 69),(R u51 Z2613 51)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3923,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u27 Z1334 27),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z700 7),Z4006,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1510,(R Z2328 u125 125),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),Z4137,(R (R (R Z949 u84 84) u91 91) u115 115),(R (R (R Z949 u84 84) u91 91) u115 115)⟩,Z1710,Z2465⟩,⟨⟨(R u1 Z382 1),Z3839,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1156 71),(R u70 Z1944 70),Z2739⟩,⟨⟨Z578,Z3944,Z578,Z578⟩,Z1390,Z2161,Z3087⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,Z1530,Z2346,Z3413⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3708,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1027 u5 5),Z4166,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1752 51),(R u57 Z2493 57)⟩,⟨⟨Z427,Z3876,Z427,Z427⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1988 71),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,(R Z1450 u61 61),Z2262,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩,⟨⟨Z789,Z4049,Z789,Z789⟩,Z1569,Z2369,Z3477⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3749,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1063 6),Z1860,(R u54 Z2548 54)⟩,⟨⟨Z463,Z3903,Z463,Z463⟩,(R Z1295 u58 58),(R u120 Z2051 120),Z2847⟩,⟨⟨(R u70 Z664 70),Z3984,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),(R Z2301 u61 61),Z3317⟩,⟨⟨(R u65 Z832 65),Z4083,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1627,(R u43 Z2389 43),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z894 u84 84),(R Z4111 u100 100),(R Z894 u84 84),(R Z894 u84 84)⟩,(R u65 Z1676 65),(R Z2431 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3803,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u6 Z1909 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z529,Z3929,Z529,Z529⟩,(R (R u27 Z1345 27) u59 59),Z2124,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z706 7),Z4012,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2332,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z965,Z4142,Z965,Z965⟩,Z1725,Z2472⟩,⟨⟨(R u65 Z396 65),Z3858,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1191,Z1958,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z590,Z3948,Z590,Z590⟩,Z1414,(R Z2167 u122 122),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R Z763 u32 32),(R Z4032 u84 84),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1534,Z2356,Z3432⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3715,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1035,(R (R (R Z1796 u100 100) u107 107) u115 115),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z437,Z3881,Z437,Z437⟩,(R u121 Z1251 121),(R u71 Z1999 71),(R u51 Z2819 51)⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,(R Z1454 u61 61),(R (R Z2271 u100 100) u107 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4054,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1581 u91 91),Z2376,Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3759,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u54 (R u6 Z1076 6) 54),(R Z1875 u5 5),Z2570⟩,⟨⟨Z472,Z3907,Z472,Z472⟩,Z1307,(R u57 Z2070 57),(R u120 Z2895 120)⟩,⟨⟨(R u70 Z673 70),(R Z3990 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2306,Z3321⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,(R Z1636 u128 128),(R u43 Z2394 43),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z4116,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1693,Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3818,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u6 Z1920 6),Z2700⟩,⟨⟨(R Z552 u44 44),Z3935,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,(R (R Z2140 u44 44) u58 58),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2336,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u52 52),Z4148,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1742 u100 100),(R Z2482 u128 128)⟩,⟨⟨(R u65 Z408 65),Z3862,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1210 u84 84),(R u7 Z1968 7),(R u54 Z2758 54)⟩,⟨⟨(R Z602 u5 5),(R Z3954 u32 32),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1423 u84 84) u91 91),(R u43 Z2183 43),Z3158⟩,⟨⟨Z772,(R Z4037 u84 84),Z772,Z772⟩,Z1549,Z2360,Z3439⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3721,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1043,Z1806,(R u121 Z2519 121)⟩,⟨⟨Z446,Z3885,Z446,Z446⟩,(R Z1263 u91 91),Z2005,(R u51 Z2824 51)⟩,⟨⟨(R u6 Z642 6),Z3976,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1459,Z2276,Z3255⟩,⟨⟨(R u1 Z809 1),Z4060,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1586 u91 91),Z2380,Z3509⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3775,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),Z1881,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u43 Z478 43),(R Z3913 u32 32),(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1319 u122 122),(R u57 (R u43 Z2078 43) 57),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨(R u70 Z679 70),Z3994,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2313,Z3331⟩,⟨⟨Z856,(R Z4094 u32 32),Z856,Z856⟩,Z1640,(R u43 Z2399 43),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,(R Z4101 u32 32),Z868,Z868⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨(R u71 Z311 71),Z3783,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1890,(R u51 Z2606 51)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3918,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u27 Z1328 27),(R u121 Z2098 121),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z694 7),Z4001,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1505 u32 32),(R Z2325 u125 125),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3632,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4132,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1704,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3833,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R u54 Z2710 54)⟩,⟨⟨Z574,Z3941,Z574,Z574⟩,(R u27 Z1384 27),Z2154,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2342,Z3408⟩⟩,⟨⟨⟨Z162,Z3690,Z162,Z162⟩,⟨Z1019,Z4160,Z1019,Z1019⟩,(R u43 Z1748 43),(R Z2487 u128 128)⟩,⟨⟨Z421,Z3873,Z421,Z421⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R u54 Z2770 54)⟩,⟨⟨Z616,Z3961,Z616,Z616⟩,Z1434,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z784,(R Z4045 u84 84),Z784,Z784⟩,Z1562,Z2366,Z3469⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1054 u69 69),(R (R Z1824 u44 44) u52 52),(R Z2537 u115 115)⟩,⟨⟨Z457,Z3900,Z457,Z457⟩,(R Z1292 u58 58),(R Z2035 u56 56),(R u120 Z2840 120)⟩,⟨⟨(R u6 Z651 6),(R Z3981 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,(R Z2297 u61 61),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z826 65),Z4079,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1621,Z2385,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,(R Z4106 u100 100),Z880,Z880⟩,Z1661,Z2424⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,(R u7 Z1120 7),(R Z1901 u69 69),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3924,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u27 Z1336 27),(R Z2112 u107 107),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z701 7),Z4009,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1511,Z2329,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z953,Z4138,Z953,Z953⟩,Z1715,Z2466⟩,⟨⟨(R u1 Z383 1),Z3840,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R u70 Z1946 70),Z2742⟩,⟨⟨Z579,(R Z3945 u84 84),Z579,Z579⟩,Z1391,(R Z2164 u122 122),Z3088⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,Z1531,Z2348,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3710,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),Z4167,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u51 (R u43 Z1754 43) 51),(R u57 Z2496 57)⟩,⟨⟨Z431,Z3878,Z431,Z431⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2806⟩,⟨⟨Z625,Z3965,Z625,Z625⟩,(R Z1451 u61 61),Z2265,Z3211⟩,⟨⟨Z791,(R Z4050 u32 32),Z791,Z791⟩,Z1570,Z2371,Z3479⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u54 (R u6 Z1067 6) 54),Z1866,Z2551⟩,⟨⟨Z466,Z3904,Z466,Z466⟩,Z1297,(R Z2059 u100 100),(R Z2858 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3987,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z3318⟩,⟨⟨(R u65 Z835 65),Z4085,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1630,Z2390,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3599,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u84 84),(R Z4112 u100 100),(R Z895 u84 84),(R Z895 u84 84)⟩,(R u65 Z1684 65),(R Z2433 u107 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3811,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u6 Z1912 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z532,Z3930,Z532,Z532⟩,(R (R u27 Z1346 27) u59 59),Z2126,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z714 71),Z4013,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2333,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z4144,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1727,Z2474⟩,⟨⟨(R u65 Z399 65),Z3859,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1193 120),(R u7 Z1962 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z596,Z3951,Z596,Z596⟩,Z1417,(R Z2168 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z768,(R Z4034 u84 84),Z768,Z768⟩,(R u27 Z1545 27),Z2357,Z3433⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3716,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,(R (R (R Z1797 u100 100) u107 107) u115 115),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,(R u121 Z1252 121),(R u71 Z2000 71),Z2820⟩,⟨⟨(R u6 Z635 6),Z3973,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1455,(R Z2272 u107 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1582 u91 91),Z2377,Z3491⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3760,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u54 (R u6 Z1077 6) 54),(R Z1876 u5 5),Z2571⟩,⟨⟨Z473,Z3908,Z473,Z473⟩,Z1312,(R u57 Z2072 57),(R u120 Z2904 120)⟩,⟨⟨(R u70 Z674 70),(R Z3991 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2307,Z3323⟩,⟨⟨Z847,(R (R Z4090 u32 32) u100 100),Z847,Z847⟩,(R Z1637 u128 128),(R u43 Z2395 43),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z902 51),Z4118,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1695,Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3821,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u54 (R u6 Z1921 6) 54),(R u54 Z2703 54)⟩,⟨⟨(R Z553 u44 44),Z3936,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1377 27),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,Z2337,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),Z4150,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1743 u100 100),Z2483⟩,⟨⟨(R u65 Z409 65),Z3863,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1216,(R u7 Z1971 7),(R u54 Z2759 54)⟩,⟨⟨Z609,(R Z3955 u100 100),Z609,Z609⟩,(R (R Z1425 u84 84) u91 91),(R u43 Z2185 43),(R u54 Z3178 54)⟩,⟨⟨Z775,(R Z4039 u84 84),Z775,Z775⟩,Z1550,Z2361,Z3441⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3722,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1045,(R (R Z1820 u44 44) u52 52),(R u121 Z2522 121)⟩,⟨⟨Z450,Z3886,Z450,Z450⟩,Z1269,Z2011,(R Z2830 u56 56)⟩,⟨⟨(R u6 Z644 6),Z3977,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,Z2280,Z3256⟩,⟨⟨(R u1 Z811 1),Z4061,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1614,Z2381,Z3510⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3776,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),Z1883,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u27 Z480 27),(R Z3914 u32 32),(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1320 u122 122),(R u57 (R u43 Z2080 43) 57),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,Z1491,Z2315,Z3333⟩,⟨⟨Z858,(R Z4095 u32 32),Z858,Z858⟩,(R u1 Z1644 1),(R u43 Z2401 43),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z870,(R Z4102 u100 100),Z870,Z870⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨(R u71 Z312 71),Z3784,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),Z1892,(R u51 Z2607 51)⟩,⟨⟨Z501,Z3921,Z501,Z501⟩,(R u27 Z1330 27),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z695 7),Z4002,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1508,(R Z2326 u125 125),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3633,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4133,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1705,Z2462⟩,⟨⟨(R u1 Z377 1),Z3835,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨Z575,Z3942,Z575,Z575⟩,(R u27 Z1385 27),Z2156,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4024,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1528,Z2343,Z3410⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,⟨Z1022,Z4161,Z1022,Z1022⟩,(R u51 Z1749 51),Z2488⟩,⟨⟨Z424,Z3874,Z424,Z424⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1978 7),(R u54 Z2771 54)⟩,⟨⟨Z618,Z3962,Z618,Z618⟩,Z1440,(R (R u43 Z2196 43) u59 59),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨⟨Z786,(R Z4046 u84 84),Z786,Z786⟩,Z1563,Z2367,Z3470⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1056 u69 69),(R (R Z1825 u44 44) u52 52),Z2541⟩,⟨⟨Z459,Z3901,Z459,Z459⟩,(R Z1293 u58 58),(R u120 Z2040 120),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z653 6),(R Z3982 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1471,(R Z2299 u61 61),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z828 65),Z4081,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1624,(R u43 Z2387 43),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,(R Z4108 u100 100),Z889,Z889⟩,(R u65 Z1670 65),(R Z2429 u107 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3791,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),(R Z1904 u69 69),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,(R u27 Z1339 27),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z703 7),Z4010,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2330,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,Z4139,Z954,Z954⟩,Z1716,Z2468⟩,⟨⟨(R u1 Z386 1),Z3841,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R u70 Z1949 70),Z2745⟩,⟨⟨Z580,(R Z3946 u84 84),Z580,Z580⟩,Z1395,Z2165,Z3098⟩,⟨⟨Z752,Z4030,Z752,Z752⟩,Z1532,Z2351,Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3712,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1032,(R u51 (R u43 Z1760 43) 51),(R u57 Z2497 57)⟩,⟨⟨Z433,Z3879,Z433,Z433⟩,(R u57 Z1235 57),(R u71 Z1993 71),(R u51 Z2817 51)⟩,⟨⟨(R Z627 u69 69),Z3966,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),Z2268,Z3231⟩,⟨⟨Z792,(R Z4051 u100 100),Z792,Z792⟩,Z1575,Z2372,Z3483⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3757,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1071 6),Z1869,(R u54 Z2560 54)⟩,⟨⟨Z468,(R Z3905 u84 84),Z468,Z468⟩,Z1301,Z2064,(R u120 Z2891 120)⟩,⟨⟨(R u70 Z668 70),Z3988,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2303,Z3319⟩,⟨⟨(R u65 Z837 65),Z4087,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1634,Z2392,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u84 84),Z4114,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u65 Z1685 65),(R Z2434 u107 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3816,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u54 (R u6 Z1915 6) 54),(R u120 Z2684 120)⟩,⟨⟨(R Z550 u44 44),Z3933,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u27 Z1347 27) u59 59),Z2135,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4014,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,Z2334,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u52 52),Z4145,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1736,Z2476⟩,⟨⟨(R u65 Z403 65),Z3860,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1198 120),(R u7 Z1965 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,Z1420,(R Z2169 u122 122),(R Z3102 u122 122)⟩,⟨⟨Z769,(R (R Z4035 u32 32) u84 84),Z769,Z769⟩,(R u27 Z1546 27),Z2358,Z3434⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3718,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1039,Z1800,(R u57 Z2505 57)⟩,⟨⟨Z442,Z3883,Z442,Z442⟩,(R u121 Z1260 121),(R u71 Z2003 71),Z2821⟩,⟨⟨(R u6 Z638 6),Z3974,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R (R Z2273 u100 100) u107 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u91 91),Z2378,Z3495⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),Z1879,Z2577⟩,⟨⟨Z474,Z3911,Z474,Z474⟩,(R Z1317 u122 122),(R u57 Z2074 57),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨(R u70 Z676 70),(R Z3992 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2309,Z3327⟩,⟨⟨Z849,(R Z4091 u32 32),Z849,Z849⟩,(R Z1638 u128 128),Z2396,Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u27 Z903 27),Z4120,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1696,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z368,Z3823,Z368,Z368⟩,(R u71 Z1144 71),(R u6 Z1923 6),(R u54 Z2704 54)⟩,⟨⟨Z563,Z3937,Z563,Z563⟩,(R u27 Z1378 27),(R Z2142 u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4019 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2339,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4151,Z1004,Z1004⟩,Z1744,(R Z2484 u128 128)⟩,⟨⟨(R u65 Z411 65),Z3864,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1973 7),(R u54 Z2760 54)⟩,⟨⟨Z610,(R Z3956 u100 100),Z610,Z610⟩,(R (R Z1426 u84 84) u91 91),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z777,(R Z4040 u84 84),Z777,Z777⟩,(R u27 Z1552 27),Z2362,Z3443⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3724,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1048,(R Z1821 u44 44),(R u121 Z2523 121)⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,Z1275,Z2016,(R u120 Z2834 120)⟩,⟨⟨(R u6 Z647 6),Z3978,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,Z2283,Z3257⟩,⟨⟨Z814,Z4062,Z814,Z814⟩,Z1616,Z2382,Z3512⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3778,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),Z1884,(R Z2591 u122 122)⟩,⟨⟨(R u43 Z481 43),(R Z3915 u100 100),(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1321 u122 122),(R u57 Z2081 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,Z1499,Z2317,Z3335⟩,⟨⟨Z860,(R Z4097 u32 32),Z860,Z860⟩,(R u1 Z1647 1),Z2406,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
