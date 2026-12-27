import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2170212 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 128657088397396) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 12839352759550854397980)) (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 8338874188302428700867) (lf 7584194605)) (node (node (lf 3691241495) (lf 1089553) (lf 3691241495) (lf 3691241495)) (lf 3691405331) (lf 129207314768067) (lf 679987)) (node (node (lf 10805813397) (lf 14227767313) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 6107586627) (lf 2105593))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (lf 100616656707747) (lf 17114325175) (lf 23623073824)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 954875284611965060) (lf 7584210991)) (node (node (lf 88520954929301) (lf 14630469637) (lf 88520954929301) (lf 88520954929301)) (lf 29140480991253) (lf 13758980293) (lf 25233924152)) (node (node (lf 12819112095) (lf 109961363914776) (lf 12819112095) (lf 12819112095)) (lf 16711622837) (lf 119311307530389) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402149) (lf 12819243169) (lf 196819963920422)) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 1477220814650114056) (lf 140203773485231)) (node (node (lf 32437539397651) (lf 11275395112) (lf 32437539397651) (lf 32437539397651)) (lf 6936804533563976614036) (lf 7449731143) (lf 1153058409375531192)) (node (node (lf 725166411895472272) (lf 139649252048936) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559979) (lf 136903762026697) (lf 3326223))) (node (node (node (lf 1417349) (lf 3342667) (lf 1417349) (lf 1417349)) (lf 58827831894059) (lf 1153024871049330848) (lf 131407546245291)) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 8560262142083443753096) (lf 132507192107241)) (node (node (lf 981886983818403986) (lf 16643981319) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 7583965261) (lf 141304358887647)) (node (node (lf 12013887651) (lf 136351656640566) (lf 12013887651) (lf 12013887651)) (lf 12685107381) (lf 121510733373595) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 1597573) (lf 1597573)) (node (lf 810742502202318980) (lf 128657491050586) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216705583) (lf 14832853197)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (lf 7315267629) (lf 5167947843) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 11274616837) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 1679437) (lf 2023603)) (node (node (lf 14832345237) (lf 15704342545) (lf 14832345237) (lf 14832345237)) (lf 12416639157) (lf 14295916691) (lf 3187075))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (lf 819750800968704134) (lf 140200551866543) (lf 15772442819)) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 5302198343) (lf 7449960527)) (node (node (lf 101715631349909) (lf 16107044869) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782356) (lf 14832771277) (lf 136905775456473)) (node (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (lf 12416524441) (lf 990910679573217476) (lf 3227913))) (node (node (node (lf 6198790635083801870468) (lf 3227973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289445) (lf 17248526521) (lf 136905372803273)) (node (node (lf 46731190542357) (lf 3506545) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 128107132035271) (lf 1144046262788145326)) (node (node (lf 10404224882845128286226) (lf 12214919222) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 16040730831) (lf 17181802716)) (node (node (lf 3422855203) (lf 116560312827956) (lf 3422855203) (lf 3422855203)) (lf 105015911276699) (lf 136354006204616) (lf 3195157))) (node (node (node (lf 1679533) (lf 3375445) (lf 1679533) (lf 1679533)) (lf 129204361732267) (lf 5570601027) (lf 131407411962059)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686383) (lf 58829979607107) (lf 141303419347177)) (node (node (lf 1946378261) (lf 10200743953) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651925158) (lf 132505178595529) (lf 1153061708850118878)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 999920078253867162) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 131957099724906) (lf 2751782947) (lf 2751782947)) (lf 11732412989545260630046) (lf 995415378645057692)) (node (node (lf 1319057) (lf 3473761) (lf 1319057) (lf 1319057)) (lf 90673421238059478307651620) (lf 5704884293) (lf 16175177901)) (node (node (lf 1253401) (lf 12214255621) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 7315497035) (lf 135255098540210)) (node (node (lf 2214846491) (lf 16643981329) (lf 2214846491) (lf 2214846491)) (lf 12416639145) (lf 1744981) (lf 3260675))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 9371806279240076607646) (lf 23891640388)) (node (node (lf 14161191059) (lf 3391851) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 647239) (lf 8523735119)) (node (node (lf 119307817394313) (lf 17046683653) (lf 119307817394313) (lf 119307817394313)) (lf 103916265447603) (lf 15906611405) (lf 141303956185273)) (node (node (lf 8191210140627843104918) (lf 100066832859176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150418326558640242840) (lf 990910679573102740) (lf 3260685))) (node (node (node (lf 368669) (lf 3408201) (lf 368669) (lf 368669)) (lf 8560118009301034123428) (lf 17248493745) (lf 136355549880520)) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 128106595131529) (lf 62129856946225)) (node (node (lf 102814874558611) (lf 14227767303) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930775) (lf 16040714439) (lf 140753327849660)) (node (node (lf 10699336765825203077155) (lf 136351522422836) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 855787295844155546) (lf 1794139) (lf 3277079))) (node (node (node (lf 1302673) (lf 3490133) (lf 1302673) (lf 1302673)) (lf 129204361715875) (lf 13624713411) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 113813212455107) (lf 141303419314353)) (node (node (lf 6241394717) (lf 12080021521) (lf 6241394717) (lf 6241394717)) (lf 9076653868811560468630) (lf 1728595) (lf 1148553160883421374)) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 12685107357) (lf 1810525) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 139654083887216) (lf 3154436131) (lf 3154436131)) (lf 12819325087) (lf 122610177917086)) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 117111747322053) (lf 69826572574827)) (node (node (lf 10330428900450345598996) (lf 13422362629) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 6863008549520194945170) (lf 6241755205) (lf 139654621749430)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 1531274456545771540) (lf 3416479))) (node (node (node (lf 1368199) (lf 3309885) (lf 1368199) (lf 1368199)) (lf 10920724715757726105608) (lf 17248542909) (lf 195720318058532)) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (lf 91277957943850287122169894) (lf 1646665) (lf 132507192090799)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 5436465223) (lf 1153058410315186360)) (node (node (lf 2214830105) (lf 119858042454056) (lf 2214830105) (lf 2214830105)) (lf 34638576115739) (lf 22951903254) (lf 3211535))) (node (node (node (lf 1286289) (lf 3195211) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 1153025970829459632) (lf 61030211084363)) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 7969930299079227113608) (lf 1657386792662171696)) (node (node (lf 120409073868947) (lf 15704342535) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947542) (lf 5436465225) (lf 25636626494)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 122610379350227) (lf 3195163))) (node (node (node (lf 1433735) (lf 3473751) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 14161600707) (lf 7584194667)) (node (node (lf 2080579607) (lf 1105925) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 129207314784459) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 12482723857) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 5704933395) (lf 141304358969585)) (node (node (lf 88253503491431971867082756) (lf 131954818023496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1548461) (lf 51133398294605) (lf 3457321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 774711505958748292) (lf 131955623329876) (lf 774711505958748292) (lf 774711505958748292)) (lf 34638576148527) (lf 121510733455565)) (node (node (lf 927837191354318982) (lf 3440987) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 1613893) (lf 13429734148749316948012)) (node (node (lf 84022336846697872777953286) (lf 1187973) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 981897982156300482) (lf 24830951474)) (node (node (lf 12684894365) (lf 14228267092) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 6107586579) (lf 2105585))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (lf 100617059377319) (lf 17114325167) (lf 193520221159456)) (node (node (lf 3422740499) (lf 3359079) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 1630279) (lf 69826572574799)) (node (node (lf 119307280507029) (lf 14630821978) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286629) (lf 14832738507) (lf 25233924152)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 117112149942421) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 3490115) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289447) (lf 17248542897) (lf 24025546790)) (node (node (lf 46731190509587) (lf 3441009) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 1477224663142154248) (lf 1144046262788374734)) (node (node (lf 50031738724379) (lf 12080021511) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 14027448523) (lf 17248919773)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 119311307448473) (lf 3391763))) (node (node (node (lf 1679493) (lf 3178833) (lf 1679493) (lf 1679493)) (lf 58827831861283) (lf 1597507) (lf 130307900334283)) (node (node (lf 117108525703317) (lf 3506553) (lf 117108525703317) (lf 117108525703317)) (lf 11879702701) (lf 1663051) (lf 132507192107185)) (node (node (lf 981886983952621714) (lf 16644104312) (lf 981886983952621714) (lf 981886983952621714)) (lf 135802505322647) (lf 7583965257) (lf 141304358756543)) (node (node (lf 15235113123) (lf 139650191573046) (lf 15235113123) (lf 15235113123)) (lf 12685107373) (lf 122610245066955) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 14832853149)) (node (node (lf 401425) (lf 3375457) (lf 401425) (lf 401425)) (lf 4094009381) (lf 5704818755) (lf 15906726093)) (node (node (lf 711652314142883974) (lf 11275378728) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170915) (lf 5436448843) (lf 1859795)) (node (node (lf 14832607389) (lf 15704662122) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 14698569923) (lf 3195139))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (lf 819750800901554310) (lf 140200551866527) (lf 15772442787)) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 5302198343) (lf 7449960495)) (node (node (lf 119307817394325) (lf 16107217008) (lf 119307817394325) (lf 119307817394325)) (lf 11363446580124630417428) (lf 15906513101) (lf 136905775456441)) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (lf 16711622825) (lf 990910679573217428) (lf 3178765))) (node (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160357) (lf 12685025441) (lf 136905372803241)) (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 128107668906183) (lf 1144045712696787118)) (node (node (lf 10404368998033204142098) (lf 12482723847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14966972619) (lf 17181802684)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 119311240331416) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 3391829) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204227498147) (lf 5033746499) (lf 129207851638955)) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 12175256455500821782594) (lf 132507057856689)) (node (node (lf 6241361947) (lf 10201735192) (lf 6241361947) (lf 6241361947)) (lf 9076653869361651925142) (lf 132505178579145) (lf 1153061708850118846)) (node (node (lf 2751766563) (lf 128655343566906) (lf 2751766563) (lf 2751766563)) (lf 103916399665309) (lf 999920078253801626) (lf 3195173)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 136355146301546) (lf 30239724216359) (lf 30239724216359)) (lf 11732696719070832476190) (lf 140202699612367)) (node (node (lf 1450129) (lf 3490145) (lf 1450129) (lf 1450129)) (lf 11879686315) (lf 97926090784102505085681668) (lf 1080994218401956012)) (node (node (lf 18143619768341) (lf 12214902838) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 5436448837) (lf 17114800375)) (node (node (lf 2214846487) (lf 16644186232) (lf 2214846487) (lf 2214846487)) (lf 12416639129) (lf 46734814781461) (lf 3318163))) (node (node (node (lf 581639) (lf 3522875) (lf 581639) (lf 581639)) (lf 31339370061863) (lf 12819341497) (lf 23891640356)) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 113812943986883) (lf 8523735087)) (node (node (lf 6789122479188201341064) (lf 17046741118) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740197) (lf 8707854109071898132676) (lf 141303956054201)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 5570617367) (lf 3293453))) (node (node (node (lf 630813) (lf 3457353) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 17248493729) (lf 136355549880488)) (node (node (lf 83418980840616371454885892) (lf 3506547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 26941189365801) (lf 128107668971721) (lf 62129856716849)) (node (node (lf 120409073885339) (lf 14228185172) (lf 120409073885339) (lf 120409073885339)) (lf 31339772698647) (lf 16040845519) (lf 2089087)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 1558296054712647754) (lf 3375385))) (node (node (node (lf 1433745) (lf 3359063) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 14161584323) (lf 1062978719843958954)) (node (node (lf 30238247673875) (lf 3473791) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 129206509478091) (lf 132506789224625)) (node (node (lf 4093878293) (lf 12080783412) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 696403) (lf 17249067257)) (node (node (lf 3020234789) (lf 116561655005256) (lf 3020234789) (lf 3020234789)) (lf 12685058221) (lf 6241869909) (lf 3375401)))) (node (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 3691307043) (lf 139654620758136) (lf 3691307043) (lf 3691307043)) (lf 17114325179) (lf 139652943790238)) (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 918844288368394372) (lf 62129856929871)) (node (node (lf 10330428896601853558792) (lf 13422862408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1482805) (lf 7315497029) (lf 2039929)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 1531270608053633044) (lf 3449251))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (lf 10920724719606218145800) (lf 12819308721) (lf 7449665575)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 44535120453701) (lf 140203907735759)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 7449747535) (lf 1153058410315055288)) (node (node (lf 10625473221738958618640) (lf 128654135607336) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 32439015923739) (lf 188021991850006) (lf 3244303))) (node (node (node (lf 1417361) (lf 3244363) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 1153025970829459616) (lf 1630363545496281162)) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 8560226109437932765320) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 15704580202) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437233557518980268054) (lf 62127843434569) (lf 210015244632126)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 122610379350219) (lf 3244315))) (node (node (node (lf 1695879) (lf 3490135) (lf 1695879) (lf 1695879)) (lf 1053944579064422562) (lf 15235342531) (lf 7315742797)) (node (node (lf 3691192343) (lf 1089543) (lf 3691192343) (lf 3691192343)) (lf 3557187603) (lf 120410416439491) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 745555) (lf 17249067257)) (node (node (lf 95119098552483) (lf 136352864600136) (lf 95119098552483) (lf 95119098552483)) (lf 1548445) (lf 51133398294557) (lf 3506473))))) (node (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 136353669906516) (lf 810740302977712260) (lf 810740302977712260)) (lf 34638576148511) (lf 14832853205)) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 4899512387) (lf 16175177963)) (node (node (lf 87421443301523) (lf 10200743941) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 1053955576194228418) (lf 2023651)) (node (node (lf 14832378013) (lf 14630469649) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14698586323) (lf 17249018097))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (lf 100617059360931) (lf 17114325151) (lf 23622975520)) (node (node (lf 5570224147) (lf 3408231) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 4899528771) (lf 69826572574767)) (node (node (lf 119307817394327) (lf 15704342533) (lf 119307817394327) (lf 119307817394327)) (lf 31339638464533) (lf 15906480331) (lf 25233924152)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 121510599237781) (lf 3178761))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160359) (lf 17248542881) (lf 196819963920422)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 1477224663142137864) (lf 1144046262788374702)) (node (node (lf 50031738740763) (lf 12080701492) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14027448519) (lf 17248788669)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 136903762026649) (lf 3522835))) (node (node (node (lf 1417373) (lf 3260753) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 4765294659) (lf 130307900334251)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 58829979623499) (lf 141303419363561)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 135801968320663) (lf 101553901283135817486237712) (lf 140204310257855)) (node (node (lf 8338730055520019054755) (lf 109963645616186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107357) (lf 999920078253867210) (lf 3326241)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 25841275035683) (lf 136354072559706) (lf 25841275035683) (lf 25841275035683)) (lf 69823216672815) (lf 14832804045)) (node (node (lf 663569) (lf 3408225) (lf 663569) (lf 663569)) (lf 7315234853) (lf 5167980613) (lf 15906726061)) (node (node (lf 819742003801809030) (lf 12080021509) (lf 819742003801809030) (lf 819742003801809030)) (lf 12148170899) (lf 5167996997) (lf 1859763)) (node (node (lf 8117414157133615939732) (lf 16107044881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 14698569875) (lf 3219847))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (lf 1384489) (lf 140200551833775) (lf 128658095751330)) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 598087) (lf 69826438324303)) (node (node (lf 119307280490633) (lf 16643981317) (lf 119307280490633) (lf 119307280490633)) (lf 11363464594523139899412) (lf 14832738501) (lf 136905775325369)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 16711622809) (lf 972894631594852500) (lf 3195149))) (node (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289417) (lf 17248526513) (lf 132506789159081)) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 128107132035269) (lf 1974385)) (node (node (lf 10404369013426501156891) (lf 12483354682) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 16040714443) (lf 17181671612)) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (lf 855787295844221098) (lf 136354006204568) (lf 3162391))) (node (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 11880072519325024026691) (lf 1071986469458690250)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686381) (lf 12175328513094859710530) (lf 141303419347153)) (node (node (lf 2214830101) (lf 11274616849) (lf 2214830101) (lf 2214830101)) (lf 9076626847213796245654) (lf 941365585509941392) (lf 1153061708849987774)) (node (node (lf 3020202019) (lf 131953878499386) (lf 3020202019) (lf 3020202019)) (lf 12685107381) (lf 990912328639266970) (lf 3227941)))) (node (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 139653681234026) (lf 3154452519) (lf 3154452519)) (lf 12819325111) (lf 140202699612319)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (lf 11611234469) (lf 112713432342723) (lf 1957999)) (node (node (lf 13745439023113) (lf 12482723845) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 6241787981) (lf 16712130743)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 16711622839) (lf 51132995510293) (lf 3326211))) (node (node (node (lf 1122439) (lf 3178813) (lf 1122439) (lf 1122439)) (lf 31338833158153) (lf 12819341489) (lf 23891312676)) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 109964519030918) (lf 140203907735787)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995749) (lf 1695823) (lf 136904835801273)) (node (node (lf 2214846493) (lf 109962437656616) (lf 2214846493) (lf 2214846493)) (lf 34638710399003) (lf 22951903302) (lf 3326221))) (node (node (node (lf 630829) (lf 3490121) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 17248428193) (lf 131957033337000)) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688749) (lf 128107668906121) (lf 62129722499121)) (node (node (lf 102815008776339) (lf 14630469639) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680279) (lf 8781650092566125297862) (lf 25636626542)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 1558296054712647706) (lf 3424537))) (node (node (node (lf 1695889) (lf 3408215) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 15235326147) (lf 1071985919098699946)) (node (node (lf 1677910035) (lf 3506559) (lf 1677910035) (lf 1677910035)) (lf 3691421747) (lf 120410282221763) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 12214255633) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 6107603027) (lf 17249067249)) (node (node (lf 3557105701) (lf 119860189937736) (lf 3557105701) (lf 3557105701)) (lf 12685058205) (lf 6241869901) (lf 3408169)))) (node (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (lf 3691372583) (lf 12819292335) (lf 139652943691934)) (node (node (lf 3422724115) (lf 3457381) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 954873085387358340) (lf 8523751535)) (node (node (lf 10330428900450345598984) (lf 14227767301) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638579237) (lf 7315628109) (lf 3080313)) (node (node (lf 10805829787) (lf 100065759117336) (lf 10805829787) (lf 10805829787)) (lf 12416622761) (lf 1531274456545656852) (lf 3482023))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (lf 10920724719606218129416) (lf 12819308705) (lf 24025874502)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 44535120453641) (lf 140203907735727)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 5302214727) (lf 1121531562716496056)) (node (node (lf 10805829785) (lf 131952670539816) (lf 10805829785) (lf 10805829785)) (lf 11584834534455804051498) (lf 22951804950) (lf 3260687))) (node (node (node (lf 1679505) (lf 3260747) (lf 1679505) (lf 1679505)) (lf 58827026571307) (lf 1153025970829394080) (lf 1630363545496281130)) (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 8560262138234951729288) (lf 1657386792661942320)) (node (node (lf 981871590655615122) (lf 16107044871) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835849238) (lf 7583965263) (lf 210015244632126)) (node (node (lf 12013854883) (lf 128655075131446) (lf 12013854883) (lf 12013854883)) (lf 1423171021246398492) (lf 122610379350171) (lf 3277083))) (node (node (node (lf 1433759) (lf 3539287) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 14161633475) (lf 7315742765)) (node (node (lf 2080563219) (lf 1106053) (lf 2080563219) (lf 2080563219)) (lf 3959873587) (lf 129206509461699) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 680003) (lf 17249067249)) (node (node (lf 99517145063587) (lf 139651399532616) (lf 99517145063587) (lf 99517145063587)) (lf 12685058221) (lf 6241820749) (lf 3522857))))) (node (node (node (node (node (lf 1335429) (lf 3408175) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 139652204838996) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705591) (lf 121510733455517)) (node (node (lf 139273) (lf 3342685) (lf 139273) (lf 139273)) (lf 4094042157) (lf 46734412128323) (lf 132507057873101)) (node (node (lf 100615582834835) (lf 10201636888) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 1053962173263995074) (lf 2023635)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 14295916739) (lf 3162371))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (lf 783718705347707014) (lf 140200551866551) (lf 193520221159456)) (node (node (lf 3422773267) (lf 3424615) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486564) (lf 4899528771) (lf 8523735147)) (node (node (lf 119309428007063) (lf 15704563818) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608782372) (lf 14027432133) (lf 141303956300009)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 121510330671253) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (lf 97318121808009) (lf 12685090993) (lf 196819963920422)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 128106595147973) (lf 1080995317913600174)) (node (node (lf 50031738707987) (lf 12214255623) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14966989007) (lf 15906611389)) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (lf 105015911276715) (lf 136903761928345) (lf 3178773))) (node (node (node (lf 1679517) (lf 3342673) (lf 1679517) (lf 1679517)) (lf 102816082665643) (lf 5033730115) (lf 130307900137643)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 58829979639883) (lf 132507192074417)) (node (node (lf 2214830107) (lf 17046757502) (lf 2214830107) (lf 2214830107)) (lf 7010591510958326464662) (lf 114912858317001) (lf 140203773386943)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 1548475) (lf 8191345281055680184474) (lf 3457315)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 139652607492186) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 14832803997)) (node (node (lf 1187977) (lf 3440993) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 5704851525) (lf 16175177933)) (node (node (lf 819742003734659206) (lf 12080685108) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550856883) (lf 6241755211) (lf 1728691)) (node (node (lf 1302559) (lf 16107315312) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 981901281160872082) (lf 3227907))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 140200551833759) (lf 7315431461)) (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 581699) (lf 69826438324271)) (node (node (lf 119309428007061) (lf 16644087928) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608667668) (lf 15906480325) (lf 141303956185305)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 990909030104334484) (lf 3244301))) (node (node (node (lf 368645) (lf 3375433) (lf 368645) (lf 368645)) (lf 6789194545579406164104) (lf 17248526497) (lf 136904835670185)) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715651750) (lf 128107668906181) (lf 62129856946257)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 31339772796951) (lf 14966972615) (lf 15839494332)) (node (node (lf 3422904355) (lf 131953475846196) (lf 3422904355) (lf 3422904355)) (lf 855787295844221082) (lf 136354006106264) (lf 3227927))) (node (node (node (lf 9961593105864873607174) (lf 3473749) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082649251) (lf 13356277955) (lf 1071986469458690218)) (node (node (lf 7822230220957885309060) (lf 3408255) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16174686377) (lf 12175328519692063703115) (lf 132507057660081)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 9076653869361651826838) (lf 1080978823360118928) (lf 1153061708313116862)) (node (node (lf 3557072931) (lf 136351925076026) (lf 3557072931) (lf 3557072931)) (lf 12685107373) (lf 999919527894007962) (lf 3309861)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3691323431) (lf 136355548954736) (lf 3691323431) (lf 3691323431)) (lf 12819325103) (lf 139652943790286)) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 117111478853827) (lf 7584211051)) (node (node (lf 18143619751945) (lf 12483338298) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 7315529805) (lf 17114783927)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 1531274456545771588) (lf 3350935))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (lf 10920724719606218145828) (lf 12819341473) (lf 195720318058532)) (node (node (lf 12013756563) (lf 3195245) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 113263053914246) (lf 132507192090831)) (node (node (lf 7969822190145161576596) (lf 1105937) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995733) (lf 5436465227) (lf 1153058410315186392)) (node (node (lf 2214846489) (lf 116559507521576) (lf 2214846489) (lf 2214846489)) (lf 33539064487963) (lf 188021991850006) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 855787295642878112) (lf 1925227)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 8560262142083443769540) (lf 1657386792662171728)) (node (node (lf 120409073901723) (lf 14630838362) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579666835947558) (lf 1712209) (lf 210015244632126)) (node (node (lf 12013838499) (lf 109963377180726) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 1558295504352788506) (lf 3490073))) (node (node (node (lf 1302663) (lf 3424599) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 13624729795) (lf 1941613)) (node (node (lf 30238650343447) (lf 3539327) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 129206375243971) (lf 9445818464107210014896)) (node (node (lf 6241624093) (lf 12215001142) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 5704933443) (lf 2105599)) (node (node (lf 3557138469) (lf 128656283091016) (lf 3557138469) (lf 3557138469)) (lf 1548469) (lf 6241869853) (lf 3424553)))) (node (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (lf 88858040197222780681601030) (lf 12819292319) (lf 23623073872)) (node (node (lf 5570207763) (lf 3506533) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 954875284410613892) (lf 7584211023)) (node (node (lf 10330428900450345582600) (lf 14228168788) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339638579221) (lf 14027432139) (lf 25233924152)) (node (node (lf 10805829783) (lf 102264782405656) (lf 10805829783) (lf 10805829783)) (lf 12416622745) (lf 121510599237843) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824421) (lf 17248542905) (lf 24025874470)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 1477224663142154308) (lf 140203773485263)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 7449731147) (lf 9445854497302006923448)) (node (node (lf 10805813401) (lf 136350717116456) (lf 10805813401) (lf 10805813401)) (lf 11584834534455804051482) (lf 188021991850006) (lf 3293455))) (node (node (node (lf 1286277) (lf 3293515) (lf 1286277) (lf 1286277)) (lf 58827831877675) (lf 1153025970560958624) (lf 131407546245347)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (lf 11216124826914660876304) (lf 8560262142083443769480) (lf 1657386792527724592)) (node (node (lf 981886983952629915) (lf 16107233392) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091763) (lf 5436448841) (lf 141304358953183)) (node (node (lf 15235080355) (lf 131953610063926) (lf 15235080355) (lf 15235080355)) (lf 1423171020843745308) (lf 121510733439179) (lf 3178785))) (node (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (lf 3288703019) (lf 15235375299) (lf 7584194637)) (node (node (lf 3691175955) (lf 1187845) (lf 3691175955) (lf 3691175955)) (lf 3691405347) (lf 129207314800843) (lf 9445818463007429755056)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 679955) (lf 17249018097)) (node (node (lf 99517413499043) (lf 119860995244116) (lf 99517413499043) (lf 99517413499043)) (lf 12685058205) (lf 6241820701) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p2170212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24b25d4c8ed112d2e1600f801b17092e9e3ac8ba5957a16d25d0c8df10ed1fe63fd8905074e1e043fc8b67153624745928b9d90de2e463ce889d17191fe63fd8905074e2e4407885c50b8e247448c87f917392e463a085c50b8e247448c84ad0ae62e7452f85b4968323b443947f990d621bc3cc879d16821fe44884b85842e08e254dc70911fe00640728a9b068a0a841a34b7f953a225a3fdc7fb17212ca6037841110771ef445e883a96172df45864af7895a18f255ac01f003a0bd457f47cd8f9a23943ef4851873a2c2a3e0c30907c20d0a3cbc06f0f2e1f023fcc7f910a62ca23fdc0fb12221c543fd837316862dfc48683811212008400f8739156a2bdc4284b7f81e203ec48887fb16862dfc3d188eb163a10844988b7d88021d625a2c5630c492d0e3bd8785126224a434e8b8d10ab2e5c3aa47fb81e203ec48887810ff624341ca87151656245417b801f003a0cac40c881f0f321e7c428887116891fee07d891101e21e045d083950e2a006c088801f161a2a9c1838b7d0842107410587a31262228c5c2890904721fec3cf885516852e8e2bd85d497432b0c4884b9f8e1a19ba5cec021003e00742ce85f10e9a1d241eb83f70cee2434197881d0f3a227431b4b4d8e02166a5a0c8510fea008400f801b169a08e426289090ac62d025cdc56309892e660ac83d48ffb0fdc3a647a18f421ff23fbc8df0fed2e5e56f8896972b1ac43aa4b9395e62a5a5c8c92d0e3a236c3cc889917192e3e1fb8342971b008400f863497171a3c37f4b3396661c725c4c68f16bd2e1e38b842116192e1639c864f0c96246449484ad17071a7431e4b81895a190a5bfc3730e2a04444278b7d121a0e044848ab50e712df64278715060e2a9c58e8b6d083a1ce455a8b4391f2008400d8019044e00440e98343068e0fd45a180ea956b008400d864f15692dee592891c96f31a7431f4b2b882a2caa594c7150042006c553838f04161ce45948ab495871c545614b778eae2dd651c88ea96e72b7c4454b718592020a5b7c79b111d2db61c7873a96d71e7c471872096d3189429dc53b0ea92ca600f801b0c9e2ca25b3c3a10e752d96474881896c72c043aa4b4d8042006c5a684c50ac624a25b0c8e911312d7e348806a96bb238c5adc8950fad2d6655d875696af192439b4b55893216a25a9c8970c692d463cd88dc969f1a743ab4b4d8c96085c4844ae78c9e2b9a5a5c5f116930f5c3a64b4786120f3a3ecc8e70fb12cf61878b3c968b008400d8b250e7624745a1c5c115692d063258928967f13c42404b3d87ce0f3a59dc8d916731e8c4758b378d3a1d5259ac72116672b843ac4b318b6a15043aa4b2f8f4623ac3ac4b2d87ee0e2422d4b2b861e0daa594c23912112c9e47587a3117e1b62592c021003a2c7a591c8e1164329e431f4b1f8ae6166a58ec715060e0e3c1b54b1b8f3a1fe258cc7a311d61d5258bc60d0e912ab6010801d15592c561d087389627106c5184b11913218fc587c79911492c36183838906d52b06560823896170bbc2304b0995560c9a410c7a110412c1e1d582ef04ad2c16435879911b61c82581c3f900d52c06570872095ff1c8c46d88e910320caa57ec30707160db257dc59b15f31e7c4384af78f32226431a4af58f021cea579c59b15e32274463886e95df0cac576c871112a207a575c85115d323a44354ae7874a1cf2572ca6d10392b8e34e87250eae2b8646c8adf91da23aa56ec63d15b72a7446c4ad98042007c31a8a830e452b5e46e88df11852b56255863c95a7214c46388e095a31e04567c3950e712b36179870295971e8c564c8d90e452b1e3bb8748958b0bdc00f801d06552b0e1ca873a95831fe43ce88e10e452afe3cf8854957b21dc55dc8df11e12ae61d087850e712ade3d188cb0e052ad648c84ad09812ace2bd8ab1896216d2557c4a30c792ab62ba859a95571c8c540ca8110312aa61fb8460954f0c1c38a838f06d92a963bb8aa387ee1d2a550c2f506ea085c1958643153f205c54ec8ed11452a6e38487070b5616b41a2818b153314b40354a97891e18d2545c5750e050aae2918a8a84cb0aac1324a9590ae23944224a8f8aa22a3a549c2750ce92a4633c865c915f23b44574a8f859a020a546c7130ef21da2545c5250e912a2613383d0950f165c251848309012a1635d87750ed12a0e44c8a8191d2236a53fc10101fe28aa53ec3570c7e29ee4148a79918e22a253bc0bd0b3129d61e781af0bd129ce0ac85e894e310641e74a6f8c6229b63ce889c94d703ec1ac4a69842e0d5a533c5b90b32297e52f88728ec319843b0874a94cb0f3c384876a94c71854309808294c31c143364a5f8f4621a251ac7a31469291600181f714892976304806a94b70fc45194a59862a0c5c00b4a578cde19d4152852500d529563dc8a5380ae29463c687ac949f1a5c31f4a4d8f0e000a525c6290a0219ca524c6290c56005a523c003148b015c3c388e50f55290e39183571483236451fc8ed104528de51b87b6947b16d451dc87314731e8c46c871c946f23944314a35914618f2519c68d0d1601aa518c30907c20f3a517c4070ead28b625984fb090128ae10d821d1453000c037878b11ce1ee2513c7b900dd2896381871f119623b446c4a2388ea11c43364a21872e04ea50fc15b000a01aa50ec025015a05ec0ad807100d5) (ReplayFast.packedGroup 6 0x25bc0f981eb03ea25cc2d088cd130630a44c18573159a079c2e687ab0b3202f461283468f5715cc566893511fe02142ff80570f561e243c38c2517ca0d0c24583ed000625ec1828702984b04bc1c68349184a25da61cc6770be21d3a61bc4830b5d30d633b874e98670fdc1a44c31842e190a617c38912ed30b62cd85ff185715dc2bc8a4694831c8c5208358985319ec24886308e670164481834306960c3407545a18c8225bc0fa8973119a226443581e70b421ccc5f28983131618c433b8679131e295430285a5130e0d1c2bd8acc97cb15cc566859b017a0d1a399c98b0e661cd431887d5812a024c33b867917c91686320896f03ea25cc0f581f3119a21ac0f3893511fe021402c89030b4225fc2e085c7130625ac248848b0ae61f542cc85ff00ae1eac3c487870006025c0758acd068e0e3c4bb83010e051f5649a88ff010a03040648a468b43120c320896f03ea25cc46681e7091e260c3ea898f07421682613c21706b5168603a807100ba01642d085710af6261c302877f0e9a16bc1f6833701be056c2f68bd70a0a187423f87130e2116862e2807300e224e456683470686168406f83ed021625ec38182fd12ee1c541b6871103be089a52ac77f0e911f56320896f091e260c2e2896b007e1214246862f03ea25cc0f581f3119a079c02e805b0d9a158c34987d514aa25dc56683a1068630961f6897b18270bf43814a55871e0c1c5c747d58b8a25ac0f3893511fe0214380857f00061e1c3c487ab00ae06e41d08a550faa25dc18383470b4a1d2252ac96b03ce01c449c87d512ee0c1c1a3834301be042c21c8b1c8fab0dec07d811d0fa61f543d1879b1046230c1ad822f0dbd20a633c86308f17239c3c547ef94aa01ba3f4c0fb0b75034e3e380d28f1b03ec1ad4641931619044c786790d2e1e323d6c7690e921e4e30286188f1b08b444c81e7126a23fc049808f010a18c460989930e3a236446e88e30f461e6c3cf88a311861f5c31f863d0dae1b6410581c508ca144c25d8539050a093c3d6837312e607e41d1838b0fd21fac3f7896b12ee1e243c6879310521e1c3d3884b0006011424980c10235304e2418c1312fe308e25685630dae28d445f4c13812a024c047807500e624e4327825304b2304c26d47ad845a21ac40c893511fe024c04780850e3a236446e87a30f36228c461863f0c7a1b5c36c820b08ca144c25d824f06e6308c3c6878b0f5a211c001805709260bec0618579065205dc2cc4c23855a021440782da982b0bd41ac464183ce262c3208c150e66264c38e88d90f4623ac3be8c21932e307e3538754982b024c047824f04b2082c39789930e3a23643d188a30c7e1a9c3be89968c83079c04a8093011e190433b86fb0dfe1a54325864d13263054127820b183d3076049809106f22fa260ac99312fe0dcc39188d90f46228c57b46a9818e0ca2320c89903ce024c0478631090630544bf848f130619044c986a906e6093c1058c1d183f18fc51cca39114530761b9898b0126024434a86a7132e30744bb8379155225ca60ec717183710843b546a983ce120c60a897f091e260c32089930126023c39188d90f46228c3548c19849e305e1058b808d53262c0f38483182a25fc24789830c82264c39188d90f46228c439848515ee2e041c889770c761aa449a88ff010a29fc2de4829926a23fc04280f301ee28aa320c0950126023c2e2864b12d61bf41298259095a1a54105837307320e94320897712e622a417a80fb0f3a20a41ad4c15812a024c047807500e624e432686fd04a6136c12c86950416128c1b9864111461e8c46c87231326304e1cc822b002a12da608c2f712f5303e33b8632981b1b2c37d4c0b8f56015a604c3730e45301e0fa8a96980b1c744c94c038b8e25ac600c57317ff032c2cc4bfd891e18c25fdcbbd0c612fe61c2872097ef1d5c20083cc97eb2bcc3184bf38b6a166c251848309b529363c48a4c97e31c745f7cbab11b12fb64398beb895a16d25f4cbe112ed2f9e38e80cb17c72f8c4714be58dfe263a5f1caf90b312f86210845e97bf032c1944bdd891e2f6e3188af10b2d11f6388847d179e177c3a4426384be098c2ea85d30286051c27484e5148d215e472885697b311c4290849e97af16142f44b178f062f54581868f162d2f563a6874b0c1e2e225e9c3d708c12c0e1fd8b0297a30e441b44bcf8556140a547c7690eda10945474bcd8a5a127a5e5cbc70d221a3c52e806b17930fec3a64bc78e921d2c1fc8a5d8c1629725e2c6bb0ad21bf25e1c4210ed92f061fb834496bf06142988b5e977f0bbc22c4bbd95061c7255ac37915692eee2cd8bb990d62ede3cc8bb591b61c725d9cb510e39214e4638852975f101c3ac4bad95d2236a5c2c79f113d2dee3a6874b068a06245194b43874e1cea3fcc3a70e710d3e49687f916860d3a54dcae90b390d3e1b98bad175e1c544888353069e2a6c48683751212193c5c24a9b8ff624145bd8a9b123a15cc010801d0b362ec655b8868975f1fec4828b7b06e61cea5d6c3730ff624145bd8740975712b45cec7a3172321cc2da4b85923212b45c68b7f0c851fe64968b430ff2243400f801d170a1c5448882f506562e4440e4b858ff624143fc890d170a1cec5bdcb9d0b8a2dea5c2c01f003a0e6c1d7891112120bd419588190f321fd45c24b439686)) (q (ReplayFast.packedGroup 6 0xf0423ec27703c2078c23e866c88ff01d402e86710cde176c23f85029843025404986b5181b1a1437d4acd9316034c1e28c0d0c66225c3d188cb11461e7438980950126023c02e89030ef21bf434a863d094612b44bf85c109b6260c24f84730ae611d45668710981b19e4610898e97db123c2cb479d932e262c1e280d3012a024c03a8073189a31544c743c581a6262c1e28997189a263c3248c0d18f225fa1e2c72f01a6262c3ce86330cee19e43a4898f0c9225fc54b89831902167c1e2857b130d1e7644b87a30f3a19244bf8bed0ae215cc2bd8983078a261a44ec5730b2d1e76397805b00ba1a4c3a485f1131e22643cc888d0f3a260c2e0897f0fab158c30f479d8be222743ce886f112e1e8c46587350e521cbc19d807500e6017402d8059120616442b985970c22123c4bf864f18061b1c4b98769159a0d1c2ec820303b21c423d6c0d31316017402d87ad0b82260c3ea872f0c92263c34986790c6622743ce886f18da2fce2f887488fab2fcc3b987ad0b82260c2b980d313160254049808f00ba016c3ea8633112e22743d1879d114621bc636859b0be2120c26d84a30e921a4c37e86950c79320e5a0881697e71eb42e089831316265c5f98c831896263a641c075012a024c0398c558efe31525f9c573012a023c47588f10f461e6c434887717e51eb64bf898b01a61eb44cb8c4d131e303463cc633112e1e8c4518c50989b19e463247ad92fe31342bd89870ae2262c0698c7913060f144c7867918b21eb21e2c713067601c402e805912061de430285af0e9a126c2388475002617b438883c502b5313e30285ae8f5b1c4c4c580d318f2260c02e805b0d9a19e42b186930c6622643cc88c10f5931364c580d318f2260c02e805b1902263c34986790ac618cc44b88990f461e6447588c1189e1c4c3d6c98b0cf201d403886d7189a1a543d64c8181a63204606863317572eac44b4c0d93160254049807500e619dc610872f18193206069809501261de42568bed0f46225c31986770df631fe34a8c7d8c7a31ee454879d10f216d263ac39512ed30863bf87d48677034c4c580bd067625ac63a89831842171c4bf8c798ae6123c5c94c77977a2a5a610c9931316034c19d896b18ea02f44c1871d11b2236c3d1879911d621ac44c8c6d0c6617c46104c758b8a16944c9871d11b2236c3d1879911d622643198c218cee19e44c78a55184131ce1eb874e98e3317c4c94c6f874a1ce2636c5730b31311e34a8c4698d7158c34b86d698d306dc3124c5f977a18ca19dcc5f0eee0cea62dc725150618ca19dc1110676317c62d899300e6016c02c89030e9a16944c180ef01d6004400980b1061a02b413c83d312f618b4388871712ee0bf41bf8c678ae6289262dc05912061c4c3b9874d0b4a03bc0758011002602c41868c5a98bf317c19d8c670e9a318e02e805918c5319e088833b18be01d4038805d00b2240c3a685a501d6004c05880ad0a0a18742f74c658d3231643aa4c638b4a184262fcc5f0f02264a62fcbbd18be034c3194c5f931619e44c7878318bd318628285ee98bf0cec33b898b0cf2263c62e8095012601d40398c0c98bb1dd43a5433b87ee0cea52ac7750e910cee19d899307ae02f40698973070a2aac197433b8222262c04a809300b2240c19d86770cf2263c3bf86ff14aa1ca42d280ef01d60cdc00880130162316e316871086770444069898b0676313462cc8eb0f46315e44b863298ab1b2c37e433b87ae02f4069898b067618cc44b889d0f461e7443988a3103a31544bf84ad0c8618f41058697131e192c4b785b50b7a085c38080f112ee0cb4553897298ab1ca439a80731272016448185c10c9e192407780eb12de263c19b801101561a5c31f8227042e0db44bb433b812a023c03a893900ba0164481833b12fe1704075801318a7127c25b84da8677034c4c58633112e22743d1879d1146207419d87390e26265c628c4ad0d4e18f219dc3d7017a0dcc19d832f12e5313e4c78c4b132d311e3aa899698870bf453440d3976e264c06983ab074225bc0fa897281a7262c0f380d30f3222945db8993188625bc0fa89730f8223bc6238c49189b1dec4cb8c4b0f0a263a625c6990ea93126049809100e601c439c845f0e2a1c4c2184c479316079c0698799114a2edc4c98c4312de07d44b9809301221cbc5544c4581f625aa5cdc48f1735310e049808f049e0964105864b149e263a620c38f060e0d0a61ec5630dad30ee049808f073209625dbcbb701a530be200840708ba1eae1f3897a8c831a9c31f45a187121182069c64112de07d44b983f701a508c634a863e81a719044b78c3b03ea25cc069839f12d5034e2d089930c8225bc61d83730e46238c3cf87d711b21e8c43988230f5616440fa897303d623340f3893511fe30bc1a482f3060e2b344bb857d0afe03ec1ad8003187a08c43c3811d0f1205b40694c2f8b42264c320896f18760dcc39188e30f3e1f5c46c87a310e6208c0fa8973017a30f407d8c2e987f15f45264c3d86e6046c118838912ee0d6c38085b898771eac2d089930c8225bc0fa897303ce2f944b583870e46236447187a30f3e208c3eb8c3b06860d2c1798307017a25dc07d835b0462046a61dc64112de07d4612c3f712e52f96048808f00e224e4072834702660c34183810e8f57262c43588990c82) (q (ReplayFast.packedGroup 6 0x2dcc3104cf78d4e330267ac8dd0e39315620382fd0eb231541ac4127878a17c467a897b024e2f4e38b87771785049e2bd80f1126a024c048808500e224e447f8977021a0bf42e181270b7225fc43a887311d223b4417888111161f544c787751842262c1318cf717a60ef267bc0930122100422f4cf5878a024c04880711272106c3bb876d0e2e0434093845e912722544494bb7976e33ce33c863299e3125c3284cef81e20d6266fc091011e0e9c2e28cde99db15ec6424c4586e60eb4622835899d71dec0498091084233a61ca845e99a7334c09a4cd99682222a465c3ab19b225ba3c9c87f11961754381813f05ea0bf44b98b1312f50f161e2807500e21e4a673c07500e21872672c6d719c723ac47688be99c30f5c22b4cdf81ca04f266ec69d1981336e20a897a99b3025404986fb19af19dc6634cd5913218ca669c5a709b12f8604980910eee2f82668c6970c79332e5b787d4952718ac5494ba986e61dcc1ca843312ee1d2c10b82f50cee332c5d48cc6999f04fc2ea4ccd8cee1d2a664c0bd1991332e41188a306ae18fc20086950ed5332624185ac995332a43884cc783ea18ca662cba91045330e24184d899832dd43aa4cbf812a024c37e87430df132f65ba8c4a8f37229c3cd8cbb91e21d5259cc7d51672222a3d1c095011e017448184d909be120c65a88a3093e1e8c5118897197319dc3184b6f96de1c7265bc0cb065532d6327896f1967085c31f4cb1842e31e6381863f161f2c3c4664c5591e22f8e46f882696db18fc543c8f114cf237c4534a5996da25da3ccc3790e3d1e2634286ca8f0f2f8c39145d9812602441b98aa8878b01d4038861d0bb2260c2b985f100ea01c449c89030c32299c2ed85dd078a1c1438487130ebe1c5c3b289930b9a29643c488d911b62a1c3d1879910e621ac2dc8c6d01e202f43c380bb0386005a3c4c0930122302422f4787863604442b9893511fe236446d88dd0f461e643cd887310d6223c2dc85b50b2e31b404c846500061e1c3c487c7019e309e0b6862094b304444c989770ae617c449c890312e60de439088d911b62a1c3d1879910e621ac2dc8c6d01e202f405d8017038631521e2c07100ea18642ed898314ce17642f8893912060f143868c271326173463c8a59060e0c3400b810f150e1c840498091011e0dcc09983370eee118252cc9930e1a17c449c890312e629644bb8313002e2a1c39083730eee307252cc97313261c342f8893912060de43908a8714b232c2543c57311b2236c3d1879910e621ac54385b49963264c4b983790ae625ec657c72111b21e8c4658c129957086c31f4c7994ce17340888983132617c40e1830b062225cc4bb83790e4231564bb89730ae624d447f808511b2236c46e87a30f321e6c439886b111e16e42da859718da02640808465019a000c3c387890fbe06ec3104c27930615cc2f88091011e01c449c80591206309c63c801106160c44076897312ee043c099896b18aa172a63cc7730e721c342f889391206328c4bf84cb0b8e133c240896b18f2005a64fc98f191f12b42b185b510e61e8c445861e984f0eb44c1896b0b96323c2b98c27180531e62b9830d062625cc4bb8c5598f2300a23ec87b112a20aa1e2c5d90e221ddc4c18a670be2024c0488ca312fe327c23e8993078a1cd422f84610ece1d1c62a447d8be2260c651897f193e1ddc53385730126024438d85cd1956308432983a908be11843b3841b0e8e11f2655c7770122023c19d8ca9195604cc1b98393073e1c844bb897311b232b617a8ab69957024c04880711272049c5f0810e99530044009862c994f21d447488cc994b085c4b74ca38ae63286256848f0b6a297c2cb4c9f812a023c6298c9d88f611d426d4c53812a023c03a893900ba240c6294c8b89b22fa6256897e94cf327c4c18c8b1326299c2b985f100ea01c430e8c9d12d62fa439088d911b61e8c3cc887310d63214636897701962e1c4b94be9812602441b9837f17d13276048808f1939327e03a80710eee187264ec13b026a0dcc05e8c86993718845b7cb6f11b9322e03a807119161dcc30e4c8b99161cec03a80710e2618723cfc32b103e1e7c4388c6c993307d41974c978946025404784ad12fe136464ac483192707d431a4c8b94ce17c46458c8f874225ca645c98306e602440478c8b12d604d41cd83af017a25dc4b78c6d05ea21c43cf881f191b07d41954c8b8ae6032c6368c2790d21e8c43985b901f631d2533c9830be201d403889390c3a299c4c987730e26322c39d8c27072a0432533c0f10ae602440478a670b7202f44398c8d0f4625cc46c80cb191e25aa613c9730122023c02c8903184e041c1cd80ed0279309e07889830ae602440478071127225dc08782f5015604f41b983af12de309c415879f10f616e2645cc8b191b03c42b985b910e61e8c4348c8d0b2d323e604813c991b120c6468013191e123c4bf4c91870e1c8a647c095011e01d449c84b709b13236048808f00e224e4085810f071a04f2645c0f1017a299a5b6c71516d9299e2b98a668bb3017402c85d90c2132265a088d8990f2c146364c8581f616e2641c4df12fd32062dc8b6b96d621ea058c059120602c40764c7990d203ec3d188730b7111fe641832888fb1d2403a807300b611f423f4c5580ea01cc02d87130ed61da43a5874908fe) (ReplayFast.packedGroup 6 0x1c0c587863c8f6f23943db4b8594de23425bbcae5064d2aee238850494b328342e089f4947b18f45bf863090ef00940c38b8890e31c0c65385b48793009401485ae824f049c30289830ae60f144c983c9147921ae5ce88d88fa301bc08187bd117a1f422e4c8e919a90f261e289931476128c0938605078a17c44c983c90b9217344c18573012a024404788710e3a2eb42dc88db090603c447484db10d6166405e813307260ea44bb8b770ca521c64c9809501260244047877703221c8c46d88d911d223b444c886b1032208c2cc88710b2e02f424184db0ca60ea4230845f02662f841fb840101e225dc60a897290e31ddc61080d30c6619dc62e83d707ee0f9c4b9897b10db0bdc19341918eee06423d1c59715e218d21e4c3c913051e262138370879315cc38e8bad11b2120c4768c8b17210f163c4898f10da049c30289830ae60f14039890300ea01742f883c912e621c44cb86c90d3a328c63e887712fe128c6458c4b093e262c51187a30e862962438c77315750f264c185730122023c03880591206017443889970ee61c4c3b68d270792322c31e88a5115223a4463886b10f216642dd80bd019634221e4c49f17b2004c23a858b0bde1c441e4815a90e315cc04a808f0d3a328c4bf8c7d0946322c26f84830c9e165c4b78871170a325a436c789131e049c30289830ae60f142f8886d0ee61c4c3b68401188e33ac4b9897717de25ac2e3897f1a43158c575c4ad091e12fc57585969807079c319486d824e18144c185f10f12265c4c7869d1a4a25cc3aa88f111d6237c476886d1116300c690897e9a4b049c3028983132e1e244c7869d0be21d5443bc5730122023c47888eb11be23b44368877111616642dc8621074202f408980f1026625aa650c11318d9320e3b98d248f131dfc3c48c21159a320a3c4c1270c0a260c3bf85f10f121924651897e9907262c0938605130615cc2f8871319061924650897e9a5b1c4c3bc87369a5719245d44d298416190a645c095011e128c6454d278d2a1a744cb8d258e261da2691c8df10d934863ea898e9907049c04a808f0be218144c187370ae61dcc3bf8997131e1a643aa88f111d6237c4768877111616d43ea84a31905226e46f889a99d333a44794d1f8ef61cea68ec78516cd33be2008cee985f1a9c6594b77932e1e0c6178b769553024c048837306f225cc3c18aa896ef265c68a8b76905b21044164add95ba1c7268dc8f10ead34663c186fa9a2f004c0598c609a271ddc3b64cd3816e056a65fc30f0e21232e33b86950cdd1ee61d484568f2710043ab412780b201743088127130e0f1404a8091011e17c446589930f26263c66e89970af6332c38e87b912fe23644b588ed10e616d42dc84a301e2334a3c9c127130e1e4c65f86950af62ea467a897e988b29e443c4ba9812a023c49c807509be138424b84b68f27232c4c989870be21e0c5d48c45132e1c5c4bb81910f2533fe57087549753232c4c983c5175231144cb87690d2a33fa565c3190e211e4e2bd8acb0f2533fe4658993024e261c1e280950122023c38e88e1118e22a431e84a3095a1ee44bf896b09b2169c09e4c459a2a33025d4c8cb1326025404983731752265c38f88dd11be23c4689875497530f143b68ba90ed1232e09383c50f02232c4cb87130eda1cec39b876915762ea63708ba895771c4c55d876c975310cc3a54abb8e261cdc39d8abb0c9e25bc1d08ba912e52aee1d586548f130254049807300ea32fc3c486fe9197049c3c08c45131e34543a98c750eba2aec4654c75812602442008c2f18ea117a465c8a711361e0404a809311961bfc3248cfe9197311c4b98093012201cc03a87470d0a118436588ca9a2b02540498d138d2a1bec34286a7131531164c38c4712e6344c39d839512ee0bd4617875911e2237c4138c44985f024c0488c2e9a27311c4b9871512ee0bd4688c57b1a1f1a74686c7030eaa2aec4674d0b8946341e3ac8d0711e13426078813512d5341e46f88a7170534163c1898e9a07128c2da4d01918e231267fcaf712fd33f62568563097d2eb638e8bad0b2d327e2bd8c8e98c71a742568ba50ea9314623e835897df0ddc5f74c47812602441d08aa897df03ec06582f518da0d6451f8868976f2edc4c547bb86b229fc1ab45d98f7601ba0c8c373183a17644b94127930e0244047805900ba18446318127032204cc2e185c506e625fc4c9857b17de1c8a0c8c3c50be206444c985c112fe15ec67e8c9f0efe265c04a8093095a16d443c887b118e225445488f5188e1bec3428c511315327e2bd8c9e99fb17044bf87730e261da467cc69519eb12b463e4ce9918e22a431e41918322265c4b583c50e3a1ee646c88ed10e615ec6428bd312ed06462f8871b12d6173c25c8cf511be223c47887590eaa0adc2bd8935010a188430f81b70a7601bc3dc87b711ce239442c88630322236c46c88e911da220443985d30b6a142c2358565189613b20c8ccf912ee0dfc392412781e2049c4cb8ce9126a02142f881110af616e443a887310f623a447688951102222c47a85d50c42187c3ac875502ce064429d82b719f701bc3de88bd0fc606ea674c127132e03c4038893912d604342bd85b910e621ec476889511b223d467c8993012602443ac84010f0233a267cc09301221d645fc840112e60fdc1c4845696e7)))) (q (q (ReplayFast.packedGroup 6 0x1a745008a0305de193434286f6823b0bd41d98981123a25443a98d4501f61c8c47088d911c6231c47688951152208c3eb835b06b20acc655863d096212bc08e81950825047608e8119008a02fc3d3878b8f16000a425c8891095351607d872311b223b441188731ae60d6a531c63b06e60eac502824313b20e744e4871f11b223b4439882305ea0ea44d180fb06b6298c3bb8d45140d2e7e16d8a5180ae29444074a6381f635ca44ccb9f0799212646b884890330abc15683568e7f0f5c05e83288c77357c39f824313b222644d180fb14c628141bf872311b623a440c88d911da208c47188950fae35241778a031b0e0b94168887311c2231c46283b30db21c6431d87011909211e47388469a93090c4ec845908be0f5c1f081b31392359c17a83271b020d6a531c8990e7e1c246af824312a6260c48f87130c9e281c53182d105de280c6c3869d1ae1298e22c845f07c20f941f1836503820f5403e8d791a9e094244cc73f0e121c146af8243008e360c5028d7d05de0b945018d8714c6254c4c1891f0e3a352446d86950d2e23a4500889914ae18cc13a81e704560952531cd5f0e7e360c6be82ef1406361c17282d1140a090c4ec83b304921c643e089c905ea0de439188e111b2231c47688c5104621cc36c863b8ea6254c4c0895113061a543b78a6313fe15ec2dc85b5020218ec41d83569b0f19dc6c2c3e70e9535f66af8d83140a011c12189d9076626044a8845907ae0f844e482f51af9360e3278d658b8e1d0239fcd5f0e7e0b4417782e51406360c1218d6513b1360e6af8d628e7f090c4ec873f134603ec6af845908be0f5c1f081b313920bd41bb8d63140a1c8c46d88d911c623a447688951032208c3eb832706b6359c6c0c1e71471358e32787388e7f357c12189d91ac60b4417782e514061cfc6b24d7f8cf228026b2ca050e3a2364476887311c2231c45488c51aca254c4c0891d12a2260c3b5876d0d2a298c36e863f0c7a27fc2ae84af0af629fc2dc473f8c9e171c39f4d63808e357c12189d9076626044a8845907ae0f844e482f51ac628146bec3790e3a236c47088d911d2231c47688191152208c19381e704b2093c326820b14060d6c5bc8357020220ec31f4d638c9e358a6bdc0ad02f603b26bcc1d5040d35de02381329aeb06cc22b4d738c7616f26b0c1dd03b60f326afcd5f0f020bbc6b04d71964e1d526b7c0470b8e04ea6b5c5f10c41357e1f38d5f0486276422b81b30f02281438e88e3112a1f5c6b382570eee281c6b58d6d8f06280a6b5c20b0e3a238446388a916f135a655e8c849ac335845014d67807a011c4d180fb06fe04726b2cd5d140d358e2e3873c9ac335746b04d5f9abe35863bb8a069abf193c3268a031abb1a746a2483b8d3e1a84209c06f1076104a51bc565146e01ba6adc26d07a1356613a83cc9aa30c241e64d4f83b608aa6a4c8db11c223a44638899118a22a431986d90c7e079c1688a398416093a1b2c19d02f20702121c39106ca0d9c10582430e2a28146a489f3095a28e43214d4984860e441b2836704161c545028717140e1c141878983123e1c7447088dd118e237c454888f16f218fc50186950d4e0bbc3268a0114ae09b46a481b30c4a155c37e86f9089e1a1c1e7817900d50d966ac824306ca03c41c88715140a254c48f8d5114060bbc22f8459033e0f841f18d4f0c9a095c1288047040e00440854d5984860d9407883910e2a281418789831aa2280c1778c8913e6193412b8d49008e067c22781c102f20f3a6a8c2430e2e281c34e87151a8b33045024a498c961ce2121c30f07222cac1b4820b149228144c18953044635445038d450e720e44187836904860f9c22c4d458f0a35145018d5791e21a7446f88a70c7d3556121845e9aa31dec6a84d538c9e1cf26a8c76b0eda154c0d680829a9f32244f94a499492281c1c8830f06d2088c1058b2b01e21c7447088d9118e23b445488731a9e069459e4d4f92a6260c0418d4f04621dc26a7c6131a9b16e46a5c57b13fd29261c8830f06d2082c38e88e1118e22a45248b8113e5292648f898312a60c3c1c88b2b06d2088c1108cc10d2a1a7450186a714020bbc6a589c90e3603c43268a49134617341c288e3112a1f5c46c88ed10e6237446f888f0b7a128c6a481b3023a189401e855709bd2926326830f07222cac1b4822304420bbc6a58107008e292412c8a5704da081a6a5c3e11462115c1e680b3034a05e41368a490106352c03586870cd9352e27984fd00d6005c1f28151079d35263c1845e94af0f541e6817d14ad305e39288e1118e22a460b4ca9817232a26a3c2db00de1edc4064d458f0a1dec5018b37140d350e03380650d2535062c286050e9a2f5c1b7c5e5054a05f4155806a86cf0dbc3848366991312b4644871c9a7f1c84644cc890b7934f620787589a7733945174b5996b2229a69cc60f0c1a01aa69bc6250a7216d269ac44908720da256dc71f15b6190a699c3470686061c0754d31883e04241b54c6f8c9631ba5edc48f0aea2f6a466c8cd0e0534be25d861e96e300e45b84d27804a00a42d64d2593ce27944f48d098aea2fb266ac1f5091e1e8a5c2c2f705ea2752545c48f170a2a2a653c5290e91325e29486fa982b0f9c3a64b7783ea2ddc6634c1392c6020a5f7c17d0bd92e766098ca719092e4617b8b0f895a) (ReplayFast.packedGroup 6 0x1dc03d86189b2b153c25b4d93975e277c6c8cc4b13b9363e50a8a191b1b1a5c32d4d8b8352056a6c4c9c11862278a6c1c07d0d9135f62a986c91adb01f430e4b3d804e00941a3461b8c560c2c38846178c3601fc30b496780f601dc30e49638dca1ba4336495f8b0e18a4388495b835a042a4abc47d06b5254e24c84d8929f125c26c494d835a043a4a4c34506960c2c101404b811e012a4a2c92f132601aa4a0c005000e0c6249ec9a501f6276a49cc30d0b121c4209bc0e5026d23a6008830d11d124de18c803700720d9a47ec027004a0d2a47cc217119a190c2d9c5b306b523b64cd839b138523a606f88e7868e0d14150820291cb126c2d448df8cda0a6433a489183e618ca311c62311221b7a46bc7831af9005e495801691a7247c46948d192262342467c92f119d231e49988c6917b249c45e48b7923622da44ac90f112922264838888910b242c4424881922e220243fc92310fd235620a8b3c8107240c041487b920621ea432c90110c900d60118034805723ec015483f803220fa026c0271ad9012e011804c8093008c02440458046012a016c0870059010604380408087021c022402d805a010a020c02d008101160168044810723f4041400f801e020a006c00d0105002e0058082802f257c00b48d392a6005a468c949002d233e4b18016918f259c00b48bd92b6005a45bc94f002d22564a28016911324f400b48859282005a440c94d002d21fe4ab801690f724e400b4865926e005a03cc079002d01de03b8016807700ec00b40398072005a01ac035002d00ae0158016907f23e400b407b80f6005a01bc037002d015e41f8056800720fc0014815907e20523f2c83f0fc901be444806e90bf222442f47b1917a1ec23cac8bd0f291e4645e879090bb22f44324859917a21723c7c8d70f1d1fb646b87ec8f9f235c3e747a991ae1ea2421c8e7116d210647388588fd7239c3f547c991ce1f223ffc8e50ffd1f9e46f87e6815323a4054483391d22202417c8e9105d1f0e47687c2901723b443f47b590821ed2404c841106511b644a846c900f22544424805912a21ea15cc8c705710a46463829083a3231c0e8470391aa1c0a401c8d30e051f9e46787028f8b2344381446d908611b215cc80b05711f0e40282b88f7f201c15c47bd90120ae2148c803052107463f381d081531f0c05447b58f8a02a2037c7bf00dd1ec63de806e80af1ed402b47af8f5e015a3cac7b100ad000e3ca80028f231e44001478f8f1e000a654c53100d520ee34e883a94ff00bc53f4a2b806228aa411c091104502de05b8ca89a2f163468b4a8f80762a3a5e5c783179534ae2e08d2a9af71a5c57b4d79875e360a6b7c3af1add34c61c98d30983b0dcc60e42dd81160b7216fc08b05bd06ee04481ba81a3007406842db81160b6a0fcc01f03f1040e0178102843f00c410f44938042124a021c01b0085010600d80408acb02342b2404580360112067c01d019d35b614a8d78988f1e046c24c2187421f025ecc781188d2f363ba8c2096f700a45e644b7807612da25ac03b09691276014849c809b00d4026456d812a15b22b7c0950add03a601280e881d7009407540ed804a03b2178c09305e1012601a8048809700d4025426584fe09920e0c0910381042e01b810a821b00dc0864229807208a2087c037021d03be01280ee8413009c104422b807208aa113c039044d127e014849e893700a424d44a180521282103c027040d080e0138202840b009c102436581220d9255dc0251af523ae2908aba91bb00a45ec475b808e04ea08ec11d0836281c3ad88dd16f9209e2b384d88eb7260c48f83ab0eb60bbc3c28d7c8eb7280c3c0811d082a276420d8a0708021a743ad88eb11da222c47888df104e0eac4c1891f07ce2dec3a689c90be20bd43ea89f31b0635b25bdc3e716f61d2c3a687c11a8614c4100806a96f70c245bd48cd91d223326c3c6850e9535f61f3882308c1237647888df11ba35f26c0c1bf08c135f638e8a049aeb154c2a386fc9ae71bdc2a486fe9ae310045994d6d9346359e1bb8a6a916b231c45a4d5f830a18426aec0470279351656f8c4a96bf199c2f6481b91be206a458c8e9116123160bc845a91531c4c3b5487382fe0f3a411c74b16be1d32344c6870d1201aa3ebca330e951ede13683cc88271edc0374243853209e208ec7d7140a04744f984130752268c1ce89c9048627645fc88e1118e22a41b982f51a8a2bda209c7d7140a104c08e89f307ce116422d82ef0366280c2b1871d11ba237c44786248827104c6b6463b856e0ad41ab44138fae35743eb8a05023a27cc31d83a91346090c4ec839d13922fe446c88ed10e6208c46e88df111e0bd41b983b3130225442b180fb06b20d6c15986250b7a06dc25484128c771f5c502811d13e61c7447088dd118e237c462888f0c76158c1f386dd0c4a0b446ba463b8eee18ea0bac17506511ece02b88890f65353e2bd85b4914f12b446f88a70c79224646288c7112135260d1845e8faf247c4c183ab0f021f5a451c8a311da22fc61e4a6385ea03ec1bb835b08fa16f23ebc3e70e961d3422c845b053e14c40c2806a8c771a74503411d8486276411684b90c760dcc1d583a9073a28144d189c9023a281c3918cff045a090c4ec84b90c760dcc1d58a050752268c1ce89c914c6047450386950d4e)) (q (ReplayFast.packedGroup 6 0x123c2458999136a171c39d837307361eec4d846378be21d243a6867707ae18dc2ca832c8b6f16dc3cf8dc70eb223c447788f51a462e845a888931bbe15ec2da85b9155a26dc6df8a04955b20cc55685f30b32174c2cb861f0c4205b404c846b0a1a02340198d5f1b9626ba6efc9b9141a36fe6df871e8b6f279c4f88915129627144f485f30eb216dc2ba88f115d220cc5d0889d18da175424580cd018a065a3cfcddf140e27fc4e487590af61e7a6f0c3ad0e75377e2b98ddf141e272c3cf87589bbf15cc6ef89d3135e24344a189710eb217cc47888ef11ea348c5d088331126165c63685b50b72174c3108491091605b404c8d5e9bbf1c6c6e487590da627026e4c5730f3f372c47742bd8f3e0af429fc7130ed90af615e89e713e224544a58979138a27a42f985750b6e2ba4419859718da17542e9848b019a03140cb8805168223d444587590eaa18840ca853f056e1f7e6e48148832f16e40cb88cd02920be43c787da8b6f279c4f485750be625e44a58875111a23bc2da85b90c3e18843ac87550a72064c15b87970f62219c3ee81670baa220c6918d250b2e12e4248869d0ac9059e0c980a102ce052225ec143028a21d4446861f0c4206cc285853703761f343ef87e10b6e116c22f88570826294c23583d705a213b413082918cfa0a4215ec4bd13a627244d7890d128625c44e585f30aea0af457488330b2e17542e984910916050c0a38d5f0b6a201447a8759077223326afcb610a7a2334181878f10b61ebc276867d11210af64e485750be621d444688ef0b7218845d780f103660af44e144bd85ee12f450389ff0af623346af4dd98e921d341fd8a329abf27fc2bd891f130621d447785b50b722ebc25180f11abe276225ec2f7097a15d46ec89c1119a17cc2ba8875111a23bc2dc8621175e03c40d989b1057b1c541ca845f06ce0dac15e8ddd8622089a6edcdd1175d376638d86d29abf1c541ca836b0e1a1c3c1888313126e375c581874d1abe116a6ebc2ab090214bc29687489ba719dc3a44db185ee0cac43680cd018a0f5c1ec878f0e9a1ebc2f88db08da715d417b85f30da621d444685b90c3e18841a781931ba60dd41c087cd1bab17543f388828f9b064c0a1814703761f340814dd3811a07d42ba82f70fce200c381888315f220842ea85d318da21b40a1850b01960f646e6c1bb17e71e543f146d38aea372a25eca0f137207d42b984bd06e60dd41c089db134a1c5439d85c713ea123c369887517d51b4e5b08ae90c72165c33b8bf2897b15cc0fa8987124626144aa8dcb0fea21d444688ef0b6a16e45d787590eaa03c44ed840b081215041ca879706ce219c105823704720b4422f845903662c0c31285090da612f42b24dcb85ee23326dcc5fd1b6312442cb479f8f3e1dbc34a8db1140a26fc50689ef13a215d417b876d0e2e32c44f04db18f3e1dbc34a8db1136627141c187210eda238438b8a79196627526d8cdb1136e27fc4e48db3870615ec17b8a249b6336c44d7871d0eda236c47088d90e2e29e451f8db5138623e617e88f89b630bdc6a64d9b85ee0e0c5124d4d92762ed2590c8e1042e2c8249dc57311991e7e6e3893b140a26fc50689ef13a215d417b8dd113de0bdc2f981f5132225846cd8db106e60e4c4d580cb0f3d24ee6e3893b13ce252c4bc89c513d217cc2ba871d1982236c46c88e315d220cc5a08adf112631b42ea85d30b721d6430f80cd018a372a49dcdc71b6635341b983930e42236c46c88e315d220cc5a08adf11261d643aa840b081236e417b893b137215ec6e0493b96ca24ec6de89fe927724ec0658c8c927724ec4b48dcd1349371e50d89f1141e371c4e94d4d9a9a28144df8961132228344f789d10aea0bdc6d88dd18fce23c26e7c7df037536c617b85750be607d43ac840b081236c41c08dcd0fce223a6e6c5750be6187c310853b0f621f8c0dd816702da17542cc8d23110536c63ac8dcd111e223440d88331b6221b26e6c2f70c4206cc22d83d710da2adc40b4d4d9a9a279c4a5897913d217cc2ba871d1982236c46c88e315d220cc5a08adf112616642ea85d30b721d6430f862102da026c6e5c197029214dc15b8dc98fb2289a6a6cd4d1b7e26bc4dc8dc785ee37162bd8dc38e3a370646688da9b7f0e0c4e489cb0be615d438e8cc111b623644718ae910662d0456f88930baa1d640a284091b71353639088db11b2238c574883316822b7c44987590eaa102c2048db905ee35344dc8dbd8af623326dcc9c9128625c44e585f30aea16d42cc86210baa16e42a0816d0136044c51387c9019d353639088db16ca2b1417b88d915be1d64204840b11c6224c5a088e1163607d419383d707b60f6422d845903660b4411b823d041600c4043836701e236e46a64dbb8af616e26dcc62116d217f43f74db39b6623c45a88db78e3e36d66da837d0706270a6dac9af06f226c26d9cbaf0eb227644d889c313b615cc1c182f703ea17cc39088db16ca20cc1938db1876a17526d7c2fd06ad36b613486708a9f151c2a784de94af09d452b4dab925a25844c88a171356188430f81b9036e36a62b0855d0fdd369e0738da587ea0d126d1c0fb0b7936866d089b1070e26726d0c37f06fa26626cfc1a30381367616382cb03c9366e4f089ef175e286a344c6890cd93666040854b11bf19d446f82769b2f) (q (ReplayFast.packedGroup 6 0x2aac4364deb8b0a18141e4899307762f2c6258a169bd307d431c4de78c0a1d341eb88f1103607d44364de58c0a1d343a4858507920ecc4b7888786de0fec58182ab0a5e17b46f285ae90132024067460180ae221c3004809876620244cb8bef140d20264048d419a8226da1b7c74d0e920dbc2f44d41923e260c0fa8bcb1406313450081979bb21824305819690130bdc1d9880917dd339e2a588ea901318143a683d719ce2f5c63a813f0eb220241df4bef8c0a1d343a482a50b0a0f246a08bef030e01ac15585ed1bcb02b46c54bef854a161430283c90b5616bc2e0852f093601ac2388bee91ef1a645174809901223da6f1c5ff0bfa294a6f0c383159f0bdc5674ddf8656164e2c986349ba31a745174dc787022bbe0658aef17fd36fe2bb857914992fb62ba85f317d936ce35387569887101c6214db18c6a289c28d8a5291771a0c02b88ba9b371c7c570cae1175d357e2b186990dad33265b08b650c6a332419545818b022332692c215042228a2686c4131089157e2fa855f0c3d335e0d9845c959f0f640f88326957b0e544eb4aad9422158c4fb4a519126187a4c3cc4b140525562b987ce927f062c3084923957a1d52484c0cb11db17cc2cc485d85fa1f3a42cc715159d1fde20383588f9f1a9c68647cb91de1d52285cc8513bd08364fb891b12fe0972067c6170766033c106850b13a624344a1897113a2272c2bd871d1982236c46c8833119a2d0456f8303060a16d42dc87590a82066c20483b90bb2175c235878e8a170bdc2858a0f124225544c289231372261c50681f50706139c46d88d904ba2d845b28adf141218cc19387590eaa1ab433d867d07b61e4620584090fdd142e17b857b156e23642858a1b09ce2702285c2f70af62adc46c850b0e3a26fa369c70d06d5142e17b857b119a23bc3aa8ab711b2139c35383ba89cf0e0c38f43bb925e264c12e8a1285a7044c310420d8b220834507892112aa248c4dc8987139607d417b825d1412307c478889b0fee206c5f187e70afa15fc16989db080e0dd41ab835910da0cac10780fb07b60ed606887910f950b4e0fa898512421c6c38a8395097a1cec4d28a59070200fc626863310da08e411e867b0cfa0f6c1568a5105b90ae638a86d2841b0ed4200857b041a274c4d7875911e223bc47988f517421f9c41988930b6a16e4179830305fa0c144e182d30ba6187c2ea850b02860ae2169c5f70bea0ae638a80f112e2250c4b9890d121e09741ca84bd139a1cec1b6899b0b82082c07c89c7094a12a43c785d90f5e0b4c357826105710836200857b0e360bdc55b8803119a1f1443888971116201440388ef00660af42dc8759069e24cc4cb89c103ea0eec3df85f11a72174c31085d504c609f4273846b09ca064c0a1814714a61ebc3c78a27041a07423dfccd70e911ef638a85c50da70e6c39d43b58af60ed44e986d30eb223c45d087e70b720bcc17e80f113861c541ca836a8da725cc487840713861c541ca825d139a307c4788ba10fce16e417980f106d518de0a38a46876b15ec17b83b5138225bc48588cd11de09744dd8b17189626f21dac3b50c6e1b4a3cfcdd10eb11b4e17b857b0e362adc40188cd0fce21c44458805100e2094477883100660af430f86210b7217542e987590a72142c0d98193069e050c0a3846b0776098c1de83d707b2116c22e8c0b06e60e541688413149a278c31d820d0f7918de17b857b156e225c31b44bd8b8a37821dac2f70af61c6c55b8803119a1f1443888971116205c4028807006616e41a78637057a07d417b857b0baa174c31083b5065a21b4089837306ea12f231bc1f50be2374c31945b78366117a1ddc933132e097450a42d586d60b2c6ee42bd811a0224312425d9bb2183c30681979466040e581874a819f0af420085b7019e279c48a894b136627144f485f30aea040c4f783830e422eb446d88d909162ba45a08599019a03140b3c833032e1752081c4010e26279c4f485750be6040c57488cd1a4a16645c280cb133e0e6c2e3873a8207320c34a89e913ce15d42f98875111a16d42dc861f0c42040c5e98b848207064c29c89e713d215d42f989791296245455b880310d2201c69285970b3217542e984b90922122c06680cb018a059c3ed87dd0f9e1e3c42c885d0f2a1ec4081821b09da159412e82d50f7d0ede4c3800f0016003443f40cf819e0edc4db89ff139236cc50243b78ae60edc4e889cb0e3a236c46c88e315d22d0444985b5155a16e21dbc573076e26e46cd8a0c876f0bdc2b985f3076e26fc55b88031116236440288070c421c7c5fc85b90baa0de43e643b78ae6366c36940cf8802033c4db89ff139215ec17b88cd104a10844ec829186ea29a2067c4010ae6033c4908955130a26e44e581f505ee2adc381889710d2205c31b85970842122c4ed83751b62083c4168356819f15cc38984010f3e26bc6418695019e233417e8bd31385033e4b88943121a17cc2b98875111a22942da85b90c3e188429c8193019e21a44378af9101617542e98143028e11ac285880306060edc1dd878b0f1e289c42d87af09da0b4c0f98290819f250c48685990b2e0264089816d091e122c4cd80cf138e171c3e3873b149a32ac476479f8be615cc389871b05ee1b4c466880310e220944468af90c3e14e449f890912da15cc2cc85970196) (ReplayFast.packedGroup 6 0x2d8446c82f703ea0cac05e87e3141e0bdc2bd8ab68fc716143028c370fc533a62c286050b552f7e1c08bde89571ac42558ce9172934fe2be85b4992b022c36e4c8d811a36a25f9cb41109d2b3e17b893a958b15cc2da481b8ac638da3d8c5630db9180601f85631c4101b6067878100d914ee29d85e489cf1e2c716406d89ce01b45ba8dc91409052e2ff80cd18d901b627382f700da052c5068dbd11dd08ce2fb87b082eb188430f8193037615845f9414b96ea139a036c0cf09ce2dd44df8783142e01b44d586050b0a23cc68088f114ce226c34e814b02ea27ec2b184ad0dba08cc32241758b8632520a5c9ab1322258449685850ba21644478881b05ee18044fd8563095a23c440d8acf11ea224c4798d011742052c0ba8625032616f2300c5c30b5602f464642d782e218920bac2d71c561474300414b91ea224c478881b05ee0f6c0ba8c27065101b606784e716ea16442e889bf07021e0c478881b159e1aa408885850c0a0f2447a889311e63404477882f113601b450b8acf132225844c9892d05ee1a7456282d70cee1d3c1eb8b03077e14240a5406d942e04444c8892d00da06dc6d586250ac21802562c991125a16442048dab1c6618023f1c3831bda37a41eb8c348f63050c2ea450f8baa143c2eb44e7819e1d542738e168a8313b42eb44e78eaa033c2738e2e8a7706a42f644e7819e150469f80cf0a821d6471c83830812102c27388db11c62d445b28893158a373c15e853b172a1ec43f181bb16d3189428a86208a832cdc71c8bf911c6224c46c8b4111b62d941c187590eaa0bdc6d8854116d216f40898c8c9b632fe44718893057a0e0c5fc88db16ca1aa45628b611c2a102c6d84d3f870634fc38f88db11c62d944498de1057a2b147184e3582f602b40744e318eaa1a8c3ac8409081638c26e7c7590812102c17b83db02ea373c1944e319c6a1ec40ba87e31c6138e63c1895c82eb0bdc0ba4e378d3a1b5a2fac5f50c3d38d63ac840908161d5435187b10fc60bdc7188dcf07b60ca2719c51d0a3237a20bac3db02e938c60dd8da90c4907a60f4832a8d530bdc1ed86a89c5f1e0c34e89bc9c2f1e0c70b4e1587063852716c40b0812289a715c6210c3e06ec28b8bf28fef0bf43fb4e29880e290e10b8a429c4f147c2b64e2592e6002c007800d1129388e67689e29b9f0af46fd8621082605b46e74e21895a130a2acc5590952130a64acc950b512aae55583289c3f00344424e1d801a233a55acab51221386e3538a128fc31f8451381bb0ab2189200dc01d00361fec08d4099813e02642dc453b8812102c29d4d3f806600bc69f89609c3307a452340a18afe02842dc453b8e42236c5b28acf14a614ea0a5c2f7159e0ca43ca809b0fba052a29dc8f1111e1f8429d8a269c2b2aac6f0453b8a7606ec3124c0f819a0cb25d2c579018a1662404ca790f8916de5d28b94819f0ecc067880913a6243c4b985b71392221e30287490e9a161444345b7935e38544e885b70eb223c4479889b14ce34044b9890f178e2f2c0cb8c0f0cee273c4e686990db208bc5bc4c4d939a1a644e749438d3a273a2dbc971128625cc486890f135e1004205840713860e545e38bcb032e19dc4e789cd0d321d5462688f311ea07cc680889305ae1b642ff82d10b6e188270ac71d11b22b7c70a44878826289c6f184871be61e1a243c0c90182302c243878a9c2b25cc4878bcb032e273c708cc4b1399303e4b9890f181e2f1a705cde317fe37ce2bb85790f1520760ed827690132024067881d0ae60bdc4e0899712662f1c33b894583ea2adc62b481d903a25144df8df3198125164a2881d07060bdc7058755132624bc6ff8bcb178e285c51986991425382e49d88ee928b207470889451bbf1c8470588da9a83021c045823c928b3854200840b080e10240fa8ddf172a07d44c8896105ee104c4a28e0d102d25164f08991132624bc49682f71a822b3c436832b18160f5c065850913560e4c22d8459037e251414f8bc69c2f1a7450b4e1583ea377c3ac4e1385620ad411b4ddf85ee23c4477889b1036377a708c9bf1be62d8a705cb6516c20bdc0fa8ddf9bbe372a243c577090e165a6fdc53b0c3d207640e8dfb07020dd470583c518ea25dc4b587490eb22b0c2e3867711e225fc0fa889b1c09382e17b8dfb07020dd40fa8e0b181e383e44b8e0d8ae62ada705c74b0e920fe42f88a5d1946382648989071236371e2e38ac2903f0c94636481d9bf607d46fd881d0cee0bdc40f874d07ae2dda40fcdfb103a207c3ac8401175e0bdc2f887470ae6371c701845b036618846e5888c903f19dc62c481d8e961d241eb83f90be20f144368a5d103a205c40f8b1b16822b7c4498759175e100448983950c4206cc22f82d1046e082c1b38e0781e237e2702c48f0c71380e1d6839513393806247859c9bff182c5e442d78db21b5c16b8da89bfb15dc3f34dfb9bee37ce485896f179626f434c8df29bf315cc2dc4df79b921d526fac5730fcd37ce0cb89ba9a830bdc1ed80cd0651202606788091a8137c60d1845c9bdf003c00580389bcb00fc2624d419a8227045038a1b0c0a0e0c3a683d71bd935066f28d409bcf19fc2b086d69b6307d466386b31b6137962c28605079237946f3838313260eec5e58a171bd707d46264de79bca379c6f286050e9a0f5c6f58ded83ea))))) (q (q (q (ReplayFast.packedGroup 6 0x18540414eb187063ae2465c009000e001418c88cf1d1a225438680610046009c75d88db11c22d8453c8eb107060de448588d105de3acc326830f049e246c1058223091e190431f82770c62232c45e4eb1800e00140048ebb11c229e446d8b610e1a018401180271d623af4177864d049e246c105848f0c8218fc31888bd0d2a19dc33782c304ee0c3c1154ebd800e00140048e8d112a3aec46d888516ca2d8417981f50b270cac2c988cc9d63001c00280091d1a225475d88d9147e238458d88db16ca0bcc759888503ea0c9c1eb8ebd05a208dc0048007000a22143a980cf11020c3c7584ebd8012001c0028eb3110a1d4c74682f308b210040678881061e29a44894eb38046009c7594ebb8012001c00283190e3a233a75cc1f518b53ade0d781a907a13ad602f8063150a184c3084eb385de0962520c009000e001418c88cf05e603ec1bf8a409d63085c4894ea9875e1cea753c3ad0e793a3e2478bf488ff15cc065847f1909256e5d88c0086331c2418c8af50632256c2f88e8f1d5200240038005002e247c64788b70b8e3a9c4444c8f8ae6323a754c91f0e121dfc39c86491d513a3e7478933000a001c004895b0be218142e0887f123615ec5f58875174220cc44788f10ba6138c3868009000e00143ea875512561a5435388bd1d5f1a143364319800a001c004895b05e61c3c18c86051a4e170443f891b1d5b15ec74fce7b17d50c6648f857306e617c41798009000e00141d688891d3e0e8444a831915de0e640fa88849d4f15cc1798009000e0014466880310ea2be46428c0111a20c1c4874e9f8012001c0028309061e225474e89129d1f0014003800912b617c47478309061e22544898e9f1d4e247c74e83ad120d3aa6651891a9d4f3a7c1b98e8f061e244c4ad8005000e00243b9870905e61c3c3028d270b82171443f891b111215ec07d8c8510fa20b41ac840119f21daa74fce8f061e244c4ad8005000e00247538309112a1dcc38482f30e763a7c30285c10b8a21fc48d88890af612b45f5837701f621f44168359080231fc3b54e9f8e12017c03186110c2618542ee808308521dac1f382c707a13a3e002800700121dcc3848e9f0ed61a544ad8ea70e1e017c0318e8f0c2a21fc308857b1a4e17047544eab842e2212754ccf512353a3e0048005000e256c7538d950ee61c2474f876b0aa60bcc014802300c6020c30c86bd059618142b7891f0ae63a3c466887110ea12b46fc88b701e2136c26c873506cd3a9e38487730eda3a7e20d84211d1f25047478e9e9d4b2e940fb81ef1d470334750c4910916291a74fc3a111f93a762b98e93990a297c5ff495b92b61e047494e9b836618824adc70f0792001c0028009060e2254187891712b624cc3c0885915863a6c2e5864f00d93a6e3c087490cee0e544ad830f0e1e0f2448f8007000a00241a685731206018402f80630222382474a8a1f1d3617a443f85f317b93a6e38786170c3a3a662a585ec9d2b009401181bd021204ca4adc70f07921c243b987491d2a2f4c1ca842110b22b0c3b586e10aa6256c74b8109024a020c160845e9d2f0094011836702660b2c0de808292b70e54030805f000a256c6cf85cb06ce117c32782cb05e13a563b98e939d221d32747c94106623a3a748c007000a0fdc1f383189d1f2504746c3f711f93a2e4818009000e001407d8359105620146428df90af6234c5f7887e99531c241a283430e961d3407082a319513a260fb86329d0f0e9c742c0e5068916ee2dd8e83988a190a740c4af096228a273fc3fd07fe01aa54cc74b0e920ff41ff8a989cfb2fbc302874d0e920fbc1f8852f00d539ee4668874921315d44844e7982a617b2739ce7309061c541b983ab1cf111be23784b69cf3278c17a899512ca270410b81f50c6a225c4508a9d147e1e846c4863f06b608e425684b10c76040407d8e2e9ce70eb47394e7782fe0f4a739c7070e5a26b4739871513c603ec17a83731cee205c51f835b042e0eac4e04e778e2a278c17a837306560eac0fa89c09ceb0f3c14b83d49ce702f406585ad140d39c636b8ad70e3d2c4610b8b109cdf2d1c1e982c5048539b63858e510c6139ae5b088c09c7f38fc7224e698a1a124a733ce3f0c61399617c87e6948b07bc5224e638c86082c1b4836d085e042a730c2f91199397e1c7836895db0ca457685989cbb0e7c3e04e5b86b20acc1ad4e59817e0bec19448df8e1a237a72bc00d001e00da72ac57b17d537b61c18dec9ca7009401485b09ca3120c2d44e4f8aea1752726c0bd1555392e0658bf915032a041944c818ae63202435c71f0ae621aa724c573136d391e263846f093539160fa8cf29c8733744de4e4190522e5e5cb8c4a9c7f29b43e24e3d9a021b5a71dc1f5047132560468c949c73102471bc6a50ead35060fa8d409c6700cc01785ba9c631a643ab4e2f88261e940164e2b8aea233270bc05710cd303e17b83db181d38562fc85969bc321243d74ca19742348c6508df89bbf033c3c08dde95c7101c5714ddf8fc627444e980cf0f06373e66e89ce8423084431f452188e2148424d47e3819e1e043f144bf895a12fa6e4c57317d52fce2da8bf3097d36c617b8ab68fc701b44e08a1b07061f8c6ef8a069b57158428d86d6894b129469f43b581320ed261bc0bd0b5d1f8e03689c114360e0c38f88db16ca) (ReplayFast.packedGroup 6 0x8ac00280170a9a154c34a89131206017c20d8917143e0bf43b38cff8ae2002400380050bde25062bd887e8ecf19e401180270fce2adc18c88c311b2242c36c871f05a20cc61b9824e86331a5c65840cf8ece17c475d88e31126002400380050632233c19888d1060e22541878917019e018474887771282349c31081b319fe221474b845d07ae37b274bc2c105e133fe75d88e311261d9c2f880050012001c19888d11d222f4c31081b31d960c1c4a0877719fe2384680830f019e005c38680610722116c22f874705a20b9436c82770cf219cc45e4e9199fe3aec46c8adf0eaa24ca67fc6950012001c002833111a20c1c06780171a4e3afa3b3c767120e1c3c1e4891f1d7623645a080050012001c19888d1060e33fc4998e071d220e4c5e989410aa63a5a748c0050012001c19888d1060e349e384877712821daa67fcebb11b22b7c3aa80050012001c0678b2f8d3a005a3b3c70f0792247c75d88d915be236c5b28009000e001418c88cf066223441838895061e245c179838501961aa4195832907ae0a2c3a7874d0eee24cc3b3840b88161d623b3c0050012001c19888d1061e245c06780171d76236456f8e390cee236c5b28b610632233c183889511f600646468e710d46349a1afc777151d0cc61af834d1d220bcc3b3833111b228fc67f835901f6241c75e8ec1165e24ca760c7090eee25043b645158a26145444e4e0d82ee05cc6364cff99fe24cc1af87090802344a693c90111f63b0267fc009000e00143b3833111c6224c46c8b41019e005c387840d080e103c4408309112a3b342f88cff11a6349c3ea88b70b8622247068c8499ff002400380050ece0cc446d8b6516c223640678017120223ec67f86a31d83289c2098009000e0014067801705e6240447d80191d821a0433f8ab7181637cc06681ef06553b361a68e910012001c00287670662236456f88db16c2033c00b870f120223ec1e4874f123e19dc7608a271d8b1a8c3aa4ec185e623ec00c8ecc86bf002400380050ece0cc446c8adf019e005c386835f1266312c45e8ec11d8a1d0c765866d0ce6154c16386c89d8b0d340038009000a3a4406780170ece0cc446c8adf06be24cc46d8b6105e61c3c48088fb00320f2448f874f0cee3b142068407081e220418488950eaa1a8c5138ecd956e18cc0f78df29d8b00240038005019e005c3b3833111b22b7c1af8b4f12653b063b3833111b22b7c1af89330eb200240038005019e005c3b3833111b20d7c4998ec50cee236c5b08ec105e6240447d8019081a101c20788810612225476686a30bb22adc319863108d207bc3c74ecd86be24cc67fc76719fe0cc2762c34d1d221d2a1afc76706be19dc76243c3878609da765c00900c63b2a762c34d1d893b2e2a585db0a053b1674888fd8eee1d2a3b3c34d0012001c00283191d8a233a1afc34d0eee3b2c3b389411d220d7c47e4ecb8eee002400380050662238c44988e11a020d3406780170e121dac34a86d905a23a44765874d1ad706cc6b54ecb9d221172761c0fb02313b060048007000a0c644678ec10e4a23645a08ec311a20c1c3848ecb0eee2f4c4a0876b0aa615fc2dc80f101ea241c1c98e969d97001400480070632233c76080cf002e1c94763c8d915be2cdc4994ec1800a00240038ec311a20dcc18c88cf060e22541c28907004a008c38e88d916823b1c09980f11d813b1e471889311b62ba47638373000e00240028ec311a20c644678307112a0e144838e950706242c06780170e1e00a401281b3024a3b240418ecb11a616bc2e185f11236158c3134ecb9206017c0308063000a00240038ec311a20c3c1b98319119e0c1c44a8385120e3a5450f870f174a17c42f9887f1d3217a2764c223083a0d9a763c0050012001c76188d106e60c644678307112a0e1448382f30e1e00a401280230b5a04e448f80f10af2031438e88db11b202a45a080a09d87002400380050632233c1a68ec31d8b0dcc1bc890f1d2223f2761c0ff066223645a08ec18afe16e275fc69d12653af61cf88fc819f1e0c0674eb5881a18ec3ab4e0d8e1e313e01480250012001c00288cb8af615cc43f8c4f11a5033e46583730012001c0028319119e1c2417980cf12660d7c35e86bb010610943b6861510fe29062bd8a2486bf1c240048007000a1dac200835f1282244c1cf8a411111033e0678009000e001418c88cf11961ff43a4874d112a19dc74883911d622212564c32b0b0318bc2ce40cf91960dcc19888d9019e247c1b9833111b20bcc70643318012001c00283190e42233a067c5f10012001c0028319119e232c1b982f3120223ec00c8adf16fa181443f87590eaa0adc06786770e8e1a1449387210d5a236c4718ab716c2160444985830c4206cc0ca845d144e0bbc3c5888503d618ca067c7530e9636141988e91122e0e4406748cb800e00240028e8d1196234c56489330632233c01480250e1e16bc2f8871d11b2238c56f88930eb2188420081b308be116c17783e7019e245a564ce8d128200940028009000e0c644678e8d112a1c2417980230ed61db435e86bb0106068c30a81ad10fe04cc2bd8889156e0e1456448cb9d1a1c2446589331d6a25043b5876d0d7a1aec3718d490105250620d842112813ad646589330b221c2402f806318ba1d247488eb508422f4c3b586bd0c22)) (q (ReplayFast.packedGroup 6 0xdcc067890111f60064325864f002e246c2478a970c620a3433f8b3d112a07bc1928c2d0b390d0638e88db11b22b7c5678373000e00140048027019e00941a088950706242c5748b61120223ec00c8ee312761c0417d82f9063a0c7c31986350b32147424585ff0f1e1ebc5df8681002d3b8e02f8ee1880210843ac8932959f00240038005186622541f38acf122d3b7e2f28edd8aa619b276dc1950eb13b66113807d02153b5e3c087389dab0b241134ed38596089a2f1c5e30a053b4610583709d9f0bec4664ecd8efa306a765c3d707ce21b448b4ec19766230a75fc3011d2715e44664e1981f637e2610c4290799247e161866e83e307c470c44a9895216d2489c48b0f1d232e24788359ba618c23b3c5751d25017e4658005000e00241f3805f125e1e043a685f1004e308444a8913123e1d9c41a8888923f0f9c3c0874d0be2001c0028009004e308444a8835120e17142e3891f129a246a41ac2f5019e0024003800506ee03ec74e88d3005221fc2bd85b910ea21f44168359106620d275ec217095a298a66bc7850c921d02487c64b1d65017e46580cf004a009c02f890f12070f841a4405f9226232c0048007000a017c44283b307ce07d41bc82f50e3e236c5b2832b064e3ae40b98901003219dc14783dd10721ecc33f892b0f871e0c3a543c9881e03dc1ac405f845a244c465805f12660024003800507ce240c44483c912561e0c177874d0be22fe446c88e315be224c3ac86210802335a1e4c005000e00241bc83b30e3e23645a087c311a60f24642402980520094745c60519ff16142d749418eb220d62ea8401027e0f3a1e4c009000e00142b883c90c0a25023e1c3790e3e238c4498b5b11b62d9457488d905ea240400c80cb1c960cac1458cff0f8617fc2fe88368f872b7c69e828b1bf61f0c3d288351a4e06e41ee4d278c4e047c2b180428f8728fc48088fb003236fc20981c5038e103440c863b0f8533fe065890100322f9c2cd81770a3220de1ee8795106d240e48983790e3e00240038005075233fc00b805f1266244c1bc82f50e36240401280230032009c47088d914f228fc5a08903026604e40de8d2705ca020c29a8e8b04aa194434e8b790c7a170c48f84af1d7729fc6fc4e8b800e08aa693c00711960f9c48980cf0046009c127820b06ae10041e682c3045533fe46583e70046001c01382ef177e093c20b822a977f1e0c5df490391b228fc46583e712260de417a80cf000a03c41ac8401079e069408748cb9226017c48b88cb0012001c00288cf000e00140048c33112a0de46cd893291970014003800900be24cc48987811866225448183771195240e48189070ece171c2e2891b123e31462f98ca29207001400380090f02244c02f8933120621fc5f7891f122e101c17e85730f3d25363a685f11945232e48b840705fa3a2a3b3c025004600141d6813d0b3f04e40de810e8b1f1c1c39d44bb88ce13aa031c82d06b501863bd876a80bf0184489877700be33fc49788a9097600144a6891300be33fc4978007001230cc44a8377120e1d9c693890b06e6008c013842304561104127405f9226018425d8005129a1ddc00480071866225417a805f119e232c2b887070ed6100421184250106184c2c78063111210f607d8c511909018e012802300c61d342cf8139087a04d2031c025004610dc219813280bf001c00280091866225417a877700be018c389876b0802106c21184250106184c7458907097a1d9c30884370e99232e0038005001230cc44a89130052009439188db1196344e17a88cc897701844898025004600240038005004e12ec44a82f50eee1dbc2008423084a320c467810f19fe08ac39188d9147e0d5c1ac821701f6242c48383a9049e11040994c4f8e0e1da250fc4b10c791b6e08085b88977033c0128027068e0d2462784330edd018648980610976287c4878009000e001436d88cf019e00940048007000a009c67f834706920e741cf83e1110a222448b8721042e03ec17e88d9147e0d6a627c0cf004a009c1a384490691287e48980610976001c00480050db6233c1bc892785ea289236dc4250012001c00287130ef61db40d681a30ece2224642887910fa29e441680fb0d2a008c0048007000a009c36d889505ea0ddc1ad820b042e242c1d582550c9e18f4256891a8ecf009401183ad02651b6e0678025004e287a25dc9130d2a01840c786db0976109468946db920200240038019000a1c4c4678cff0afe15f439088e114f218f431f84b1145512ee0048007000a18544a040619226018435e82c705961b044938c4f0db61a540048005000e005c4898767097624ba591c21706fa2c8c38f4e91919a22946bd4ded87ce0f32619c0cf004a009c6194cff819e0dcc1bc8cfe9a4f033c1b9837519ff2cf44874a1f87420d1a36dc009000e001417e8d2708362202030c0830d7e249c003822b0012001435d80170a9a154c34a891300be018449787130ef61b6c3b68cff0836056a36dc77b0e261db420d891705fa12ee33c8023004e0c643f388cd1cce242c46188a5075618f412a864f049e246c16884bb0db5018604186bf124e002400380050d76005c030827904561a5450f8c4f12261d9c693c0cf0012001c00282fd05ea220448783e10799313e2b88c4e943f020c35f86bb00c601840048007124e) (q (ReplayFast.packedGroup 6 0x240600288bd007200d443d8b8900d6005c151829f0d321d5c4788b2316a22214198871e877300143a38531049622f443d83b9171201ac00b82a306860dcc38f8d4511b10ee63a385f10496183c305817f0312234c43f8e6f068a15d444083730e42236c46c883315be393c3ac83b9156d092e002887b14660ffc34280170d1a19dc48080051236243c467887b14660ffc0c4834506e61c94002891b10f628cc1ff868b0d1a1a1401d803500f6236c574891f0be2183c52e818911a6127c2b7887f068a0d242ba82030496165c26d848f116d247e002887b14660ffc33b868d0d0a240400b491b800a243c467887b14660ffc34280170d1a19dc48d89018e9a1ddc480491b800a0bcc43d8a330d1a183c52e88d310fe15d46e1490f800a21ec51983ff0d0a1a2c3468677007200dc01d8079006a01ec55388d1121e1dcc3a6860f14ba0624469849f0ade21fc5e78575122e0bcc18488df0d2a2a2c46688b7114a136c31f864f1d55245e1a28349074a080a487c00510f628cc34280170d1a19dc480c00507fe231c03b8039006e01e448088cf154e0e843c0874d030a062422d834512170c242184901800a00e401b871d11b2240456f88d107122df41b3490191b623645b08adf12023744440490187fe0c24480839d04060d240c4817b0e9a10fc518490198061f0247dc00500f2090c5fb473f8922122c52244ef8c0a16143a7873f0b5d11b655884af09de11b2448c789097e23ec48044bf8c66224425f49019a4a289c11b828914a523ee10a8e130c7d210e07c85b88f1307cc25fc1eb148d04660028039006e0bcc17a82f711a2220438b8788819f07bc17c832a8107108402fc39106cd00a676a836a8013032c00440258c961d02011c7750ed500660d2810a8013123c5798c06800f3b4431f40058012001c002802300be0e544678389112a00941c888851d7207d438e88db11b22d044708a7916360e4c44480291266020c00c887e8107017c041861517a5020e02f84210e2e00240038005110a033c08583710416382431f82370ed61b443be892a8033017c21087170af6398446682fb0b7203e402f80cf120223ec00380190b7216d40788e8106e20aa411340298012001c002802300be0e54467871d11b22d0456f88db071222541c98889120223ec00c87590eaa0adc014887f0af636ec73085b501f203d474040298012001c002802300be0e54467871d11b22b7c1c48895072622241c8888503ea009475c88db172a2d8431a851b11c62d6c5a088e114f22d944808019010600a407c8edb191216f46fc8119095e124c0638de0810700240038005119e22544428eb903ea017c1a6890111f6009c01480830c7e1d5c10a8b2881071a7404140298012001c002828f065e032c0144083920223ec3598a2710861a9c0fa86350a361a0a013c7531bbd008e01180270f0624aa013c009000a001c02f80830e2a233c38e87171d8d008e0048005000e017c0418715119e1c7446d8b6516c2033c59e88950e2e24cc01280271216008c59d8016804f07d466386771d961d2a011c023004e12fc177891b182e093a25fc64d1d650d0625f822681070024003800501063b5c48788ce8107020c0038005001230cc1a0805f121e24bc32787810e76171c6ef8e6311023a54595490f804a1c9446c8adf1682243a041c05f019e10845e98083035a0daa041c05f019e10845e9877706d21dac1658082921f001c002800900be033c771836b01e236ec6fc887f005300a446944bf8596247a1a0c0250012001c0028341119e1c9446c8adf00be033c48780f1097d243e1a08009000e00144678c89123512fe770836a8683246c012805f019e002400380051d1a225425f88d30682243c7318e9516560dac48b84210fc53a5600380051db1398e02f80cf000a25361b4836d083e042a487c009000e00144a644bf800e00140048e8d112a123c25f888503ea15cc603889f11422be441085970be21e04765874c897f123c00380050012243c00b87810ac612fc31886770e9217c42b98aea897f123c44f8abf097d2d265a483289ca7155c26d4acf896e136a483c6770be22f7241ac5f110690c963ba876c804b00240038005064a234c56788cf06e63a3444a8385120e0e0c4858023004e1c7447088e314f2224c01285c31cc6246c1778c18804b00140048007064a234c56788cf06e63a3444a8385120e0094011813d1ad6394a5e1c7171785398e01180270b86246c32884ad1a520952567c3730012001c0028e8d112a0d0444483811216253648780170682001c002800900be1c54067894d0b82246c256802910fe15ec63e85b50d3a21e44998a791cc5253602f893b8f022b0a1a0c05f0f021ef2192c93b12660c944778875068224bc5be8ace92770c9443a8373068224bc02f8715019e108449d4325800e00140048373068224bc746889500be1c540678325126610843bd836b1d2a22241c0890b129a06b43b64e9580be1c541b980cf08420da43bd8e95129a1dac704c0071da5253602f871506e6033c21083690ef6088c3b6876b0107154c04143258ea6001c002800906e60d044978e8d112a017c1a68325110a0e0403688810f020f9c4a68e08864b017c1a0892f0e2a0dcc1928ed69dcb1dec39c4acf86e6033c02f87151277381c1b54325801200140038ae916c2) (ReplayFast.packedGroup 6 0x5723efc71d11b623644718cc1175a20cc56f88930922123c72787591bf6187c0cc82b7146d05ae2eb85d3033205ac3ef4e8d8e9a1d241f88a5c9cff15d45124e7d91f60ffc3a64e6392ee0034005800f11a1395e3c182ef0dfd18e6010801f0c71384e75f82ff0f1d382638f8a83105137be2c28e9917ad37664b5800d001e002c4444d9785ea21c26b8c5610bfa187a4a6c70f0e0e25326a2c18701d134fe4e389cf095a31f4451c6971399178e105864f12fe192c4c788a30e5e192c02d805d0d261ca4039807519061dac210822b002a077431581db0cea178c38848a38cee1a54451863e9a73024c04782530e6a093a699c3d70802024c04783e7086610844bd8977170a21b41ab81e703ea082c127896e98d7119469f4a998ae216d2002c005153130ce0028e7c97ab001473f4bcb800a395a3ebc0050fad0976002825c86df00141b74197800a065a5e3c005178d2e260028dee910f00144434b17800a376252bc00514ad01e600280788d1300143444077800a01da01bc005006d01ee002807a8073001401c403b800a00ea411c0051045235e00288d69613001469c4b03800a34ca579c00517a929760028b8894b7001458b4a33800a2c0a4b3c005179524de0028a5c80d7001403548fb800a28ca442c00514b51bb60c5817f07a111467528c6c82070014387803b006a21ec081867711f6365c49b84510b82233c44280170e3a236c5b08b3b0b5e136c43b86ed0e992216002803b126e365c22885c1119e040c33b803516121c7446d8b611676136c2958d4488a323ec4b3874d1ae2001447d89670e9a1c3c0818de10b5e00e449b8677006a1c7446d8b610c66079c57980e7112a331c442825308a20952579c0050e3a238468088b7020619dc43d8b891466005c63588bc92cf001438788fb020637842d788b71b2e21ec6198187066e005c51980e9117a171464f88ce926f365c47d81030e1e259c2e085c50e5e378449b874c92cf00146cb88fb02061c3c43d89670e9a382426785af10ee061c5198af29c1323ec4b3874d020621ec6198650926f16bc0c389369bc314bc24d4c338e1e1a3c43b849b0b5d259e00288cf18661ddc4b34d97800a23ec081870f10f616a4241852f0936365c5c48a33002e2bcc45e874d0f02233c5de88289b2f040c38788fb0b52120c2d58677030e1d343188a6d11c21c746b8c781119d3516002810300f61bb42b74ca98d2e33d264fc71d11c229e46bd4c33800a1c3c47d81030cee01ec43d8b4f0af621fc2f485e50a4a1414519817b0b5e305e5de8b3a97ef0bcc4664bcf8a4a14125a7c2f31b852cf65b086309677120c3184b09800a1b3447d810310f61d3412e8af3854a1c3c3498d43093216a42d785c3126f0cdc07448fb85e6181443f857b11f6370c46748fb800a040c3a1887b0e8e2f5400b86050e1223ec45b887f0af6183c3eb88bd05e6170439b864f110a38fc052889491f70014081887b0e861d1c5ea80170c0a21fc2f88c9e8207001408188cf11f6005c49b871d11c6224c46c8b4115be01ec306856f0c0a21fc43d8d3904fa17c401b803b006a00ac432883f0af6365c6dd87d50c42187c45b81b3032616945718889037232146d488d1061e2f4c4408e39118d2b8e2e18134820724dc43d860d000a1e0408149378e9224dc3a743c3852e0f0a49bc00507ee10e422483e7126d23ee002887b162d090e0be815a814b001401c8037014a1e043bb88cf118e090c47d8d7106cd16960c486110b4e169426c492f852a09da47dc0a50eee1e0446788d1118e23ec440890f95c21c7247dc243014a1ddc4638781119e243c00b83f706121f041a28b75000a01dc43d824b0e9e062447d8401169d23ee002830914620f340ae829514b9092e184824b11f61a6445e4243800a02943bb88c70f02233c487801707ee01e41b9839f071210fc468872511b22b7c5718881061224bc1e6874f0496090a497c005061228c403b887b125e05fc0ae83cd14ba0a541a4492f800a01dc0c480eb0c0a05745188baf11010296052890f07ee1ff43a5824b053e0ee6298869285a7123c5d640a587ee1d3400282d307ee01dc01c803710f6029423083b9060e0db465481c0877300141fb80a508c217c443d82d30fae243c03b8039006a23443a585310d260a8c12783430696221438480bd038204ac0728b6711a6233c1be8c86814b00141fb887b05a61f5c45e892f0802243c00b802b10ca20fc1b983a1073a0e7c1c488cf110a2224468874b0cee0ee4463841b11020bf438f88db11c223645b088cd1a0228fc319863108d236bc1ac822f03d6084c07b80a50db21e3c34d85d885a70014497840107ee21ec0328dff10fe24cc230837307420e7c1c488cf111223443fe874b0be234e41dc88d3118e15d438e841b0f0e23644718881147e224c17e82d306b124ce1fb8932925f0fdc22c845d073e24bc499c1850e9924be00280770381243e1fb8783121e24ae348874a921f1e0c1fb874d000a243c1d088cf073a0dcc43d8bcb10fe1e0c1fb8d3911a615d43a58b890312080c1a4872305e6370248fc1850381246e0bf815c921f21ec3c183f7121e0bbc176874b000a2e244a481890e99243e002878307ee208c230490186f20bd458443b9849622f429883b905e60c24183888111a2101c480860f0c16234c43f85750f9d)))) (q (q (ReplayFast.packedGroup 6 0xbdc17a897b12ee0cc426f82b5132e109c1b8824506d50cc603a807300e21c2c09386690b5613bc23a81d90c5621ec06f8e2501de264c24180d912d60e1438f88db16c218d40fa896f00b6081c02e8c8b0126023c25184c715b6082c12941d9931619a42778475090603bc4c98127056a265c541862d03b2077c1988a550cee2fea198c0ef1326024c047898f0ca60cc47044a838cd201742778ba9191519a6277848301de264c33480d30df31c7454186348cd303bc4c9805d09de322c2e1896b099e120c093870b012a024c039807100ea1c7446d88d916c22b7c31886350cee2fc44cb861d166e3bdc4c783b70cd21be25f8c12701de264c27784830e3a236c5b08631159f19dc56344ef824e1c2c04a808f00ea16bc2d4833b0c5213bc56781270e1616bc2d4833b0c5618a443d80d901de173a331c421132d13be038807300ea13bc1db81270e1616bc2d4833b0c5618a443d80df1c4a03644b580ef13260e1405e871d11b62d9406788d91682238453c8097126a021447f86630af6210c6dd80fb0b6a25dc7408c7f179a2fc4359899698ff03bc4c9871d11b22b7c4c78b3717a6265a331c4ef00e201d430c44ef824e1c2c2d785a9067618ac314887b01b225ac077899300ea01cc03880df1c4a0e1438e88db16ca02b42f6866309de1d3c17b87aa987705641e94c0d977216625f8c935010a23fc31e863f095a15ec55984af12fe210c3268d2512dd2a86386870507220daa32cc5d30cb21d523dfc2b513251eb62bd8bf08cbf05b470b856489871e043a440ef8cbe0f14386870500e601c403a805d01de263c3d685c1098625fc05e833b095a18ac314887b01be02ac71287bf181a1cd4325896f005207d455089768f7f01d403980710f5a01741e2865f09860cec315862910f6037c71280ad0b8225fc2568c8b0e16198c3df85ed112e0edc5a08d4e981b025404986f90d2a1ad431e879b132d1eb6077898f012a023c02e8983175630344bf86490f593036077898f0cbe2b34077898f1876197c397809501263034077898f1876197c39783c50dc21d22629c57319e930ee077898f0cbe2b342b984ad18fe025404986850df11eb6629847b09b519a633485e481df03bc5ec897281df197c07787ad1316034c67947ad81de017431487ad12fe322c25687bf078a1d243b98997157f1a743cd8b828f7f12b4315862910f6016c18d82070cbe0f14386870b0e0a01cc33b8631198e123c4b789831a7216bc105822b0156190c61d839906d629e42f1840111e61d644cb47ad8cbe0f142e08c530c9e1cbc3df896e81df197c1e28935010a23fc02e889f11422be441080ef0986260c55f897f0b8e25ac2b98c01019617fc2cd87ad0c5618a443d8c53012e193c397873f12de1d341c083d7065d2afe02e83c50cbe03bc2618983113e2afc58fc48f19f9130e38585c1191616ba077c89f157e2be444b8a9d0636197c02d8059067618ac10380ef12fe2c7c2e2896b095a158c32184c3041600fc69c896e963f016418d80ef12fe02f44c1848f163d03be2e385c101dd197e3c0865e993329e44798b36975711d424f4b7f82b217b232fc7050e760dcc39b83c50e1601cc038805b00ea01745d5874d0e920f5c33b86930c520e84712865f130616a42d58e6d093602f4450864f104232644b7465f80ea01cc03887050e6e1cec5d5898f078a1d2433b865f132e1a7402d805d0d260e847128629012a023c2c8849f1c6e25fc32784d912de128c6638b7f170538de2b1848f0dae39ac3184bab8e0a1cdc1e2870b00ba2eaa66dc4ad1479197e3828737078a1c2c02e865f131e2eae324897f191616a44c1848f0e9219dc31885731755322e23a849a8cbf0f143a687050e761d2402d86cd00ba1a4c32f84330ed52b8e049808f0416085c4b783ab0c96095a51cc2f505ee336c4bb479f8af61e7a51ac0b5021d07a617c81e8943b103471b45a3827a04ec055810e856b049c38e88d91682238453c88db15d22d843a9807500e2187450e896b1dea0ad4048808f0ae22a645f585b9191625fc07885a315c50ad672886351dde079c049808f03de07d44b782b5095a25fc5d4864d131e2de41d48a38856b2d0456f8935010a23fc2da85bd0c8628d42bf857d056a1ac43ac878f1de3066c2ec4a1d8e3a23645a088db15d21d4c03880750c3a3bd47788ef31ca2044438e88db16c201cc03880750c6218d433b8ef7143a0eda77cc5650c49287602d805d0e9e2f5c50e83ed1c693bde38e88d916822b7c46d8935010a23fc2bd87591b76330446685b5056e03e407a81c91d013bd6039807100ea01744c185730b6a322c241849f11ba165c23985f30bca0eda779c5ab1de31c7446c8b4115be24d404288ff0ae216242c38a990b7221ec07c80f503861d6466082b71d013bbe4b98eed81ca16aa775c4df08de1382774c71f15b623842568a7912fe2de4326898e9dcf0e241a24ee385de1bda770c3fb11f53b6638a864b1da70e6439c4d5187da3542768c6790cb516ce38085b2863f166418f87209d9727544f88c2f13d500a6014836c9d8f004c07543eb84ea19ca1f4c3e907d601aa157c2af1c6d3ace38483cf07aa062c14b806a9d570e941d3804887cb0f940a9818c9d4b172c02484da9c070e847018c0113853a6640388f49d2b14c40c5806a946f0c24742417982f2) (q (ReplayFast.packedGroup 6 0x38941da838306e61efc39988d91682170c4bf84a502222b7c4708853126a23fc526878b0f4a01042ac8759126a024c0488085080238b43d58456876b01d40398071090e389439988d90f7e2d042e1897f094a212c2c881110f921f841da897690972d0456f8935010a23fc38082fb05f21d643aa8a730b721e3c15b8ef0876b1ccc46c8b4111b62d9403a807300e2121c7128753012602441da884b12de1f8c0fa897b064e105467043b580ea01cc0388e25126a016c47f81e7040e0c9c19581c302e60ed2425c5e71326024c0478259049e082c77447e18f921ccc46c8a3f11b62d9403a807300e2121c71285e71326024c048808f05ea1f840f381f512de093c105835706b61004078845702660f5c61b47e185ea024c048808f12020cac1eb80bd08ae33bc09947c98f7e179c4c9873311b22d042e1897f094a164408888e3112628fc46d8b6500ea01cc03884871c4a24d404288ff07520e4c4b7897703ea0bd4480832b02e6026406887c70f9229341078357081a103c3f047bf8bce1efa399c5e71809121e09383f70e9e179c4c9884b130602441fb80930e66115c1b9872111b22b7c46d8ae9071225dc1ce896f08ba1e0c4c7887b12d624d4042805911fe28e453181f303d629f41a480eb015a0f3c4bd8a2f0816121a53ec72111b228fc56f88db15d224d404288ff05e60c241e4897b145e121e71c86a3090d298e33b85e7132602441fb80930e66115c1b98c5a947319dc2f3890b13251cce43d85e71326212c1fb8127147219dc3fe843f12161cca51cc3f7024e1d3a485c1e718bd21ee1fb81270ea6024c048839f08ae21ec1a181e7186a179c638487b80e601c4183890a9097179c4c983f70f3a16440938331131e1c7446d88e116c2340453c887b0d3a18cc5c1863f0db21b5c6f38465055a0a1411782db0ac6124c425881290f7179c4c9871d11b62d841fb86310f3b049c61a47298b6216ac2c3849a8bcf2a7c4bf8a7d13060f143a980ef00ba1e042568ba90b8a1e744b587290bce004c2c4849b18fe16ba2f3c97f095a1714039807100ea01740858a391c4a179c2b885850b0e2a6463e887b0a06201434a88031526304251cc7530126024403980710742117c230840107c21d6421888f1154e299c69445e78b8a01c4085897f095a25ac394875300ea18741e28093012201cc02d805900ba389407485af09360054238820714c60e54595845f02b628e42f388710af60eda531c07312ee08ac5318d3919491ca6049809100e601c403a87150e521cb44bb845f08c231246d1840107c221f4712882d17b30bd46b34ba9953e25fc53e89830f0212b43a9807500e218741e28093012201cc02c805d158625dc4728ba90936161c23885e5076e15ec6cb887112e60bf41d0897b07c211825d4c5b10b521c1c25e8b6701d12396009858911c92b8e00980e8953f29f44c185c11a56263c34e878118ea2b0c4bb85c117522d6465a4a7d80e601c403a8d1517b2389453e8373072a0eac1d6897712de25ac10b82f503ea2a7a53eca7d131e1d4c5ec87811a2a0f14049809108c20f9c4bd8c491bbe193c4bf8dd31c6d29f603a807300e22f64712878118ea34543a98093012229f422f846114720f9c2188c491db219244b7897f03ea383c54b4a7d86e60e544bb8ae305ea29f254fccb7153e18fa72fc3071cbd39462f986209c971a046054e1796b218fa6eec8f1174237e268ac69d131e1dfc68a4cf384b2095c0e9820699171a143a44c7f815e1c4261bc0bd065203944b94c2580ea01742c285890b0e140c549887a97e330dc1944be1926a02145944bb7833616e25a6c091011e0164598c13d027602ac0764adb86d637741b34aa98ae62eb2541c0bd026529ce5a08adf1661215e2c68a7288e711cc388466984b61972277c34701562c0a236c3851c96032c5a6424b836e18820ecc127159d03be077899303b2260c2b9871d11b22d041258beb12fd092e03a828d01de264c0ec89830e3a23645a0857300ba2eac04a808f09b6136412580f10b710cc63c187fc851b11ec25b424b81de264c38e88e114f21c34382828d06e6092c1b6836b0416077c76a864d131e2de415acbe1132d092e1b988d915be236c5b080ef1326049c048808f00e601c44bb8aa906fe0de44c7896b12e62edc099819109de0fdc315862901ae265c218824b0e9d0a3609382b5066219dc3a78c25024e19dc3a783d701de264c38e88db16ca0a3443687aa851b03bc4c981d913061c7446c8b4111b62ba44718573126a021447f80d30c5e0a340f78657113a166c28e80cd018a1ebc605878f10ae17cc236433181de264c0ec89830e3a236c5b28ae916c21c343828935010a01cc03888ff00ea18c431980d30c5618a443d809706620dc44bb84ef1c4a114439f82f50b2a05dc19444ef824e03bc049809107ee1ff422b8783073a194a198c0d30c5618a443d809703ce03bc093833112e613bc32986850cc71d24316c4390e9d13be049808f073a093a198c1d9130624d404288ff08a21cfc2ca817714720ca215ac0ef13261c3438280730416077c113822b048a3ba4331836a83b303bc4c981270e1a1c2c3828095011e01cc038807500ba13bc2418475191619a42d580bd03b218ac43d80ab01b2037c4b58e25070a1c7c46d8b6116ca18c431a867703ea1d3c4b783d70652) (ReplayFast.packedGroup 6 0x24c389805912d601cc5e6805b159a2d0a02dc09302de265c0398bcd00b61c4c077871100b225ac048808f00e201d456682b9146a04d203ac09302de265c0398bcd078a1d2402d871301de1c440388075067602c439b85850dc2179a039c09302de265c02d871301de1c4402c896b032201cc25e80b080e7024c02c896b075a01cc0b7899701261c4c02c896b0e761ce405ac5c70ca901ce0b7899701260f143a4805b0e2603bc388805912d602440478071075e1cec39c81330bc602d4087842106d1016e04983c500b601cc19b8c3500b605bc4cb80930e2601644b587290ef62d0a394c05b00e602f402c896b0126337c4c185c712fe15cc74741d794de21ba039c05912d6024c02d83a7061a1ca4048808f00e2043c099405b8e5225dc0b7899701261c4c1e2805912d601cc038805b00ea38943b987490e9a19dc1eb84bd075a0f9c4c18b4d12f6171c4bf848f0f7e25bc0eb87aa8f7f0dd40fa8de90f3b2b944364729812605bc67589968c77114431942b583aa080a129c3ed0e9d024e0b789970eee024a122caaf09b1049e2e185aa812b02f41a540939326024c4bf807500e601c40c88e25048a25bc09387490cee0252122c05912d60ea40b7899700ea01cc03881911c4a30740938253048a02f403a807300e238944bb82f50e3e236c5b28b4884a705bc4cb807500e601c40c88e25183a01644b58091011e35dc09e80f10b861c944c188d9168237e2122c16f056906460b78997024e1f22069c3a30b8603946ae4093932605bc4cb81270e9219dc049896f0fc602560b78997183a3ae2049c16f132e049c4c980930e9219dc4c7856300e601c403a80951306034c7128c1d0e4a236c47088d916c22d946808a3f0dae1a5440a40d3812a260c09387490cee01644b583a312162f9204acbbd024e232a049c16f132e2f340938095011e1c7446d88d916c22d040c8897f0126260c3a486770c6218cc24180d30f7e13620c8c16f132e2f3438e88d91682236c5b081270e9219dc3188bfd0906260c31d84ad1531016602c8a6d11c21c744c9816f132e091409387490e9a06441eb867700b22284410807300e201d41fb83e719d638944bd8b8510da2ddc0f3896f07561eaa122c05914da23840b789970e3a1dec4c941dd882612c46d1408588361daa02cc08500b2263c0b7899700e201d40938bcd0eea1d2433b809312fe18c4241863b0ae2161430c8cf9189d024e093816f132e2f343ce87750e9219dc04a808f00ea18cc31880d3090612dc26c4085824e01644c7816f132e2f3404a808f012625fc04286330c62034c24184e10c9a25bc66387e2810b05bc04289968127260c02c898f02de265c5fe80858cee295202ec465092501660b78997024e02144c987730e921f2433b811102de265c039807100ea389466386330c6225bc0f387ab00b20e640ee40598126023c02c805d04a634e4327897f091e260c39488e501d107764bb848302de265c38980ef012a023c0398075041608ac122801503ba1c442b884b701f6136c5f485ba8f571c4c049808f0e721cec2f1824e83b300443d5419180e601c403a8ceb07ee25dc1bb8e24810b05bc4cb819102de265c09387c902de265c0938acf00ea01cc0388e2503b21a54042871d11b228fc46d8b65102b18c4241816f132e049c3bb874d07ae0f9c699897b0ed60bdc3838bf083b302142c8871d11c229e4680863f0c7a379c0ec8cc70c6618c436b86d903ee11942b182ad09261f86426881505b50216042869502de265c0938acf0e3a238453c863d0946260c38d8111012a023c5fe86310fc225fa042c16f132e049c04287e392e61f261fb87770e9907660b781d9132d02164c1871d11b62d945748935010a23fc06580cf0f9225fc5fe848f1c0219fc3408c2c8f931f2438d8111012a023c3f186310fc3120c3f047e38e3604440778095011e19dc33c898b0cda23743f0c5cd09b11f264c1871d11b22d043dfc5731a051eae0e98b028f3b161c24b863a8e670bd41ad463b8b520cec2d745e78c32313a2acc1c50c65121e33c8c5e82df01d40398071090e38943a9816f0fc625ec4b7873311b62d846638677024e0f261f3874e876b1594634416f8e66236456f816f12ee0e4404980910eb21d54200869d1a0a117a0b7c16f15c21cca0b7c97b045a01d40398071090e38942f38993076a25ac1c2873311b228fc4708d0111b62d94049809100b6017409383e70ab225dc17a83c90f561efc22e8783131e05bc05e80cb13061e743a787c90d2618ec36c87e103ee0a1c193463b8e66236c5b08695184a2cec2d7416f8e66236451f807500e601c42438e2505ea179c4c983b512d60e141e488e311262d6c4708d0111b62d9449a808511fe0cac19481f70f3a1f243f086d90dbe18ec6d485d902de05dc3d48d268fc324d404288191a8d1f262ae86a31ce11efe093843f0e991eae03a807300e238941f3855912ee0bd4049809108ae10045354559812602441c8841508ad0ed61da89830e6623645a08adf00ea01cc03884871c4a15cc6fc87590eaa29cc2ac835503360adc17b8be08ab315cc6e08732876b1ccc46c88e114f201d40398071090e38942f389930126023c02d87bf0b8625fc1da8373070625bc3d585590386081c60c47ab968215fc5f541d783ae081a2acc5e7132601d40398071090e))) (q (ReplayFast.packedGroup 6 0x1c4278bc4011e1d3c561838bc09e27162c2c6807a8c5b18b45e34f1184861d3a787cbbd0eb223c444d8b510e3a3c365098829142d2ef650d8bbd1e1728544148a189df702b477d4f0985fa3c1e2b983189e0b162c2c68078899b133429384a08f6b03ec3da4d3b8d4e34ea781ca151432278c1bc8e08950f2a1c6174f01859a0b143374eff835e069c2f54efd86223ba407381ff00d53bee0bd815a9af7274c4e78c991af52e065c089fc9def133c2d54d7b939a35ec4e34ef5827204ec0c080ec9de715cc5014ef18d2e2c8a777ca330e9d3ba65ea8ee187120d0a76ac57313cd3b2621f843b0df53ae61cf8e849d673acc37c8e1a9d671d5c478889b0c693aae37c8a1a9d4b0e946774e95874a0d0a747ca190c822842746c4ad13f108a611481e4972f2e5c3184e818d86155273ec7190e2139ce1a18349074603aa736c2f506312b861f8806a86af28ac1ab43e987d22b82735c1a50166043a734c78b0807100c2028a269abf00346af4e4d883a117a713c93707f2182c46a841502ae116422e8393038124ae1fe892a92070c24481407390ea20940394e1f8b0a37bc47585ec9c3b39342d7451f892a136c28f84809c1f01f403f86c69c0308041a546378f4e01020a1c1430c6d37a646e84da9a071dd46814da987260d9a011c6bd00453666216842f001d360e20a83ce9acf0afc37d4d5f8016003c4634d39883e1ca41838389083a260c1b647ed8fda1eba5aec50117b92c0e23184ec82372c0c0758065040500fe1c3803f0e4a2d7408d4ac1870e00fc5604d3385360bc2696ce9d196e11fc2ff85fd03ee20da695c57310e134a629887811a52117422c8185075a01ac14c836507a134a6298829f00d605fc37683cf05760c54178868504f1349e1d5845908b60bac0c2806a83c719c433681e304ed3496212876a9a3f03841a246f18de21ba41534d158aea17cc3c347f98b0a2f5c2f2815309f201aa05ac7f9016a2d0a3dbc3ef0f6d341632785c107321cf24a6c94d044200e2681caf319c22baa67dc5c10c9234b2575c74b0e9218345ea479b8be62baa1dcc3f70e120d0c3a587fd05460ee2320c6a70f36190267cc78104b933be0fe834299d71d343a48ce18d1e2f5266fc677187909c6138800c99b70f4c0d3815c996b0fc41f7806a994b01fc6c14c7f882a0da263ac5f31419016602c8ee098e3016474a4c6980b23aaa62dc0591d65312602c8ea4988b0164746435f80b20d7a002c059000930ce02c8c3297ab01645ea47d780b21f5a12ec05904b90dbe02c836e97df01645f7419780b2065a5e3c059178d221e02c8886962f016458b4a5780b2295a344c0590d11003602c800c80170164005400f80b2003a46bc05911ad2c2602c8b0890ef016443b4af380b22bca52ec05914b9296e02c8a5a951f01645474a3380b228ca4b3c05912cd24de02c893680930164024404580b20112035c05900d523ee02c88fa910b0164442491b87a60f340d3891a986f07dc3198c35851e0c9a616c6850ce1181e02c86070c0601aa612c70f0b0e16241a381fd006d30761508206983301645ea874b05460d22609c059001e3872608c0590c2618546094a7b99a229ec1ac43e980b20fa2602c2a505460d2a5f9c0e1073e25225f8c05911f619ba5f4c0590b1601ac49b84f50bc92f9602c800f1c3d2d6634e8b5916f12f8630185ec97bb19cc33682c704ed2f4602c800d0016003c4404bcd8cda19c43158bcb858a09da5d4c0590c12182c5ea87d69713016473e874896e301643c08196969b0eac5a689c70c9e1e043a04b4d87562d244e98025139e12b434e863d07562d244e980251932273a5a4c7131a3d00961d5878500491ed62568d7b188a16f20a0c01509fa09e2061ca530f16030c0a087b49677004c08547df998217cc2ba869d0fbd262e0d2898a95c3054c1e94acf8c9a22b2566c37f13852abe02385cc953f10942118e2495330ebc6ae45438a86389a549cddf138929f61118bd094df101c531c8cd11de1d7251dc39506d128e62b98395075a0eac4e1899b135e085c6428c450c7d28d62478cda932f271417e89c2932707d44d9498f8bde17940bf815a931702cc0ad498380b2002c5e548a39146273a4bfc1e704160b44128497b8a86147c2b7497789161eea404c80919a125ce2b988710e0612c4257882d0f7525be216896b8d821daa49ac573095a123c2b18bf2925f0b3436348ff896e137426f8527093d23960fa8aee9197011c12c48ad808e095a43dc2cb0bcf01642f3478986361e22013c22d004d01b618d806c88ff0bd423f46c58cfa3a22361c6c301021b120b3c57b02cd05d615e81748f1308b46ef401f803e1e2239fc01f0e7d212e0198e8080db1d4c036481d8062349223fc37708fd20660448cfa902b154c6cc43eb8c560faa3f1c3911d911f0e2338e688f7f1c4c73943c3858620720f0c1e107851eae0ea892e8a8b13742a284e0803302cc00c472980b22dc22f3c00d1711178e257863c89df15cc0788a3b0b710f1617e88cc867723cc6808d5e866f0fdc3e1419195d222720b7c0bf065504d676086d681df0ce438840b18e2e0c3c2138368812700440744091860e2c0c27780110051023e2e785aa80eb0e741a140738b663212031c063115901c6389877b097901660b7899701261dec02c405b8ae62f7202cc16f132e) (q (ReplayFast.packedGroup 6 0x1284326849f002a120c13d8f3b059e00145ea86f103ce18d2167cee91e7d08162ed88dd01da14b424f858b08ea17bc49b84cd1756391c1e583ef1e9a055c10286530d86155400782e1059d08162ed88dd01da14b424f858b08ea17bc0ab893707de12842668e4707961934102874a8dcb3cec3728aa91f0618d2372c9bf19262742102c6e51e9608127a0cbd51e813e464db821713b13d2e1338f4a88eb11d47c7c781178d3d3e7ba8a1888eb03b42ed896708ea3d3a544c3ef15113e361838f409dbb32d41e845db8c0a03b223acf8d08ea005407685db14963b747b3800f0c2a3e3c5ee82970986258e4b1874a9f1f09b449b4f8d8cc603b27c5c3a10685397e38a8e5e9f13280c4ef847f13513e1e1e682bb08b13e164fb89bb139a28044d3857300113c46174845c81db03b4238858b00260f242f6853b1e211e364ec878d13453e0e4e481f5136d2e5e5098a170cf22e5a102c6f1040a0f325cbca13172e285a167c267059e0a9a7c0c58b0a763b7c7b3800e997f277423f89a6845332fc1144d59862a35627bfca230ea93bde35e877d1ded3d7e01b803906e60de41b388d0964f312c34c8b269cdb39144d84d8b9432270473689e2859f090416740ed879203b26bec30907c23ae2097c349025e0d0a6b6ca79185d130e3368f670d9103b6076866309851cae0408d6c868f17942f6853b1afa362c30e80111ebe02da150c7090e560d1c1508344868f1c2439583469efb26bc65989c29ef716147ac8e1f11d63bee03f8efa8f6b27944f6899f13aa1ed44f54f7986920d0c1d380ea99a71c3c2f6853b19a53dde1c98d9f17851fde07d87f68bd717ac0ad858d0bc937962f3898306cd2b4e5698de49e532dd46c9407597aa01d26c9cd931e5227aa7baca2319813dce5118b62844b16341124f7193da01b44e74f6f93d601b44e64f6d816600da7b5c7070a753da62b98a069ec73d8c3aa4f5591b22c665118b189e53312c4f647898f12389276fc4ff1dbd0b8e13482e3054d38a617e837d1c513c9601b803900bd3b7627f8edc87170c1c1c583429e0b19b46be85e49b3b32144d342258e1e1c1c1b885e7044a00e2462c17d11892db65f589d6844b1c3c383822506e1253617e88708fdb2fac4f9475f8e1e3674782427181962eea076c9670ebe1c2c2c288dd04e201fc03e80ed0cda3c94364449d8fda07e2138c75f0b0a127c034806711ba1634385866301da19b4339827117b903b63af85850cc6163424f8067093a133c3a4874f12ce120c79283f70892113c7b480ed1aba25345b64f258cc62b1a791c2fd13c11d7e331875f00fe14ec4758f0f89f23bba5decf2913a91d7e3af866312ce19445de84991ddd33c60558036977b198c46e85e5158e3c925b6cbbd1e1e3dac2038f228ebf198c67889670796120c3288653099e3d5424f88dd00ce17b40ad898b0ebe02dc38c8bbd00be082c5118b6d0ea91d7e0ad875f0e913dae4ee8e4113bd3da63a78bbd07ee377c791427182b609c42a985ea9ecf19b416386729ecb0de41c2899c9ec71a747b0c9df175e27b2792cb7b093e237403380690bda14ec6c580111afa3c927afc671010209da7aec3a902713d6e10083429e4b19c479282769eb317947a985ec932f2e144cb4f57880e27627aace1f19d23d4e0d48efa9ea312bc2da45b38b66190a474cda10e3d167e09e88e90b3d3d263538a2e99e3179467888dc9def0ba437d4d998016056a678c5e51dee01fc475475f8ebe02da511c69d0d4e28423b1c3a106890f2e3b18c470795198e2968605093d0816184820487971d8c7a483cb12ce33c433143cb88ea11c42c586731e02288c1e585ef035e3662331c66312ce3d3e2f884831e1b3cec7868a0310522802786cf3b15523c327a6c26d0ce53d2e2aa800e9e93198c3028f48840b0c541024f4996f6198a7a3c7130ef62d9a7a2c34306960c340754a4386fa290a7a1c71d14353d061a48343071a03aa79fca0513de27442b9889d17630bdc5d84f3d8e3a1d5c50d4f398312062c1a4476580fe1d9278bc2cd0ed13ba66ef89e71daa2eb2759c3071dd13aae4f38a0700da27226d6cbd11c4a01b46af4b05960a227218cc2fd063136662a9800e8ec71d8c3318d990bb636b40d786050a5a2dec5d58015102a003a6ccc6630c0a3ce23b1c6630c0a1d8a6b3cbd506892b2e1668d668ecb020421847638cc614b424188dd099a2dec5d584a10026162c2678f350bde06bc3b187650c3a020449d84308ecb1d8c0d789370eca003c2a98f1705da34623b2c937057e0b142008a33054e079c7598eaa8ec7162c00a80130ec61d943098d990e962f545654f3b913e29b457c88e10e3a22745024f3991ba2dec0098f351e6f162c2f74f3582fe069c0ad4ef78b0a17942f485211df63bda540c9f113a61c7c17b8a809b5b0b346d68bcc9e67002c2a58b7f8b1a2dfa798ca1b1e421c7a783cf3113e228545038a191382274c4f182f71e0d3cc67848b8500da27ac76a89d513660c644f64f09939e27144e189cd13923c244d74ecb9d9626ca797c9ef1436009c4df4c4d989a274a796cbd506913cae5d8889c8037006c4824f299daa32144cf4f279bbe27c2792c0810c39264e4c989c49e4727ac72089ec9e43278c1bc89d29e3f0e8c1a24f1d8016005a78dc8ef0eb132fe38a8cbe9e33085c52747278e4e) (ReplayFast.packedGroup 6 0xf9613684cc827b26344ae89cf1352280c1c28bf901962f9c46d870115d22d942c9859d03ce1cfc15386a904da27b209dc9670ca2194c02383a90276285c09e81991425091649b874305d611620ccc6791efe190459388f104160b4444d8c03049d053616181db045504f609d8967142e1a7406d89d11322258449686510ba204f433b868b11f6059430581bf048a170c502857318fa197c25784b113de054c1f286f1017a27845fa80a910ea22946fc8a7f16f102a624882f50ae6197c5b0863303ee1cfc3ca80ff01521f746fc814d1742066468d42458276036c4e8813d0cee259c3298651142e1a7402382450ea904f64b386530ca2285c34e8047000a04f42e18a050ae6197c4f783c908eb0f9c49b82eb0bbe233c3148474827b285c34e813d1f4e28143e5c573079227bc32fcdcb0f9504f650b869d0be218143048937140a15cc63e84a309b2155c4bd856f0c3e152444686711b9609b44f7413b99ba259c329865101b604ec67b8a1082770ea409d83e71466016430484f9000a14cc269856709861c2c3a48f59089e357209dccc1139e2574494898d09721ac4359813b0b861c745018ef311b6236432f8b6115d22d046dc8df90e9e19dc47d8c5f0c6205940fb873f14a603f4513413b8d661ac44e7895d125226341d48047097204ec3a7867711f605940df813d01c6280c38e8c5f11b6236447181f716c22b7c449863109223e4a09dc5f10c0a280c38e88d911c62d044498e071d3604ea5afc7010b31091647888f31136299c68082449633161409342458dae155c34e8cb9048913d647d874e87d3153436440db92ce194c7e18a170d3a13d41fb839d1e8a1d3c06d8a131a862c643e0838b068627bc4f08cd31f8a28ba06dc39d07ee2d7c1fb874f0cee0e740f381fd0c66225c56f80db0b16163405240db87ee1d3c34688fb0d16036c1f48f1513de28bc4f044f59f86259c50b869d0ca2194c1d1804707ee13d47e0874f1426350c58c8e5d07160d0c4f78cd31b223f1627188ef11623b4258cc67703ce18cc58c88969f87259c328865307ee0e747df8fc31e8a1d3c485871d0f820e2c46c8adf1b253f0e1fb839d008e3f043a78d43121639741c5834306960c34669830b01ca02944bd88dd0a4a11dc34984d905d63884095822b0592115a7e0c39d07ee182449b820105d638847598343061608ac16482c308b21d0c1534fbf87ee259c329839d0ca213d47a2874f0cee317c0f38b5f86861c3c1fb834306960c2c06d490b8cee242a06dc3f70e9e1a2c47d868d07d2036c7ac850101490fa60a98b5f07d13d161ce83f70c0a24dc30582011e8913d61ce83f7008e13d43a78f1f11f60c1c07081bf031a39ac6bb44f589ea0fdc30489370e8608041758e2105c63acc0fd822a9e3f1d3c78f80e111f53ef62008d50975315bc26c44f597522e220f2c31702b213341e782c504da106430384f4809b0134127418384ea0792068c18103060d1204fc09f01a13eee3c1875108c206fc52e4fb98b863bb27dbc38513591ba63a686e90e9d3ed618a83d28d0f054c2f6854b0d0d37c60d78df08d0f1a1c1e74c2f85ea07d41ba8c2f0b26229270fc2c5079d2bc65788cc695e7099c1e6417d8c0a2bcc645874914ba21dc0be8e1f19fd3ece45788969f6315cc4ec4faf996a105c22e459396c22d942c94fad802203aa54dca9b11b538861ce8201049d021e04680871c413eae2568da29f530c3c20a8ae0985716742cb80cd1855233e13684cd03f6233a7d3c5850b5101d60348201061201d204ac1e701292d7600a862916b907ee0fd826b054d0fa618483e900d5177e38585df1e993e9649b82ed1c4d295e315831514ad3e8e1f58d5909f232d21dac05714a6219c1da4a1f8d62287a1dac3b5144d1a1e20b841905b9180e34384f90ad6126430185328cbf1c74471889311c229e446d8ae90be22eb430f85131f46197a5f2c00b17c93e8e3588f998a7218f232fc5f1126e1664310861f04fa197a570cf990f6e2b827d0cbd50e9d2dbe5b782bc9f3f104c31288630ac93e661e783cd02a63e6210ac2151f3b1acc31f4f9b8a3a18c27ccc26d00d53e5e01980310c853e5627c85329f27015c5298867144e159476d86249973120c65c8004856b0a5415a4f4b909a124a79dc6a713d53cce6fc80cd02e92ab65088aad0dad3ba61b98c931b4136465118ee9145e3642788c3f70e9d3ba64f68a2f13bd391e45a88f29c7b26ec65989dc9b5303d44254d83820e00da649c0e1069530ee38e88d915be3d8a609c9c706f2275a5a3c9c906f22762560c07700f20e246f24a2d87060e1c4cd4963939a270c61789ae91fb1a7436c46f1996a176a372c5631c791b0e511875687c70f8c14c83cc8bb70c3c6c144f59e66215a266c317187511d628084810cda154426143cb8b1617a42f2815309ea01aa170ca2d00f50b760058c12859f10546d44297882e3c4213dc413101a0b72076c0ed143508165a383d3058a09e2076c9c113fa278c4d68217158100167c785db01da14b424f89370be2120c10280051e1a292c14b88fc800b128424187750c9a001437242058bb62374076852d093e162c23a85ef0c16004c5d585f1090608140ad807f04f6130c786427b8bb62374076852d093e162c23a85ef0026182c102815b00fa24dc5d585f104f6292c14b896284f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17aa0adc9670ca2194c55580a902b61ddc1b782618eee221c11685f1126e3c341fc82611e8a011c7e0426184fa1c7446d8ae90d2a17442288ccd0e3a238468088db11622ba45b088d904c218ec4e6426189c6196c32e86d90dae143429b826108eb11d416d463b804226244ac863b14011eee1fe896e89c73bcc6d889ce82b7259c3298aab0152056c234c777073a0ee43b4415b8152056c3bb836e82b72aac4b386510ca602a42f88605126e18243058b8d0cee1d1c3a182a3053e1dbc3b4871d1e1a100438b88db11b2265c5b08ae91162114407484230f9614d42348373168e1184319891f008e093c115801102b617bc271881f139a36344e74469947e00845988db108d2319c4a889810f7627625c6c0a90eee2f1a598cc6713912c6638b842d0ee11146010894b13da25e44f389eb138a114424344fb80fe004c27d815b0bdd2aae52280a8950327644e18bff133929163bb819692ef14647cd496f84020e2a485c38d021502ce0598d170bde148c2f44901852a292a0f2c1e505b523e64cb88cc919f0e740fe834a912b0e746b343c59de60f144ef488985d6115a033c0670a6217aa42fc9e71f2236bc4ec478d9f221e3242aca050ae627bc17e88cd10ea20944c88961125a3cfc55889769027236451f88e114f2236c1be88f88ff31c5c7664087810e25f23f8c9e51daa2faa3eecaf713e51f2e6cc800f18c11e56216876a8de30ea422f45df8e2e25ba273c9c5120227521edc6290a023e0209ec709068903a621286150edd02a64b380a91432286c329822d0ca204f450a83db140e161430284e713a6177c6a186f1135a0e1470484830b5e38d40748def0bda004c5e746f18b0a170c58c85a9090614bc7bd8f030d260c3c20a83e28bbf02a427389d312ce194c116813d07b6281c302858514361944002874f07923e9c2d783d70b8602f47db8a8089cf02a44b38653045a04f41ed8a070c0a286450a867914360fdc1ce874f1a86242c38e83430f82236c66988b109c6363a1edca19142a1a5c33c8a1b12ca24c44ca871d11b623842438b6115d2340453c844f1e161b64527848b050a0b6c0e2880d101e29343f58de3174a07e209ec0a912ce286450d8965126226543288653045a139c4e983db0cee23ec0b2860b027a281c2c285df135a0e145fc8c5f11b623840fb8b611a02113c65c85af1c6a2f5c6f7861d031e323473886df0d3e351a2efc0e3163104f638e88db16c204f2227ca791a021a8431f82ad0db10f6e00283db0152139c4e989671436194c503871d11b62ba45b2844f135a032c1c285df079231cc54046878cfe1bc460545df93a626b41c28a070196033c4b28931132a17c4304893717ce1674519827d0bbe36fc24889f10d52302a227c4e70152286c4b386510ca6065c34383a9008e0014777874f00ce3e5422784d316611bc6067832b1b7e18bc2cd4687943224dc13e8a070e3a236c57489d30be20444471889311b22d044988f691e6616622bbc1751bf10f9613683e51496231a273c0a91f7e286a1ecc0c50e7d061e33f8c2a827b087c17d8e928277079427541038c0a16143a6874907da2f5429785251eb233fa06dc3d9050a21b2054c9670ca608b406d813b027a285c4e889ab0d3a02a45098103030e28142c28b97183e120c4778cff116238d476884e30bd911d625d81e590be204a0c3c679132225844968641183e2c9c47882ad1136348c362855905b6382c407410394262584496822d0be2181449b8a0504fa19e43208c1f164e23c415682db1136348c40685591b7e2ffa054c13d12ce285c34e813b1356036c4e8899112c224b40c3867711f61a340b280590152281408189ef0cbe1d542bf857d11e223cc44d8d010c66379c52241038b0a182c3fc815303ca1a1c2f683150a02040a054c1650cee1a744c88961015227bc32f857910aa087a054c0cb02ca19dc4c88961125a17440a985db13c215cc5fa8c85015221d21eec8850e99061e002818707b716143028cff07923bbc1a3c4f91eb1061e09e8967142e1a7406d89d1140a061c3e5421f8c661cfc3184187827a28140028967142e1a7406d89d10ca611d46fb89ee827b259c7ba89670ca6194425c80db027a19dc11685d111f605942bb81870e3a1a7446d88e116c2340453c8b8d0c6618c464a86d91b563e5c5c18b7903de07dc15680570f661ebc232884d0fe21e3c249821f018a02a20c3c9670ca608b406d813b027a19dc47d81650aee0d1c4c6892912ba26a45fc88db11c2236462f8b6114f22b7c5a081ef197218c41ed858519fe38d40c38bd71bde17b46358a1f0c3a199c75b89ed1b961d642bf84e687b719dc4d48c5f03ee2fe446d8b65070a2574494898d11f6059450183db09221cfc1d987b31cb220e41ee4577939e250c4b8890d0e3a317c46d88e116c2340453c86d91bce2de4142855909390d1e49b868d1ee904f64b38f75000a259c328813d0aee019c03484f91f2a159c26187050e160f241a34577827a3bba1edc98d125225744e789a9140627b45fc838501960bdc46d8a250b262aac57485770af207bc0fb83db0f1e1cfc3d785fd0b3904f609d80db12ce194c2f886050c1224dc38e88d915be28cc1758b370279177e1368a4b05d607ec136811d07ca0a9c444889503ce0e145f38701196d04f638e88db15d2273c5018ba50279) (ReplayFast.packedGroup 6 0x17263bd871313ce3a4c17b84230ed61a5443d82c11f1e37fc33b8b7703820eb476b8b490b8e04c43ee8655049e22940f385c896ef117c22e837307560f5c5bb89b69dd30eb42e38cd69dcb192442c4ed5980226b2769c9ad190a278a3bcc71308461de2749c00b001e3a4a3bcc7790d7a1daa766cdc7189135be2e380470c9e153c30e81ad034635ba752c69708a13a5643a8df8916f002c007800d116d20d64fc848f1b92328c41a8874969711fc5a58e9c9d2700344694e898d2e28021ccc3991cde39c62e5873a9cdf193c769483596c220d272cc52b0add394e2be84af10e1351e0338a051a8e27ba5c5c56b1715380e06685ff0b31351e2b98991125a36c444b88691c06372c4528e211a8d38de50d869d0cbd38866dc8e0b14a6378c703c0cd0b31351e2b98961132221d44778d471562381c5134e0b8d023a22703ce390d42286c31f8bd3043a2782701c967142d08a618a82289bdf011c6f74df7860e3d023a3c747188d2fce1fa8bf295571b34555435786b2040407f83568d0f1a0434343b5857a0ed2696c3771a5912fe31c84be94730e8451c4def8b863d723cdc5730f352cc601a8b308b6f12c42db424598e2091213dc08b04f534a620b8f86840b0c24102445388a63dda3a3c7471a5130660348c1897e701945f94daf872a380a6ccc3091cdd009e18d802685c33c4c1704d919dd236d2560c07b158108962c582249b1f17cc30f4d6985d638826b3c30b1d492f862c28be083d30e0c0f44933888a24ca3afc6051f4d1c2e385875e9a0b0e2478a450d8e2a34120a0c081028112ee28684ba82f306740bc4c71854a31c210cca531816289c10c8a4c9a8f23bc43a840b1bf2286c0808bd313c1232e1d488ca84331a8410c863e9a43285c4c889610cf2087a68dcdb9186e2ac460584131a2f1aac630c21d0c7d313e61b88bb043d019e5b880669893279c547c93513c9019e3c08066925f128c729450b9de6142c4d446639daa27b44cf89d513d635a462545eb9daa313a2a4c5250d25094650382511431019e002885900ce00141b787070e6e1ce43a4874d054a162c4b38d430d260aac297852b0bd601fc25b83ad07563122128cf691a4227f2033c609000a019c64c8bd5015e0e9474a87090e71019e0338967000a3c1c49b8f8f053e0a8c3048a3307560914630825088a319e471b406796e2001438987730e6e259c39c853f190624bc7078f8f07560eb454784330a92153403380490b961d3426d84511e6a3cdc3314cff84b20954172822a987f15fc61f48a78d3a229a63cc7131dc92a662e38a98989f1f3c4f54bd78cee1b5a3d5cf670f5619ca075c0ad02f603aa5e7c3af0e792d0e179870114ee0d1237fc73513f917be65189d689f714c429486fe82b70fd40c4813c800b056c27d858517de181439785ab17ae16a40bd800511f63dea27dc15b09f6192c5e7864f16861dcc29f8c830d2a1c4c5e98f8f0756065c21289970e7624bc2e5854d189e019c49b874708a20bac1518f3508c217bc0988571049e082c63c4735891e3caa02dc9c900b6271a228c0b708a113ee4b38655179e056c3b9853f19061c4c7c78a8f1bfe065c212892f0a9a152462789370e8e0a7c6708735075a012426c8b7b0b1613ea670c73b08c2171c0e04ccd8e7604cc2e544518026163422885ee989f1dcc29f87491a86313a64cc609126e2f54151874a98c311843b281a10e512e464cb8b9118c2280a5e7c15b199a193c5e78b4302b62e463668f8f0f02065c33b8d7b155632644f889fd1ed22e4264ccc99146a37dc4f24c9999321f72666cbcf1686056c664cb7118e72a4c4f889d313823da450a82f71c7d2a4e5498ddf1ede37ac4d94bcf9686056c5e7864f0c96280c4e789ed05ee31867468d2a979f2d0c0ad8bcf0c9227b44e789bd1de60bdc55b8897198e19dc7c74bcf82b619543bf8b431e4e2f3c6ef85f11daa279464584ad1e7631f25fac9d313fa27047b48cd4979f377c4f38ca313c92d0e0ad8bf516e204b61d28bcf1f1e1e043fe8f451f820ee449b8b43025a3012627ceff0bd52fd60ad8bf5015f2f3c7c78781074237fc1fb87fd077224dc05a82a3180a02bc1a14bf596e2056a5e7c77f125624dc6754ba999c21d32057c0af01d52e9e1ba8381133929ee1bb8a7a972f12b455f4b939ee228625c6c2c904552cc601d807b17512aae5118697142925661b28456821b003478e40bb821a02ea4a8ccf111cd22ce24789fc90ab064c310481f8ef62f0a2cfc0e5074e17142cf47cb99922292150c585097a03942e28eed0542181a04ac48f0f960bcc55b889710d22a5c04a859a8f97123c1a28343017a079c5c9403983a600e231dc4ad174d14de7ab89e688eb28043538a0681870bf42b987c50e06399c53c8491091618f431f8cab0962087453f80c3144d03a670780e888d30dd44e8415b82b6259c50b8aab142619e44f784690d2a194c11680a90ba21ddc5e9888713c2281417e8573156e1f9c40487c51cce225c45f88b30962113c24886330db23634142847488d3056c4b3865313de285c0548aab142619e43bb8bd3110e313c3b789e1140a100417e857306de11a455b85f113a2215444b8869103e18ca282c59907b303341ec44518a9a1412130ca6b134d056e4b386510ca62aac054815b0e0e1ddc6ff87690eda383c130892f0a9a)) (q (ReplayFast.packedGroup 6 0xaf456285731c66236c5748b2511c229e412289dd156236e454485ff184e31b2122c0f1016e177444382a9044b09142f540b78bba1ddc21186150c261c5c3ca822510f60b041b38bc71bfe114c05b8c7108b917ae5a085eb1b622334784830506061f2442585f110a90916078877708461f8c46689970f920e741fb82450e9517ae25785ea8bbb1ddc21183e70bba1d3273ac8871cdf280450187e18d2e1c7433c848711b623845b08d0114f220a436c8a4f00ba0a1411787e08f2b1c5c3ca4e37973a26aa544c4af020203fc10c884b0d0207b462f45eb93aa2ac42f545dd926e1774544412988ba04a422c42e7872e011c1734d4192e235044b64e27861a2252566cf65159a266a610ce0f034e1dc23adc3a90eb52bce2148af284df09bc6104a95836e323228cc7c3152a12ea289c5190a26187a710c04909b5077607d837f1cb6077270fc5f10fa9376e2f88cca9b5f1ddc12e4d8b809604ca6b7c0e50695221e6b78777110d35be302877718291496292874e826b19e409a47b9837a1ee26b1ca17139e3ac44de446f88de23926a3c6130c2a003a3e5c2f5186207d43e54ae78b822b9a6a2c5c51d5130ce619875e8207161430281030e9a30cc6a285ae899b17042664d3f8e2610841ca8ada80c712b410b837b01f6018c618411b8236239a5bfc2ab16fd34b6149827898e73da46394a8f951e0f52690c9d313c62f644d64ce1891e30044d04cd39daa281a664c6990cf2196c7238756994327e462589f699331e0460a4c73940e27f44e989c1001226b2456c64f075e22b2631c4ad1b2d315e15d83cc973319745084857862e2e62103c2a3040d1efe3df89d28797281c4f189d308fe26b2137c85704de099c1e58078830306042304c49942a362c4e9454988361db205bc74d07f2152405b4c3986ee32da524c3ab0f0a29225e7c7810e8e3052173c2e716e3088c12b4a939c3e0f4a472c4df09ba149c2b744d189a2281a361c9dd0cf2277a268ca1913fa3a9450a44a18a5e1282266c64f0e6d02be4b380ae84531e1477240af815e1c6c033822908361dec1f38c150c120946693874684531c6c0338781182a3e3c49b829f1c4e2dc4114811d14022f3c50342298e36019c3c08c151f1e24dc14f8e270be22dc42b986c313a6278c12882f504520dcc1d583ad05c3270447289ac84531e0460a8f8f126e0a7c71383e7053213341518dff08b2118420c8417021e247c6708d5f0b8e35e438287070e823bd411484d105c11b0e3c08c150be231241d5874708020eb41d585730d8630e44788d231742299c6508daf1526142a624c781182a17c41f3845908c210040d98c3996e61b0a5e8c2f50ae6321443a8b651a592f3e7c8864097531cdc1d685ca9723377460f49139a461f9c2cb830105fe244a5bbc3010f1d2a7e78c89c0918f2dfc4634a939b3a3c644cc4a8f9cea09e251dc2f50fcd28e62ff897f837218824b5cb6115d23882453c5c70c9e2f3a02ecaf70c7a379c02e43d98eb21d54200869514ad030e1ec832680cf019c0618a1b13de04c44e88a050ae606bc4f083070712259c1fb8d05142e0d0c05e869d03ce1d54478889b1a4618cc61c85988187019c09889d113de030c4f0830707121ddc41ac7c907ee32641a140c3940a15cc4b08991125a0bf43bb89670f92065c5e38a17126e284c33b827d0d2e030c46681011d291f763ba892b126e2ea452a40678262019a104c9d312861d52033c0af00cd06be17e8dda825b348c2cc40af96e204b4057406780ce27144e48573035e273c10489d30d3a318c3aa89c711de2dc43c08c73119a0e644cb420980ce27140d789c90ae61c4c30986150ef62a7c712876b0d2a1b0469f8dff0412070451c85c716911cae1798a3b132d06be3958ddf0c9606ba395c6130c2a1de47124663874a358a2f5ca7f149d04c609889ef140a15cc6a385eb12ce38dc50b45eb85ee30443bb8967142e0aa42b98961132224b44018ab710e22be440288970962380c6fc8e21144e040407e89e11a42177c50945c98756193c3a042438e6e1efc3a041af8f0a0eac1778d750c3a06bc6a441319a8e04c44b3824313da27c42e48b710f023b345c285ea8b9327b44f8831b16e21e04624866315260e6638a8e6e8487090c2b981310e56259c18d82f70fba0e645b887e7119a23c443a8dc91bbe3dfc6b789fc87330bdc2b9831b1f1e1e0433b88cd0f8a21d45368df901e2172421887150732332466389bc8fbb090c098872b12ce0c6c0d781ad034617241d68b711f1e1e046ff845f08b60a7c638854905e23dac6698d6f1a622e422e4c2f70ae62dc43c088cd10ea17242858aab0cbe3b4a2e4c715072a0e6456d42438262259c5018a070d3a1d5447888a713e6281c501869d0eaa23c4533889b06362dc47c78a010cee3aac3198b79164e193c1d5897e8263185430989670b9204c44f68bd104860eb45a485c7151d090e3bd831b041237fc0e0413192ce184c30a85c904860eb43bd87130ae63b5c5a485c7106a19543ee83ad16921c4c7c786770ef60c6c211820905ca1dac098887b049e079c6d88c568fbb24d445b470b884625aa121c77b0c2a184c389831b16e237fc6cf82090d8e1dac21087dc84133e3c5b8877b0e26108c3b582c108be11741d58a3307f231c410485250e1602de2f680b704851f766ec8b4b1cc5) (q (ReplayFast.packedGroup 6 0x39ac326803701e20ea4023807f020a06ac0de81ad1aba02f4070888900d21fbc25184c709920a3425b8477106a14c400a8855146217c42b983f70b32116c4348ae90eee2b7c46d8bdd1b263d0a42aca05023a1c7400288d913fe2d046dd483583562224735853307ee1f2451888fb08ae0924739879905e634ac3caca050f2a280a3f7c1ab11120d84678849509b2149e294852b1e210d860fe830b07ee39ca19fc037008e0d8403f81bd01a60cfc00a88fe867f00dc1d48361037a35740708109008e01fc7758cff04020cfc03585290a561d3a1b0c0370752011c1b085270fde260c25988b310a91fbe01b85270752011c17288cb04ae07f411187ee86c300dc1d4804701ae0384090883519e20d8426e84b31306043c1728b7086c333c424a8bd500d60bac1b0488997aa222403546138ace136a28fcdbb141500de01b83a9024604941fb877708b61094210810f061a0d1219ac77d10a100de1d48123006e0fdc1a540378752048c28f803717aa2f04682830d021e06ac3dc8249066a184a28fc70d178100de0fe88bd006e048c1d4804707ee2f04682870f021e06ac3dc8249066a147a45ec123075222ce1868bc08c2739ac0fe82010b8e048c09285c30752011c5ea806b110e0d840c682ef0be2184c45984db0906127c009810f00fe06ac364845b1e1a28c43a181e2916715bc03f88b31c4e043a459c30711290d86443825708ae0d841154887810201f417282570e52115a293c3a9008e357426f84dd037e149c407cbd51c0201aa19ac80f0752011c19a82571196074c44387ef1a62041c1118983096621523f7c22b010201f43f74887861a0c1c115807d021d0cd607883a905de0b9419a844d08aa0d2c4678a9901a6079c443830d060e0c2401d847709661b2446f879901d2286c5c88a0481d3121c07443358752011c443830d060e0c2c67f810f066a06ac0de845a910f0ea45e04855806e20d608781fd04420952407c3a90e122f023f7c4b70026043a0b7c38505f605ba3f5c8db11b2238c5748b41112622746a7861f090624ba3f0c575141d1f761fb87810e9509be4808b5c82773da436d405d80ba284c0338a1b13c2174450b8699189623bc4588a911da223cc68088f114ce19e45938de70dae113c5c18f1904fe0b6c2ae846b027501760338f4f00ba337403389e3142a09bc503405d80ce3d3c7ba859100ce278c555899512ca24c438e8add11b6238446c84b1095e2d846808a7916823c2c31f8cab00ba29fc4228c3f0b711e6650a8f2914251bc64598a068d43121c6328a1a854b0a7c152845c821b003c0864615801e002c00688bc89c715cc1bc879911b623645b08ae916ca2d0461b814b1b720aa436d87ee86df06f43784067910e02bc033435f9e723de2061cae916ca030c2cb42bd817a35da112c6a118c107e617e8dc280cf291403341c59196074c11540b793be0de44e740b386f20892033c887016e2f4c30a80670166259c074c2bd176902ce44380b3016e2f4c3bb86cd01d21854033871d11c229e4271853511b22d0451f8853000a3e5c0e28a01124a26244ee89eb0ae62c7c17e86db13ee1f742008a43137607e4383836f0be217aa0fccbd313ba18544f582fd131224943bb888706be1da40fc86950bc618fc5158357012e0dcc1bc898f139a1c3c41a47dd8a6a1db43b787070d2a15344c785e30c7e025c51541c58e3a238453c88db15d21b3434b8a4f0f2a2c9413786c3089e07123cac71d11c229e44ec8d170fc118563bb841b07ce1db43a5870907c624dc60a44e39cc63a4c006800b001e09bc45e43c5852a09e2154c4b1158909be38e88e11a021a5c64a857311b22d0453c8ab10bc6293c46d8ae9164a3aea112c2f518cd02ce44380af016507e646e897b0c262abc26b40b3910e07e403380b712ce1c7411289ed148a02ca112c61503f2259c522888700ce02dc137822508461ddc5e9876d0ede27741dc869516460e744dd42258ae6221c033871d11b22d0446d8ae9164a238c44988e114f2340415480b70d2e334464a85b917a60892137c88700ce02dc2b9871d11b62f4c47c41f9816e10a43bb83e70eda1c2413741c58e3a23846808c9511b62ba45b084870cf230a40e286d9045e0a1416d8b9f101e052c3f581f8816701f4040888711b623641e284e30e2e2c64216830710f61e541b8858d01651e56183836912160dc230ac8870552281452289671cdd184e4bd8de884df09bc5798936816f221c05780b68bd71c7446d88d911c62ba45a0889318da37e4562862102da17aa05bc0b70c2618540068d4700161e544b380168f2b02dc309861518221e540068d47001600ec01a89830bce221c74986cd0e3a23645a08dc9116e10840418de50ca60e4c2e688e48f2b221c30986151d2600346a3800b10ca20fc01585731cc61e5400b87dd1c4a0de417a872111b6238446c8b6115d22d9453c8b411c0637e407f81011b72346c6274795910e184c30a8e93001a351c0058865107e00ac2b9871d11b623645748b411bf22b140528e251c0617ae07f84b1095e0404515871d11c229e446d8ae90ae636e454486a10c7d177601787d0848b15cc6e040b7948a221c05b85dd00cd02de4b382a9110e39d438e88db11b22d046fc80f10bba02dc12282bd878a27b2122c2a91cea1c7446c8b411bf203c405b88e31126) (ReplayFast.packedGroup 6 0x15ec38984c7116e03bc4c1800f001a002c32784cb0b8e1cbc6ec8549110234fc5ce8e628997003c006800b098e22dc26480ef02361dcc64186c709962c5c12e8b7a899700ec01a8b3109b21a2c65344c9801a002c007811b002e357c34e8d5f098e22dc3aa88f11136132c53384c88997046c006800f001600ec01a85730af6234c43f85c111ca32e43af44c98bc60034005800f10ca20fc4c185e70eaa16dc47888ef174216e431f8a7f11a22a9c38a8e251b96233444082f3082a0dc2263c00d0016003c08d8017098e2e5c6af44c7801a002c007811b002e158c0778067076e395443c8ba11a02223c30f85f10ee6320c3a4869517ad12766918908892b10841b34481919a046471242a19156201472a411b8bce003c006800b006a12745f287850902398c24a8e250236192445b8217001e003400584ad0c8622ac4028e5510fe02bc1508dd900c61c043f4411b8236131c45b411b8bce003c006800b006a127424a8e2515721c241d087850e823ba42e0811a898f179c007800d001600d424e84951c4a0e843c2874117ca120473184ad186222ac4028e5510fe02bc2e28da31bb112763258b06892b125405783b7093a22dc006800f00163144469449d892a02bc1db800d001e002c46984811cc63ba46ec85f30ecd12562408e6317ca0dd4006800f001600ec01a84950e0e085c24e88b70c923ba42e084dd1bb2120c0fa81150c6912762408e6306ea12b475e8dd90b8a1f2a24ac161116e1e1425e8dd917ca120475e8e6282c317040b044818e2a29244c185e7072a0d9c210871516562a9c6d6447b8f06361a23bc00f001a002c5be8ac0888b1f243ee8d43067d03260648598888702f40728599140d00962e28ee9004a27f44e084ad0f950d8e1ed88c686c32614033899486732cdc4f142e594661d2a164c1990c0102ae47380ab02350a9e7b48067048315cc6a5423f8cf21b5a0fec47b0e4d07167ad806a836319fc7254199909e2d0472a411585ea225c4508a3f0f4220843998239022a0caa0b0c78516ad04f62fb897e825f18cc36c8559050a08bc24e412b931a25743ef8a0a825331c457540e99caa27e201cc1ad01dd00de0e280050b86171c01b83a9008e0fdc2228039099e134c26580e9101e01ac06b812b040235a41b0888907162e32074c3f7075203a45e088cf061a029411f85230a4903a61fb83a901ae04ac1b080a502520b943f1845705920b3416284170846093c0f380e90c522fc2094c0d706c20294095828d07ee0ea4094822b025e07f430b813d0f820d0c12781610e1a1c3c0d884431bad04f60fe807f0d9201a40f3824908ae106407488fb09ee078a074c79901d2285c0cc8a1a825f035c1b080a5025601a41fb83a9001e0574278823f025e092409e8456847f1c343878480827b100406b80a5001e02f41fb83a904920ce423087770c2e10c42aa811d040a1a542b98f1f0be216644348ae915be236c79e41299f1a0924120845715fa107c3828707167e003a01cc3f7038a00142e185c7006e0ea4023803905d60b94035812901ae04ac1b080a50a4e125464e836309b611e409e812f047e07f473e841f06cd07f63bb842508b504f6183833919fd04a61fb80370752011c5e08d77119e0c340de8363014900e622283f7038a00142e380370752011c12b88cb0416079c100806b007234145e08d77027a04843868309037a0a9c16582c317e204a433b8e8f0d421e62094c74f0a4619d474787990cf21a8201cc1c51196080403581fd0752011c12b83f7000a035c0958039110e04a41b1444587ee071400285c307520bbc326896714ba3eec72b85290c210d8e24a800f0966184a153c037170e048404082cb059203bc3b84129847e04a411541c5806e0ea407081bf1aed04a620f87b882430ea402381c504ad001601b875b037a011c1d4813901ae039409083f706c202940028129098e01ac1008df706c603ba094c4b301df1864033861c800b011c1d480370272035c072812106c202941fb875b037a0014259800f05ca1f8c09480ef159e0b245df412980ce02bc5f480a9040233fa077c037008e0ea409c80d701ca04841b080a50eb606f4259800f0fc60b9425183f701de10042118729088a105c456824f0fae079c3cc80e91436341c50b40ef806e1d6c02383a90272035c072812106c202940de84b3001e1f8c172847b08f20fdc09487770f021c640778047075200dc09c80d701ca04841b080a50eb606f4259800f05ca0fdc09487810eee05e451887e308f611dc2518e73049e0bcc10582cb058619d43cc8e8f0f2a15cc4044005808e0ea401b813901ae03940908361014a0fdc263806b040235a47398e5d0e1a1c241758eb3119608ac16582c30592001432682a70ee2011c11582cb058602045f88e59198602f4465864f0f321e547868573177631d2263c49509ba136432685671cb214a43a743638102151c11584d91ad21254035433f8a621842090c3a901c204160df8d5c81a7285c5278a12806f0cfc01b83a9008e034c0838307020a131c070812107ee0d847c68cf1040209240358457092a0d8c69c84b3104d131e68280d2820b00dc1d480e5184a16b444a852d1f71034e01b83a9020a034c0728c25037a16b47dc810f0a5a389a082c0370752011c08285a3021e0484459428d80ce02a2082c33f0c9e)))) (q (q (ReplayFast.packedGroup 6 0x153e2ba8a3a84a332d43c0825087c70f3c1f1817f00d514be1f38c99188e1e045e7868b1a4d037606e80768a4f0bd461c40d181a20702292c2751f69102635984090ead13c64d68699134d137e1518202858b2f2c16284d98832002a269c24908c1133e4d6837f13c5132e2c6858b00ed12062f989da88ef1e0458a41c58d32285a03cca09090e282a03bc07700f101ee1ce8da717aa071203cc07b00f2002a237c5cf0b6111ae65a841908b911560bb8686888307d41ba82f5196e2b94603442f854e334c52f8ed28823236456f88db106619621dbc6071f710d7e01780310e66251a1aec755056e1d6216ec57b161d0a3e20d8bce84a727e44d48d791379091638b876a83fb25a44b689911af225f20afc42f001502ee7448a0280ff3d1c03f83a10e0e2bd2054c3a115e901fe74380bb01ce02a403f81c102bd02a605d80e7048a01a406f8e870ade094c05483a106863d6c15180490e963bac0fe894e84a73a1c00a8d6703fe12dc024834309b2137c2d387310e99057e05d80e7048a037c0af80a903fe3e2a122cb0900d61d3c29785a882bf02d43b28081092e16a458483a106863d6c699845681773a1c05a8345069233a42d585ad18d22c243078497183207fc39880a908de01fc0af80ba840b123c4d0410d86120fb41e9820500ca01a414c861104a502d63c083ed0e9a043405a81e98c0a02ba086c3ed0e961d342988309002203dc3eb806b1b3202b460c40f780ca062448b40b587da1d2c3a685310612246c14c8b0900d60d7c0c481d5122d02a603d807900ee046a041c30907da020a052c5630f35020e66d8d5080df153c472403b95be202c4a040358ee60e843ee83f70f9200d43b98713016900d601a845b0a7e06146cf4035884a108c48f8461053e0bc2015c3fd0e95003e195832702e60a3c41b400d8a26165a005c0a51abe020c5f2811b05ba003c006800b0e3a236456f8a3f0056220401a803b08ee234201dc37d188500ae08d82dd014a357c38e88d915be1d64006800f001600ac469811b05ba020c5f280a51abe1c7446c8b4115be236c5b28865107e260c2f384010eaa1acc01d88d115820b3c7128dd9145a032c0f48c810ae6210c6d48ac48077046c16e808317ca1c74006800f001600ac469837d19020d5412240359c4a020c5f2800f001a002c037402b82360b740418be5014a357c38e88d9147e2b7c4708a79001e00340058865107e00ac054837d042e2e5401a82f505fa0c0417f8cb31c4a22043598d7d1bb200ec3c785d9081e03dc1ae403582360b7438e80351b8102a601a811b05ba020c5f280a51abe1c7446c8b4115be238453c88db001e00340058865107e00ac4c185e711a200ec5ca80a9082a0b3c5608dd91c4a210c46682f905f61e3c40e8f9d0bb102a6007800b001a234408d82dd014a357c38e88d915be11dc007800b001a22040418be5014a1e22037c027110100ee01a811b05ba1c7446c8b411ea100d62bf857d006a046c16e80a51abe1c7446c8adf19ba2e543ac810d0e32100408d82dd01062f9438e88e114f2236456f83b70c2a02946af800f001a002c432883f158238942bd8441004e21fc45b88810c063ea201ac0a50236002c006800f0af621fc2be857f05ba357c0418be50e3a236456f8b9511c229e41db861510ca20fc66e8759021a110445b8603006a102c69e88811f52234201ac00f001a002c052811b0af621fc05482dd1abe20fc432808317ca1c744708a7911b22b7c5ca857f0afa1d6422088b708021d543598a3f11b62d84015898300de176440e883d0f1e00d42e18dd9070e16cc4688411161a377a01ac03b006a137424181eb0c6911062568c890c86066c40e43b7814a307c6af40a582360b7403383b708821c8c46d857b014911060418be502360b744c1800f001a179c0058440814b003c006800b014a1202220c37306fa1254468416b8af605ac2da846b09d9020e04180a58016003c00680a48107046c16e800f001a002c71280830e3a0de446c88d115be1152041c4410106357c08d8b6305b91106007800b001a110443f84cb12ce0432265c0830d3a357a22ac0831abe003c006800b16fa3c92220c11b05ba020c6af872111b22b7c007800d00161d643aa84011e4a398c5d78881088237641d483e7177e2cba220c11b05ba08c639088d9168233b208cc5f30aea2bba041c11b05ba1c7408c84cb116e23645a089830bce020c7318067076e134c4c185e70106398c03383b702360b74007800d001600d401b875b075204cc71285c3017a0de468a88d28233132c45b88d91682238453c88db16ca260c2f380831cc6019c1db811b05ba003c006800b10ca00d441f84f11bb200dc1d48e2502320de426780bd0656079c077824f1a9e36ec559844108aa12bc53f82310edd133e007800d0016132c45b80371c4a04644708a791306179c0418e6302360b74432883f005637bc26788d30c9a138c112801689e323645a08e6300ce33b41db44d399da3762267c9830bce020c7318067076e046c16e800f001a002c432883f005604846f782ef11a6005c2f985ea899723645a080671caa0eda264cc7b0c89131e4918dba8237132403383b70e26131c45b811b001a003c005803b006a260c2f384cb11ca171c2e08dd911a617cc3bd8b151c4a3a7446880831a7d132e2648067076e) (q (ReplayFast.packedGroup 6 0x1d04008810f05ca171c1f183a7124a26244ee89cd134e2f4450040f781ee292407b877f048a112c239849f001603bc35e8a8c893f29740c28c71084a1172239cd751509112e12280f715721dfc39c86911612111c2258ba888d718644dc444b8d0a1dfc39b8691161229740c2893718e217c434786770b8e09041f18049058611747d7846b0802002c2b486fd0d2a154453184db05e62eac2398b7a888f1dfc42c43e393a627045788cd2858b1f145368633058a3e0a1e5c9f105ee274a170c2e113a50b1616289cb1516271a162c2c512b62662162c1f515de269454589a082f72fd450341798fc2281a07bc24514ba062463887090ec61dfc07b86fd0d2a09143488b09126e090434287130e2a1c2452e8189030a05fc63885f10d1e19dc0bc817b058a0b0c040855107a609e423080150e5a127c26b417b8e260f2c36582cd08b905e612085f10efe153c0bd89970fce200c1f188f1100a1d745b684070fe103de1228691161224dc34287130e2a1c2452e8189030a05fc638868f0cee1dfc0bc80f70ada1d8c1e5854f0eca11721e5c461075a1c4c3df87150e123e1422e84010eca0f4c12d83a78d4e1d74723865c81ef09143488b09126e090434287130e2a1c2452e818902fe31c42f8877f0ad205ec16280f7074e0d1400a80490e5a12dc26e42c584821c4c38a870905860f3c54984d88587265c3f3880311e22be44028ee915022ef46ce8f490b1505ee2f8854f1af210bc0bd89970fce200c4788af9100a2a045de84071b6636720bdc3a5068905e612087150e1206140bf8c710be2120c2508b7b0ad2005407b845d1dd20b141e9899702f23cac0bd42458efe1d243a582450a5a28ca122c2450efe1d243a582c309f6182430685290fba0f2a1f1c9f1085e281c4f182fd0dfd0f2e3bf86f50d2a0904389871507ae17c4623844705de112c3a083e3140e0f2c7748bf487c71c544cb8803119a2be440288ef0eba14dc2cc80bd158a16e425180f105ca3ba471042e59b16172a161c77f05c909163bf87490e9628cc3bf8739088e13ea0bdc9e7173a27620bccf2b13450216389877b010902b618483ed12060f4c056817b010502e6183836b165a067c06840b197e62972011cdb506e602e405889b31bbe1c5c2108bd300461c9a083c7cd0ba902c66da830f082a37b41b98db5135e0e144cc8415020e05e44dc82c3048a09d40ed80b0848b36d420a8179017226bc1c2899906e609147af42c3858609cc058c367016226ec07889c10d4e131a122c9b9044e0d9c05880f10212270430b8c89001626d42b484b3098e1a54353855509fa26ea083c011020e09120bcc9af070a26646da837300ce377c4d9841502f200440838857048b1d9c1b3417980ce36d44d78ddf1366105405c824507c6176c0a98a5d02f226ec0338cf713810f8e0338ddf0e6509160338db51bbe26cc12280b887b714c463883e2848b1e0c7d241799ab20f6c7af40b986e636d44d78385133202e40338e43138102e64d780b90e120c3c4d98ddf0e5e1ddc5e9876b0aa603bc0de8244817326bc3978bb3111e05e46ef89b307ce02e20bcc7770e2e2f4c69881278c8a1daa05cc9b9137a23543b081b302f218845a280b9015a17c42f989b5024e26da1eac3d503b61d9e16182268ec30c3c22b876105260f323b0c30f18ae0bc2122c45f08b61cbc14e8e970ec209144e0476180da1cce1f389b28e5f108420a89c100da26ca394c2e91c991c9e3fc86bb00722b6a102c20513450e8e1d18c928adf188454a861e867f1d3419f874a87ff0ffc2b7432f8f020fdc58b87dd0fae1a3419746c99d321752363ce990ba506061fb8a5d0d221bac0c089488d73085c4ab46b78e9224fc3a5430d86160c3403b46a181d60d1219dc33b18951a7e3b986878a7e198e3b586599c1e19162a980ee88db11f467643a7874e347a22ac45b08c20afc178432f83120e840ad866312910c5e671875482ef0c5c03b416f8d6e1ae400540cf97f2236c5b28ae901960e1434080cf177611b43808454819f032c1c280cf0c5e05bc19781771d41187634f8f990dad18661ba861889131e2c2448a528c330bd46638cc514d1185618483d28c2719bc2a686728c070e4459545eb875a2bd22f3c0af0b6b323c2d9c5f3141d16c66a78a0e885f16c44e9842f140e193c2e08781048510be1d58591015e164432785b113a6283c2f98ed70f021c546bc842e8b63193c1d280b513e21e046bc83990e8226b44f185c1054e2e722d3c4b711c9073617a89ce814f122c248802114ce15d45bc869d17061f9c7cb8755039a23bc47988331162340472785d3192a029c29e878f1002216c2768679164e2a441318264825f382c340812e8b4721a42cc458d8ec23ada2b7cd430e95153e05780b50be204741d583e7188e1e042988d270c22100420a841b030a118416882ef0a9e283c4e589db14161a743ac88f31a021ec44fa8d791d3a26922a7c11d0a9e04442f880b50f02311c29883e71a4e100420d84150ade23c43ac858b885e274a2b7c1110aea348c5d08c851501153e08e8575015e02d43c08c470a620f9c6938401083610541d58611030a1184177854f1352266c4ce89ad0d3a0bd4531454f823a17c43c08c470a620f9c6938401083610546bc854f11e2328c3ac89fc8a9f15d405a8ba116da153c2accdc9138d) (ReplayFast.packedGroup 6 0x2cac2f989ed020e188201ec393000a285c13d85c31406112c46c8b411bf203c456f803d0256077c3bb84210e2e125416a876a83bf064c50c8c1f16fa28441b388fb068104ae501831103be1c5c50c8c1f0256284447d8b7d06ce3e8c0e98b8f1725077e1b58421057228620c9c7050e1a0db40ef8028807b0e4c22588d91682236c574827b0b86280c0df819308da00f4505851f09aa17cc0788a8318d9064e0708d04807b05944de834d0896238c44988d91682238458d88db15d209ec2e18a03000a285c088898d12ba24a44e7846d0706282c28f85f31b1e1fac6a7889d174a188428a803d0a7231ac0f88193047a08e415687d088db019c5c9815311a9112e002871d142d0afe15f8d32888f001450b837d06f226f401b89ce888303943e4839f15d6301458442b996562c2c7b8427b93f23a340028a17022226344ae89290e3a23645a08e551416019c50c8beb094a16f42bf84ab0e3a238446c8a7915be190c3ac835d14fe07360cd87d0800b00144fc81cd140602bc6288a0a84a71a54454404b8096167a0e6c07114320eb400289f90b8a1e0457a825d057230cc51183b913be282c0e682dc800b00141308a0a800b0eb42e384b90222257421989df000a0bd45a48a190f02094c1ba81f50af61c0c46682e5104230d410b87f5114a23bc11b8d3d042a2e5413d443b842e0dd471d4435865e0ee2002c3ad0b8e2d2421989df139e00144de8217065e3a3a219c5c7075a1c5457a44198baa174c0b48467148d0fd60018f4a87df0ba41f7888516121d22174c74d0c1e1f5a172c2f512890b361fa8456858b17cc5ed42a19212280a02bc845109a1ffc526805704ca160c119428f88c211640d0891e84c302bc130878117dd09863028c98820707a40578c330e9a171465a8b7f020509164d3846d04c108163128cd9190906063b98c15188e106c298825082fb2adc5a9417b928628ba096c6bf0d82002a087c5b3140d03de4f489e7133e24244e2405b94b6043c09680f70876016c32489f31392279c17b8e9e821f043c02d864b0efe10543a38c44824b0bdc4014123895a3a0c5f5410f81ee05f402d86490c96296c4f989ff136e276425682a1186103de096805b01ee10ec324877f024a0eb40918c470e92265c2f885ef021e1cd44e34125825a03dc2c8843b00b619243258009024a265c17a8c99188e241c4e3412580b6192c324812d0b2203dc0be82e50be6016c324843b025a05f44018f2b15f20492096c05b0c961dfc20c41258b22123c10289f51212271a091c68f0dd628cc411846081ef05f42c883950efe2b0c07b805b0c92185c2e5812d0302048c09281091a0a1ca4005824502f61a3c3758a3308c109163bf83950e52016c38a86490c962f3c22d845f14661bcc1558555094612d400a82270e5634aa0c0c12d072a1c542c8817d00b6192c3bf81810e921adc0bd852915b60ba468c41818efe2b0c02d86490b22172c52e81bf00b61bac1ca87150b221924325804b0efe333443b846082f716440be877f0e961d2435b8435192d04b63bf8ac300b619242c885cb01ee0e5438a843b0c96012c34a86e10dce1f743a587490be206040bd824515b6100421b875d199a23c405e812c848b03c4092845f080237743ae4181859a0b2c394812506cd04660058109083e2b6a07bc05b0c961de407b881f0ff234fc35d803881ef016c325877f02320eb407b81810fb903de02d864b051e192421d8997119a03dc43a810f0ab1046602d864b051e05f4389877f0ef2046400586bb0ed616445428547087619242e58af51a3a0dcc2198ec9132e1ba433b85f10589046602d864b051e1c4c2c8843b02fa19243bf8d25084a1b8437383250fba29540d189970be2117c07b8f2b06e60eb41228119040910ee0be8a5b048110661d083f703021d2a1d3c9f50aea27ca1afc9b90aea26da1a7c57b13b50a462bd8a0e821f296c02d864905ea0d3c20c810f074e192c148410f821e3a7c4fe410f880e043a148c2f5119a0bd443a829106bd10660be805b0c92192c64c8c470be219dc37588d706e60eb416243a79a2620921a7c2f502fa296c120834f119a20921afcbeb13690d3e0be8a5b0482016c325828f05ea192438d8419080223341a7887506ea1fb41d389b8869f090417a835f06b20d3c42f82f5119a1fd46a08972883305f452d824100b6192c38986490efe0c943b5855301de1b8437381a314aa117c2f88ab706e60eb4434878d19c222721f1c57b18c505f63bf817d015d00264e189b113b2267400489d685cb09144ed4119874e046417289c6874f26d4172c5f30e6904660fa8118848b27d44dc89cb134a11044ff405b8efe091452e805b17910b0e4d982f7135d043e4e28c6313c903de74f89d680b709143bf80f70dc6016c389876b08761ce202dc0f705de09143428691126e2c2407b86ef0dc629740c4818502fe31c434786770efe111c02d83a11291016e12085f1021e0e9c39b874105ca0dcc16188cd0f8a200c02d87f5104a21d45368af906be399c3198d410a0a1fb21d3c24107c60e9c4e943e3848223344528963074f1f1453683a71f0618ca1d3c80315f21f145368c011e56123c66389990b8e26d2172c61704821c2462d8a9307a6106413c800b002a141c2aa84a310e1043e179899707662a4c1e783d3080210ec20c825b04f2))) (q (ReplayFast.packedGroup 6 0x18651180610d2a145420c84010e2609841c388a3087a146c34b882b13ba201429643878e261dcc1308387074a11143e487dd1a8a141a296c261141215ec5f58ced13ee13544d3451b8a2a060403880610d2e277417e8261141215ec34a8713083210045ec89a709aa3a7c28d443d855a10f4505451b8a3627e228fc2ad1416273c21ec9df0af60ddc17a843c8a3b272c4cd89c308fb33b423e8a6a8a0f2c24638829f051d0186030851481730c1c05c8507083e034228dc69713ed018634a87130842018228acaab1431143e2878a930bd217b42a5800a8a1f055c53a450d8d323b42283c3f7039a0d0a09bc39f026d0ac636b86df050a0ac45cf45059aae2cda27dc6a316c5004e009817689bb123c57d812489b72e9c4cd837b1385135e2bd8842871b0e3474241399d0616f206cc0d90271112e37b8d730d9510d617f88cc86d314a42b641a5883a107c005401186d2069400843699eda0694009416b8e0a1b4a000c8d91682236c419857b02d6028400085408357123c37c8bfd03ea07dc0f78dbf0f4a302c28e85170b3a13140658040822b1ac456a40f798da165c5d28ea281230e3c1838369154e06ac59d4071812203dc08a80710ef614344f2806713d21c4c2bd8cf50d2a306a038c11501ee1c4c048877b00e229242668daf0f6904a61748129171104564d980f70e2602443bd8071133e10d44f6844b13ca17045b389c5132636bc4f582391c8a275410b81148897024407b843513da01c44cf89b300ce0b244f44435936633ec4f2806713d215ec0918cf5042e1a543fc89d481ef016c07b43b987420ee207bc9f113da1a74048875511e223cc5338d010f0209744f58679187a27942e08ac30b923b2a048c0af13d203dc4f889e70be6112c4ea8715086a15d41ca84d713ca123c59c87a313da079c3c28ed90122264a26bc9f1096e27b43c286490e7112de2f98575014f2cdc4788d23014e165a225c0af13d203dc4f8843513ce112c4cf44b5956e168a225c34d122a252c225805b1ec5112e2f9857511e223bc47a891310663afc44987db1c9e28e41258148886b02bc07b843513cd03de22580af096a27ac02d89ed0e2611144e284d501ee21bc5368e4513660eac3278c78896b112c3b98713096a271438584b7133e13562e385ea896f279c05789e90be61dcc3898c01169621a44ea8b41072a10841cc8dbb01e22b6a25ac32f0897016c4f689e5015e27a405289e6886b27a42ba89f1086a112c4f2443593e20eb477485c713da1a7457a8781086a371c6bc89d5132e32c44d9444b98a61a7422544b38b8a1cf2236c1ef08da3982250c6051ddd127e34081f31c09122676d862088e70bec062832a88db1c042c9444b80b627b2223c6330c6207bc24444198ee622a210ccf97043104be00e841880ab0154097443580b610d208ac37b0229104602d869e86c7019c1b143e580ce0f921dbc0671e090e1e02d8034868306a4610431f861a2542128c25119310c4e2c283b682bb161c18940df8622057203bc0df00ed05460a8807682ab055403b40d581aa01da06cc0d900ed035e06b807682b3056403b43138b1201da0aec31300ed025e04b80768027004c0ae41638026058a008c01102b9042e008810a85ab3b0461e42cd873a0b3215fc0471441099e1338a0e8573272c03689e8855b00144d4429393fa16d450c42679416206c4fa423d8ef61c4c38587690eda1afc212811a84731dec56141f196da16e45f580fb1341077e49c895f00ed073623082bf08b506762b98a7282ef0c540bb4017833a273c00b82f307ee0d0c0f38a170e9e19dc62f401785e606744e783f70686079c5e08a170e02257449485f103be27b417e83050606277c0e6860d1612181475c8f5b01be3bf413e829b141626a44de8017051e0e1c23187770e421e3c50c8c5f0df222e428d84110d05073650182f3033a273c5e085f1017a073450b41df8be202f450b8083140607365dc8b5e81070624584860501be0a54041419d942e1c04179898d12ba0bdc17a82fb13da277c1f3841511aa37b409f81df0eee28640f885f104720a4c1338457036606741b2800b022214d4310888f11162e8456f85b906ba07343ac42398be21c0449b8b091416280c72788831a462d4418f41f185e60bdc4f682f513be077c3bb8a1911aa04fc20a8ded07ce0bec17c8a170e022574494874f03e2195c34588fb1f523564139814f02a2282c03b800b08c614d43c7885b1766220c2eb850f09d907c633b825b1422288c5cc88b511e6307a0efc41507ce30543a581bb8a62116c22c8185053e01aa083c7c90a621d2a01ec27b0b863bcc50184b90222112c46d88d911c62ba45a08893007a277c36d810700ce282c2f98d8f1a9e31b431085150a7215940b681bb0fca219a095c98d12ba20647cf4107807a277c22588d915be28645d789ed04f6170c5018b41158a37e407f8ef30db6111c4718893147e238458d88db15d212e4088898d12ba24a415484af1456041c4e780371cba26f40f38b2104721acc7174107943226344ae892905ea380c1ab840d082620644318b691df100f613d85c31406112c46c8b411bf203c4471889315be236c4198ef3072600f401b89cf020e286460f8a111b9627b41f388d5157635dc0d981bf0c4217c427a410787260d340788ef31406044403387171416) (q (ReplayFast.packedGroup 6 0x286c50c871d11b62d945748995126225944e98053135a033c1c280cb16be2b22029c3930222274c5038a19007e19e450a86810cee286c02982a701e603d42f8810f012e13fc31583110ce60edc0ed870706d903d638e88db15d2052c471889311b22d04498857681e724c450c8681132a1c7446d8ae9140e19e450a867712ca03cc73080f681e70e4c0d2816b0be2043c78784c2812f17c408784cb1dbe18b40b5409393a6278c0888a070cfe1a0438e88e3112623645a088e114f2236c574899512622594153813b029606c46e68d37044a104a02ec13d01ea0862029ca19007e19e450a867714361c7446c8b4101e2014c02e874f07920fec519898b1b76283c2c284f90bd9017607886051b76283a029c4ef140d010e50c803f0086281c33b83f70e9e17c450d871d11b62ba40298d05017a03ca029ca070cee0fdc3a785f10d02286c38e88e31126236451f88e114f22c6c46d8ae9126225944f1861f0c421b543678053022228e41bf856f00ba27041ce8f45168605e472d81130b310176109823b046e045c2c04053935a00dc65989c0808700fc33b83f70e9e286c38e80ab141e18342f888e3112623645a082911a9e36ec310861f094603c40d9855700863b4c1838d0500f601242d240438b8604da01fca1b14321c74471889311b62ba45b086330c62079c01f80430ac6157402e805313a60fdc04b809281e70a9c2cc4097873e0d2c07282a70885014e50d871d11b62ba40a580530e3a238c44988d9168223844ca896518d6188424981b5089e3432049c97f1359017650c856313fa0594029848303ce286c38e88d9168224c44b285f10bee17fc5078a071d161d7c02e85c313a62b8c04981ef18d6025c1fa404394361c74471889305ae010a02ec3f7050a13d402e40438e3a2944471403f94361c7446d8b610c62238c44985131436286438e88db16c218c431988e11a0226544988965007e07d40f781f70562302c3d785630f52010c0798a070e7e36fc76740f38ac627f449889950f5e2124241871d11b22d042c8849308ca047c05e80f3135a170c3af85b081e71c744718b5b11c20e14079411f9d1616c2079c93112ca047c0db831e807f286450d871d11b62d8431981e70c62238453c89d307ee07b4142803f08c611941868343073a362201fc1e707ee0a144f185910e3a236451f88e11a0226544988965007e0dcc1ce839f138226b40f9801f0f5e0c04079884906b6124c1178563048500fe0f383f7050a278c2c88995126225941a580bd01ca0a044d687af1092124c2b182b1003e03cc01f4285860e3b82140c3f703ce09f414281f316121b644e0839d15560d2c07384f483db274c1fb8a1914361c7446d8b610c66079c318899512622594503848b065e0a04145828503da07cc12189c10aba0e741c587c10686278c4f882f3105e3afc73483bc865f1c7446d8b610c62281c24589d307ee18cc0f388e11a0220bc4ca893112ca302c3d787b314a620e41ef832f119a15e46df801f038e2704158839d071615743e089e313e2100c1de432f926225941798e1306860e244f1431f889e323218cc8930aed0b8620b8f6709f22b82149c53b01de1792121c71d15ae1b7a0ecc303156d04d62ae869b0269061e57481871679042e1ee8748802b00543158318815718143a74091815e01ce1fb8781065e018e1ff833e8053377c0384025804a018c2e0802913a601cc67c829280e719243c2824280c7270401489d3004a018c1ba838113c610cc4d64063938200a44e9805b052628640578179140e018c03983cb082a14ba039c9c10052274c50380af02f2009402d8a1900c61c5408784d505c1018e0fa89e309a20bd410b859305ca1fcc11b88a50da232ca014c02500523ba403940298742270401289ad0052278c1bd821700c6170466b8073865e0a4a031c0fb0742281c15380af021e16ec0398ae9119a2e745a183e100e100a61d080250e2a0c1c0148e5f163a018c0ec80aa80c7170405440298742107c0148b3b021500a6183871507420db401481d903a61704620843916cd00964e089fd004a26b41cd89d30742018c38a8539109e2a745c0820b154e397c048841f0217042c18f4539938227f401289ad0c02016c50c439b804a0c6c639804b99f2016c149402593820e6c4f185030096274c1ba85390b8a0eb401287850b1d14e61498cf90a0514de1b18f4d0c0d0e6e1cd8503940e27f402d85e714310e6e3de87850e2a19541cd44d1995a278a031c9e309a21c0403144d193c603ec25682170b750c6633786730a9a140a18bc3170db90a4e1498a0700c2098426883190a6e270218cc261052208b42e2831889a30184130853709a2270229bc42f13fa0a4467a44d1935a09845078a07143208b4164857b13fa170418cc93b063103e607c80f514510b163c083a107ee116423081a112660702149c2c504c20a4a18cc9e3142a286418c89c0852716440bc8293085e1e0442c84d107723122268c781162a2b4462442c58b2202bc50a8a190b2205e426889c1058a278c18ccc49063202d403844d18b22193c26842c58e2a16440878179141e286433c82c513fa14dc4e9838f0f02135405c45379382331c44f8af917fe13544d6452d894616fa0c8cac5032221d21cdc39b0965146e03b83448a2b0eb463c4445974233b21d2c3a118f1) (ReplayFast.packedGroup 6 0x1c1c0f481ec81eb01b4017869d166e23c4479889b14ce1f9c7328d011c16178c17d8de7148d039607285f1193103960178715016a270c1d9805b13be2444389802504c2276c1a780e5166e23bc45880f513ba1f3c27482fb05f21e3c4008c4713be1a7433b865d04ca2c9a07ac8fb188d03964ed834f0d8e2cda070c3ed1cee0cfa058cf2313dd010e50c8a1b007e19dc0218fa11bb627f2046ca1b13de06bc4f04063942e26fc50d89e100a71a7410b84071c2d00ce03383f70eee018a018cb011ec500ae1fb8455026200aa000c037073e000403380e507ee02c2000c0010062170c18983f301c100c601880330002014c01b83f70e3e236c46c8ae915be02340cb810f0be21d0c49b80f502562ebc4f3412b87ee0e7c5a18c6681eb0c2472e826d03fe292c07a410f87ee2fcc27a408d8062000438f88d90066014c0878a010ae60232087c0310002259c38f88e31126236456f803300a6044425c8139021e1d64206840f1896280c0ce85fd0bfe04aa09ccc4b1de5043e01880330002014c4b3871f11b22b7c46d839f021e02f45fb8bc0821f1e1c4c340538e3600dc153871f11b623845748a7900a6043c50a405392ce0fdc1cf805308862f041a5830906160c3426f826e821f259c50c8037153d000600080e507ee00dc3c18bf3067d00060198031006e03941cf82410e3e236c46c8ae915be00041848e5d1782043c3ac82b51f79043e087844280031c7c00089c101ef204c4f84001805e01b4471889311b22b7c6cd87590eaa0d744f689e913ce103c35186990f2e35c4430800081cb0e7c2e180e501ee2f02070c0f71d7100ce1fb8031073e03844ed803317823ae405e8d1513b102c63bb833f0e9606fc058813081c300dc01983f701c100c6018837d027200dc1fb815513b603864b389df073e2f041a180e103ce0ad424389dd09ea23ec525893703fe035a0aac03106fa04e475c89d9073e17cc2ba871d11b62ba42cc80bd1781053e64d871c827300c41be8033806604e44ec4033861a1c3c2e1803282730bcc6a64031806e00c409c85c31c922d3a09cc037006226c407b81391382019c1cf83f70eee0cfc3a58d91037e02c40e64139806e2dd41848baf136504c6230829f08a903de186870f006703941404031806e00c41cf83f701ee2f041a18bf3017a079c0ff871d11b62ba4019893712ce13d44de8487137500ce01b803281ef0fdc1cf834501ae038405e803707ee00c41cf834303ce0ad410184df00d21c7446d8c5f15d203dc4de86791376292c30884f481ef259c019c9b713720d7c4764031873e03945e0402f806200bc0198138814b0bfc5bb408d968237e456f875906aa2ada045c27504da05540a784f700d500b6342805b0f062a8c4e8808b005a1d2a045c05b0d0a1e0c4fd874b00b60f9c4f786cd12ce021c3c1825d140a15d43428aa313a20bdc2478c751e5500b6519868500b615ac01689bf0c9a395a016c05b146615ac0458a1b07ce27bc3668967010e1e0c12e8a050aea0bdc0fa802d02f9022e1fc8a3307ce1e0c34286b51dee0aac0f1402d89721e0c12e8a3307ce14241eb865700da016c4f781f505ee281449686cd0ae637d40988ab71b9620c40438897102e21d4452802d0c66303c5ef832d042a287c45d80c5050637e41de819b0bb900b603682170aea0bd41ba81f505ca200c4668ab7100a201c3fa88171c3210ec11b8327065600b414481730b2a03da044c64d1dc5021e505805b141901b65b78991011602245b7899100da25b404689950e261dcc2668086811b2dbc145899081132dbc4c8805b131a01b44c080af130a1e0404480a503f902265b789910f0202bc4c282411302016c4c6806d12da022404680a5040a25f41cc897485970f9c23d412185960482170c2ef07522b3a16bc3e70e1230541ed874a855f054403542918efa0fdc411833480db01b45b7899084730c3c63f4199860e0fdc770406d80da022e130898480db01b4043c97d0332021a036c06d132a1dcc033836100b626340458089011a08e434a806108320a444c085f30c4619dc3a586b700d20aac33883c117990a4603689950472016c6d78060847301b44ca836100b6263464a88c31192299c4498cb312ea0a444c085c104710a46044808d0be6189a036c05b131a1a7464a88bf15be230c533889b045a2de4659820b12ea0a444b8806d198e25e433b8c4685231e4c72f428b80b6263434e808b011a0c5a142c4970b51004646280108503125c2d6423b855e0b6a109c3071dcd07ce186807a81270e743e0404b812618a4315815903e6012c5f08607196a0f920f9c6290c560564386866b09f232d41e9409383e60b8410984f909fe32d4049800a84270fac29b41f382ee0c54280853683db054c28741b797ce26b20dac0cb09b9012e1f58362804b012c012842f0a0505e6280817682d72d047d5413b95a6324209bc961125a28a208fc76b1a7e1afc01c41178636136c4d883771331044e1bb8c5481ef1e9c52985110ba503d60ac83d281e700944e083831435025e5ea834306920dcc05e8a9b0e41024e0ab8a7080a717c402983f70e9e19dc01f40539436286450389d3132a24c44b2803f00a6033c4d6405380a600fc50d80931431014e503803f0cee286c38e88db15d2014c1fb80431a0a1d3c37880bd0be21672029ca07007e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c01589cb03ea031c0388773141601fc5048e45112e228454e882101de10bc4d2838110da0f5c3a5874d0a0e0e5478c89da81df021c3b9805b01de0f5c094c74b1a860cfa077c05b141602fc043802b139626e45048e4511422084063807105ee07d43b9832706ea084c4ed402b8fba100c0158032802301fc1ca8b2b082a00442ed408781de1c6c04340ef81de27fc012807f0e361e0467c80c7141201c433c812916ce0cec52c4129817e377a077c591017e03bc094802b80b61e041d083f700562e240c2833e82531c6c043805b0b222824030845100e627d2077c025017e0ae4063c71b01dd02fe02d871b010e02fc4ff82510be201fc1d587811dae2c5c3278a0900c211444fa40bf817e2694178864b14160ebc17280c7172e0092063c0bf134a01fc3bd8d44817f09442f8807f054a13344fa80bf18de374c063812900c1031e6118a0a817f01fc15284cd13ea09442f880bf1db2282c14f80250842094c6e98c22817f272c03f82a5099a27d412885f1045a24844ed83411416158c0b58897117e205c3e9884f1c1625dc67e8483090a06e405e80bf018e16bc0b3815d038607f20dcc37705ea3b0c19581b90c5e0ac2152c78514160a9414fcb9707560b92128c25113fe01fc3c084cd13ea0d045058d45134a0a7c4e584ad172e009412e8411030228241098401170a276c49e8a7a868301fc52442f180fe0ebc25942e580fe1c6c4fa8a591aa50a7e14f8785141601fc12889ff15ce27d414f8b97054b1dec012429f80fe09444ff8ae713ea31bc50581291412018433c8c2284a309444d2807f114e27d438d8c8f010d0946128807f075604442c885cb15e9094603f864f07563b5a08fc07f0e16108408f421380b6108421640ef941a016c04380b50302311c64c89cb004a19dc2988251080210544ed80ef141238c447888f317c634041338a0d00fe13545ec89a481df3264623853104a210544ed84010cee02d44e58cf90a9e11aa040c08100fa03ba060c7770e9a1d2c33b80c10426106c21080b113de284c50b869700ce28342f8892d0af61f143f388b51106104a109c7770376284c50b869700ce283410989d1073e0e241ce89ab13c226fc65988ab100a33b2109c777037614c45098a170d2e19dc6a18693053e0a9422989e1042607041d489bf1622331a109ce0f1be21dba009c06707363b741e68341002503063bb874d0be21d2c33b825d0fae1a340b2817f030a03044e8821308361bb43308a648427019c5068a050aea27bc1728421077a084a172c2f700ce28342ba845b08ba0b942ef839105e10b964f082e512b626fc1d489aa8427225c4348ba5043d03060338a0d0eee097450285750e9a1f5c0bf818902ca17c43a5867704262c4c0588a05077a399c44b88690916124431981e706960e7c1ce89ab137e1664060801e858b06246d24249950e3d2205cc05b071e06643c082c5049202e2217c781097910b603f868687e70fcc276441382561972201c07f0f0212f416287fd053e2c221c6c30707190a4e3028292877f050c1df43fd80fe03bc0058f170a7d0fd652e875116120bb414743f3908207b20afc42d02bd0fae563874b0c1a28ca1f2c0e3031903f60f180fd03f90f7e34e875511e223bc53388b10c7a14f46c641c580c207121eeca13139a0de44ee43db8cf6003a0e2c1c514250ef60588ab6877336d44df846913c10ed62c2850e87371ddc20d82d683d308140f4407f8e26098403f80250e2a016c1cd870105ea0bf403880b51286272c3aa88f11742299c5f58ced138e266c2e38b4d1ef90e6e02d871304c2009438a83b50736090467c83b900c21d7447888ef1136299c458851f00c215cc2bd8a09172e19e43188ed1143e14621dcc78119f2016c1dc439b876a016c1308713004a1c541cd83bd016a250c34e843c877b1c4c03f8025035e01c21dac78100fe1c4c0128401080e0b5c038439b8e26298c012413783fa059a052c1e302cd00be01780a480db01b409b405d80da01721c5c06d1b99061e036802f030d06ae017806d035503e6017806d01f10ac603682b080af00bc036805686ff01b4017844686db00bc0368b28825f00bc036812e80ab01b402a40cf805e01b406741b180da06c21b1c02f0add0d86017806d1d41003e036800e83bb01b401781dc86bf01b44b540c380da00bc061435b805e01b4271435780da0d5a1aac02f187d08660368218866b01b45cf421f80da00bc10f432f805e0ed218fc06d005e30aa18bc06d005e100a0a1c02f00da050a189c06d005e25ca188c06d005e1f7a00fc02f00da007a185c06d005e2242180c06d005e12fa17fc06d10950a2e0178df2851300bc6df428380da378a140c02f00da38b2137c06d005e1e42132c02f1919000e017800284c700bc3c54205805e1e3a0fec02f149907b6017806d144d07a6017806d0bb1078e036802f0825065e03687ae82fb01b4529416780da302a0aac02f02cd04e6036881c826300bc036883a825700bc036826281eb01b453f407f84c201fa072c9c3132e38fa03fc71500b61c4c01289db01ca01c47b188ef106623c45d0834f13be395411989d701ea270c03f84b713b101fe38a805b0e121c1c03f85c107fa2f545848b5480ff170403f40e58e26009438a805b01ca04ac05a89c302ca0d3c07ac9df122203d2095c3f10e12) (ReplayFast.packedGroup 6 0x154c00540d985ea3ad2045c27304da022c00584f302820aba068c41709b1023e177839d08b101f61c48307034a115c068819f00fa023c1b340c78b86041406c8179008e03bc06385870b4d05e62e1864d02f103660de80d88383236c05f41838db236ac19a40e5862a060a06ec15d0b5216ac24c80dd00d5036e4718893027637ec1b6404380ce0d3c4ef800913c2019c4ed8b411a9e36ec25c89dd0b22244455b86c3090e04d438e81c911b62d844148465008503364668305019901ce18681de801301cc4f1807f001207042e0805b13be019c06d89b1069e36bc054818101ca27720e0c05b13be01cc4f1806713b6036c4d881c1133a0b244eb40738012016c4ef80730b8207ca039c05b13be1d4c19c88f11136002406d89b100fe33e405489dd1c8a270a004c9d900b6277c0e080af13b612dc4f18009090215d4039818113862a045d889d48013276402d80af13b615d406d81c100fe195423b800883e71b344eb878104ba2774361833a81b709841a781f300b6277c1d5878104ba02ac06d41f3838201fc1d58af51dae193c2e541c180fe07040f981fd0e62171457a41fd8382171403f8ea683e7070403f84bc838301fc4ec805b13be0eb43c0873b0b8e24d44eb41b99b1a13a408441278e2e049c5e1410d885610a400586bb0d0a06e4542854b021a19c20dcc6850e0a19bc086c3c10e9503861f68309067e038479c817f03aa04320d3ce2b1409064e2b085f482f3031c173800a82c713942fc85d282930ea46c0413b91c6224c46c8adf091104de102885a823f07d4293410386ea040a08bc4af027218fa08ac067010e15d44ce89051336266408b810385ea394c6cb81f5119a1f143818ab71e5612c43fa8875114a29b4410886909221b6c2398e03061503f61d6845f08b60a7474b40a5872a1dec63c83990c920292076c09b02d20522074cb73175d038e5718de08023040c1f3801081b7277465489d6819b22bc55b865b0cba0c0c27484e504be04da062c57b1c7d02ae03f85c11aa50296052811f04790296210877b0859023e0e98226810701f42158a8e80f70314066813680ef10941b74045947e0d5a021c71d11c6224c4708bfb089e144c24980fd1089005667c825d1b5e009c1fb804b002a1d0c47d868b01ce3414021810f1d720e8c1cf81bf07ca07cc3878e6b0b5e04cc2388247059a1d940d3829302c5010e073846f0936161c0474015804e012c1fb8daf19f2296c3a780151612010c14a8269033208ac03b80451ad201ec7b188f116a223a4031407b943627f450c89ad007e270407685630c5e04ea03bc39f1add010e01383f70e9e183458485f11b5e33e452d80770e1a19bc3398695194a15340058f0105c60b04199845703662dcc3aa804280ef009c1fb874f0c1a2c243078daf0096005467c8a5b1d7201ec04180771e5a34145e081e706e603b47b188f116a21c94031c06313dd01de03b86290cde19cc652854d0382002c17182c1067a115a041c3f70e9e00546d7825d14b610fc5e080770c5219bc3398f0107d1012e1fb825d061202ac02583c9161209b43db80ad087e020c5e0404b8612097447d868b1b4e039c03d843f12060ad46a8402799f2296c0258027014a285c4fd869d0eaa2ce447985f11a02337c1e440a594b633e46d780e30096009c1f380ab0e3a236456f88e31126036c2f88b0904fa337449489f91352282c0dc855f04962e5409e86b30149036e52d802707ce1c744708d0111b22d040558daf079219dc133822101d102ae2c2860509ea054c73c81790769009e02580e304ba36bc67c8a5b0156373c52d8cf904ba36bc071804b004e02ac38e88db11b2238c5b08b6515be224c06d892913f226a44f68a0b0eb22e541c2813d0abe0bdc61b826e81b709746d78cf90096296c0718cdd0157011450b89fb0ac61a7459c87550be223cc6808c3d0dba19dc168874f07f211243288cf31e5d009e02580e3008a33e452d8605032613d43a781650cee009c4968a1713f627444f7869d187a230c45f889b14ce2b7c7058631022a1d5c246826e804f1c744708d0101b6009c05589ce81b7279440d89ec804f1c7446d8b610c72236456f88e11a022d9417b802713f226a42058b95070a10245fd8c3703c612340b34027804e0e1440d89a0804f009c71c840b1d8a078c40688fd01b608ea0c9c25d0e8a0164519844907f60f5c6d78cf914b6161414684f917c207f41db898b1bbe3cbc4c9819309cd088666e804a83fb0fe4226844919e502ae4e389431879012e071804503fa33e46d7825d14b60a3401f86770156012c1fc844d089233cc79340e39b5e33e452d827b0442286c4fe871d11c223644298b4119fa39542418a0f1d16161430280e311f6012c1a384a0844333e45cb8cdd13f507f66d78cf9143627f43d68a0e8373285c6608a18820b038c082400385f20bec31a80031e9500563068b090c0a09ac00a416b870605aa082c3a9020905ae0fa8afe82131a5c6c6865d1bce1b6402b87c281df011c1cb80c70016088c077806b0932138429485a881b3042415f40c7808e0e5c063806b0a8a125c07782211b060362077c2550536095a063c4990ace138205fc0870e3a2832043c0870ee6016c05f89b900fe00ac4e580c71b5e2c5c11e89ff0be2090408f8cd513b627d474e84d51349031e05f89b9010e)) (q (ReplayFast.packedGroup 6 0x1fc20c876d0aa6191401c81bd08be03f41268133017a12d201ac0290f0201fc0048abd08422b445e984190aa600d409380390102067c0de8d5515b500d60558029157a1e040424029805200d40528008806b00a405580af0c9e192401a80ab00521d4c15380af0c9e0044038807f09aa02440628067004e17cc08a40af8ef602bc1d68d64815f02bc3a982a7002201c417e834d0ef6019c03f805b1dae0eac0b0812907ae3e2405c834d197e11fc71f899882c301fc1d28ed7075602bc3bd8b17018a17c408ac34d0ef62d2c08a40af8ea60a9c1d2801100e21454048cb9d133500a605580af02c200a4114809082c301fc3278ad0815f02ac0578241004a00440c08070818b02bc120801100e202e65ce89a2815702ac05c85c1127502e6055801100e201fc1308cf90f0210bc1068ad1004e02e42bd89c705ee084c0fc40ab80fe10bc004801100e201fc38d80ab03fa05842e0826119f202a457a8373018a100420381e4818b009c004801100e20bf428f851d048a11f4062899883fb0024055801100e20bf44da89a101f60dec0fe80270d7236ea0fec011044201c2055c3ab0156268407d81fd138e089c115c261004d089e00880711b762e844788227175e0092113c07f1492088e67c838683fb03ec008807106ee07f467680270443019c62a802483fb0ddc008807100fe1c6c43e882d17b21fdc67c840103cb10440b94029802200a20c0c1af001102d60338026810b01fc738401183ca004400480b505ea021402d826103022f3c0308027004a10042bd8a6283cb07942a78c9883cb07942e283ab0f0232642838c4683f31f3c01241e580fe0eac57a40b580b602140308011001201fc0f2802504c202d40138d7b0eaa13544788445133507560ea83c4839b134c0e641e5810a1dec20d842c835732ac0dc411b99da2662085cced133502166238cf90f02042c02d80b5110a23ec2f8817f015e046c0d583d30cc2199c04280af0022034401286170802147c3ac88f51126187c2ab8d0b0aa9046e67c81e511f61e04085817f110a19841e8811b08020bcc0578241004a1a54531411b8d7e046a0f2c8fb0f02042c67c854f03ca22140c38177179e0f1c06884fd0ce9061e386818683cb311c44288fb0a4a05fc64c41df87de1d146ad8b08839315ec0e0ce7b0b71046e21584290235039631580e4835b0f647bf41ab90e60cfa0cdc273044d061e314866502a20f4a008c781002105e603889ee82e7009450d416b83ea3ac40b5832702e606c209bc74f07ae3872086c13709d502fe1f78743017d031e3a780bf913209b458440b38ed60aac53040878d6a1dd43428c5d021a1dac65a83f10e0a0aac344404585f60812019c26507161892013c027018e1e0c01982d7016500ce0438a0d004e02fc4ff803313962484200841501a2276c29a82f506f21c8443588d9095e0112059c179004e031c09880bf13fe00cc4e582cb010e28345078a09183e2e4405988f101e2276c5a88c0906d505e601380c70262283c05f824107ce0bcc23d87cf141104c63c183e708360e6c192876b0c8a37c43718d84818f009c0438a0d0e3a236456f80c71412307c507877708360e6c3318548818f021c5068a0b0e3a236456f8027018e077c06ec3e70eee106c1cd85490ed6163432240c7810e283405f89ff0e3a23645a082a911c229e446d8241004e0ecc01989cb1242066c098863f06be0acc0f640bf804e296c50580dd0027296c1f38daf0eee106c60a874b1612183430782990025009e01980c7097205e44ff8027141202fc4708d0114b6282c2b18697047d05e60438a0d0e3a031c2478087141a27a401989cb1242236c5b08a9703ee07bc0a087a50f4e0a241418bac8283236c5b08a9703ea23844298b6515d2123c0a08041070a09c435481aa8283236c5b08a9703de07dc5fe88e110a62ba424784c50982145c253831f00f617fc0d5859a826b123c38e856318ee2fec46d88e103ea07dc0f78853030e131406782830c6d038638e88e114f208941ad40c78066272c4f482f7018e09040438dc31419031e06381c9141103760bc8a0e818f27d40438a0d0066272c06e859103822d8445880e106f20e0c1c289db13722694063864d14161a5c09a8ed10a3220a2070c087141a00cc4e58a5b14161a5c0a040dd810e283401989cb13d20bdc1208dc2815b170c06e407987c20c241a48345073a080a019c079141e00cc50481f3035901e61fb80331412021c5068daf0f921ddc4ff833f15461c740b281890cee236c6828b61167a276c248848b0c66079c75f834b06020e744dc4033810e283438e88e31126236456f865707ee00cc0cc81e700f2317c3c1867718ba1d4450785f10eb2188420081b3165900ce1fb8087141a1c7446c8a3f15be195c49089db01c2282c03c8c4b026a079c50787c90eee00cc3a58b090882141c14c893d06e60e7405689b913d207940f582fd0afa15fc0fc835881c3021c506871d11b22b7c32b80e113d22ebc17e8a0f1b86340c12041f984c60c5a070c783182a296c07041f387ee11ea0f2c087141a07e44f441df8eb2283a0e4cdaf141e296c0d6c1791415067e2108777092a06b4093419b833637e206ec15d050a03720bcc08719ba28320a0c71f11b62d8470588e114f234044588e450cf2382432d86d90c3a113c0f284ba81df) (q (ReplayFast.packedGroup 6 0x238c44985f11d360dcc0a0816105de1e0c230414183a6277c1f389d5029e07e4053871d11b62ba40a089e3016a296c5f681e48283029c0a781f90e3a236456f8911138612ac205840903c61e940a08a5b13b1074e1f38997029e07e42568871029e07e40538fb1002a327c0c0414f814e074c05b814f19ba07320e9c161014e2b341b9864d05c2011c177825903a63074103412185c219341778120840f0b8402382ef0c9a09ac12c414f814e2b340b0804706e6053c177864d05c21df403b8bc504b221ec0e982071dc5053e0538acd04d206cc05b84b91386053c4ec8daf03021b0c05a80a7122206e638e848717f6236c47081ef03ee20cc4588d010371053e05a80a70be6053a134c0a7016a09a405e826f03ca15d42f98c0c84df029c05b80b5138605842e18daf0eb606040788487063a0722134c16106e635742e181e50be6029c56681e502c20dcc2b982690e3a236c46c88e315d22d0444985991bf22b1431080bd01e234bc0d98d7703f109ae0e98b8d177d09a60538aa903c9099e34e80b684cb054c013402386360e0c01142618aea02cc41981431c9e05e412dc13f07a5094e1bb807084733ab405041c784b63542097c251025d062e38086c90ea9057e20a83cd047234a422c8d611a5904be123806a824b185454981d4805700ac0e3867702f2045e3c18d8480bf1d2c3a48247146500ae055867d005605cc02f86770cf6071c08b8005066e01fc2b9812514c62be440280b30552380c137411785ee0cdc03f40c98bfe032202fc05f038d03d60588a6e813b06d47a980268107339c4758efb04a502062e18b548057071c015805f94b6021a015c0ab038e00ac05a85f30aea1dd433e867b016619dc02f876b0ed23494040800b0a8e1bd4130807f1946028432680b9020609940538143084e05e202fc0b50be615d42c88775016619dc38b8a5518ba029c0c58ca304ae028429486f50c9a098405c810300fd00ae05a85f30156071c33e867b01661a5435e86bb0016063c0418875114a017c6a7802b1566045c05c4083816a15ec05580b315d220cc466814318da165c72782f302f20274097813f0386020a02fc1c7016a21d46a784af0af616e40788ab3114a1aec34a80b30c7e082c07a80a702be017a132c0b510ea353c2578ab30be600ac452857b0166040c05387f90d2a191431f818f0271098633b8aa4828720cc0a184e90ba50646257848b0321050e41988cd1c9e0c0c0a141c7815619e405240ef9afe280a066c8db019a236202accd1147a22945338b61106622c446186330cb62a446f386d909d21f0c0e38054800f001c38e807e800f09843bb82f3000e09944cb839b1bda0f9c1e7876b0eda0b1c0d480ee800f0bcc3bb88e114f2108438b8bd30ed61a542a98039000d099620d899704c3236c6de80b4847708ec16f404f80a2013a111c4150445097e3bb83ea820f1ddc08342578ba2184212ac5d10c2d009e2f6802684a717a4013415982b2009a128c60b004d09362f0802682a7054c013415782ae009a125c605004d091e3048026848b13fc01342418a02009a11fc4f9004d08f626580268457161401340578e2e106c301830f07aa0dc202ac27f00ad013e027805484531b3455640c381862bb206cc37901b1089e31c837e84470e4c3b041278842049a0b1c7430a0d04661c9811880f715d40b1401d803a01ea07cc7fb01f1008601083608443107453e41058b860412083c3f7020d06ee63881ba84271ddc220420d873a203a045c275011507f655a80b283f3304c05041e5968e021a0e6cf2102e506f656c80b28047008c05c41b58bca009a0d3ca23014a02ac60f8e47152100160028e1a833f00140d34181800a0f720b0c0050771030600280c0826700141de4129800a11ba031c00500c502c600280b080db0014036408d800a023201fc005007d005e002801681a700140694123800a358a08ac0051e6103f60028f2e818b00141dd40b9800a26fa059c005125902be00285cc8157001450940a9800a0ec2053c00513c102960028a16814300144fd4091800a173a043c005140901fe00289d080e300144d54067800a1c6202dc0050ca500d60bb83ce805736ec2bd80a301423752014c6b5010e1dd43428c8b18ba0fe451980b30a462f32012c00513c238dc4f74011800a27ec1f189d080131af40054005800a15ec1154005806a00440388005004a00ac20084070012397c10581230051001601a805b04460012015c63b0051001602d802b004a019c0028b97005100ae01a83f700fe11dc3c0826100ce0e84015833f037e07341d14067805212e403f80350b9602a2030c28f0ea100d6130803500c22724008807105ee00a41208e9e80c3009c01480110e36019c0b9877b00b633e41098061132e0b72033c02909721d4c02d8cf91af60184013801100e215ec32f4035804e00a42f9805b0aea00440388d0915d222343ea82ad036a273a014c0ab005227cc02d89f9006a009413080270be60e9c05340358052019c4d08035015627cc3c0807f0b962d2c5b389c680cf02ac01489f30f02019c21283fd0a6a1004130801100e200d417e83a7004e016c4fc8919010b394c2f981c9119a200c1898f2b02020d4c45288070922089452783f30ba5019e01a8029015627cc1d68515002201c417e8261004e17cc1d3878100b6) (ReplayFast.packedGroup 6 0xd42f8824b1bf607b409e855f02f900d61f383c90cee350c3188483025238d4571803480eb024c38e88d915be364c46c8adf11c2340403a8b09079219dc5118c4b0451024e1ce83f713be1c7446c8adf0eb2100420389ed0126354451881d5057625620cfc0a705ea067a0bfc67f0922075c0e641699406247450080ef0371050e46682f505f61b0c10f40cd91b623645748833119a2d040ec81cd0b3217541828d4f028605a40a2867d019a1aac17f412599d60fb418481ef14ba3ce40bf8124801b17cc2ba88db11b2238c09d8ae910662b7c449800d0b2e174c1ae8b9508ce0fca0e7c72111b22b7c46d8b9508da370c14581ec801b17f400640ed8aea2ba407641679ada2382051c0b312aa2e4460f85b7014623c44778d23174222c46dc8ac50cba196c25781cf021900865b081670d8a2ba42368289119a0bec010859b06421be2076c8330b3203b472741679852059a0fecceb125604ba0dac247036907e60fe890c83ef2e24128824717aa1f5a0f7c3ed0e95059e362816683cb15d42fd8e0683bf15d465741d38cae23ec44283cf027e054458185d6839b15d42488e14837f054c29241af9f5a03ac6cc41ad93d626cc77889d4808b0be402241ab8eb21d542008695018d06761f785f116121d142ea826d04b50656290809c829305740d681491429038e6a180e2831b0bd4520416193c627c417e8dc481071834115808302c216aa041c22b010616aa0c0c13f174505ee676899e810708ac04e80830b51058611f809c829f0fb451b414994b628640a0c679007d03d605380f502f1027e60f817280ef28cc30680810e1e1c1c1c9836b0872069412e82ab0ace3a02026c3e106120d241a2839d056a1852019c70d0c5618a428d40278e1e33bc0ae4011847e19ca002c161009a009c01980050f060482002c09f0142004405a81cd0282052400284ad19762e8453380770b79052604f802d009901de1a9864680230584026802700661e0c090809f00220502004c2ef0efa01dc004864d0471035612086290cd902de20686b3043a385a042c783086e1d94218875106d22b2a026c027010a28cc3a7809f004e013412f81cd049617c4052814100fe0bd42bd879f0fce03540d78401110605e466781de809b021404f814f039a079404f80a5028201fc17a80b702c20214128806b05d61d4c5198033004e0524023809f014a0dcc2b980d503f60234026814d829a184c0bd414d8e1a18a40ac83d281ab050404f807f05ea03540c04085813e02140c680330292009c3bb814d079202320a6c5710ae60204043404d829a01320c6c18d010b18340f282470aea027c052814100fe0bd405981c91b2e0d442588084831b009c3a4417b84da3d34068824d1db905260a480b5013e009c12f81e50be602842ba814100fe0bd439a4149839a027c0a441718d3a02920a4c0a5172e0282090c1210111027e38e88d915be027c0a08379000e274c133875481d32b7c0ce8d3d03d9027e0b0814106f200cc1b9809f05de001c4e987831f7611842f881b311ae03a44e2409f82820de400389d307ce243c4e2402782c200cc013805185de29743c1814880670504566825300fd009e0198171039a050401380a1014a19dc04f817b00a234f44788a670d3a00cc0138af7014105ee2ad86a319ca3b1204fc6770d4a287437288f280a300cc0b881cd02c208b40a0807f05ea029405981110cee078c0f687c7101a05ec0c685730afa15fc13181ef0c66225c4508b6115be208446086df04760a1c028809f065906363e287e714da340447886330dbe07dc11d417b8066009c0508563014905c605a80330af6009c050814100fe0bd4052877702e23a440624171816a009c01980a1028201fc17a8677151607920a7ca330181009e01380b500660dcc0b0814100fe0bd42bd87e7156e2334447886910ea053c0d981711ca207920b8c777008e170c0608a3318e210dc295895301021c1c23c8d950ed9053e05a857b008e053c04385c301821d6c51980f10a5614b44a9414f8af617cc6fc859901e20af2013c1cd097200cc052807f016619dc0a0816106e6009c0c081c51a86053c0b885751c82312c59388f111de23cc0d38a67106622c4680827f035505c62b880470cee15cc04385c3049602042d4806b09060bac1518631049e225c1058a9d16f1053e17a80d5919a23bc625402782c2050401981cd014a01fc47d8059020a079406a8251004d035617a80b78aea343a013c1bf004e15cc0464033816e00cc0c0814106f2001c65e89d2806700cc0b0814106f223ec02c81bf020a079438e88d915be03540a78251004e27120a7c00713a605ec0a040d5800e0c444e9402782a614940c6823d01aa0904013403386e605041bc890d0222001c4e980b703f219dc16a8c4d00b200cc599414987f60522004c77d05de3b8c6b980088283029c0e980b7040e07340a0814f03f2270c1c2891106e605c4019c401006505c610381cd1666029a019c71d11c6224c4708d010ac6332c5a281b302e2065422b82d104861b74340867f0d4a00ca103c0a703a602dc0a0814f03f2270c4888373016a1ddc38e88db16c22ba44178bed13b20ba412f81810e9a06ec41484870d8a100420d848d090a0c8c0f7831d077e27520e9c0a7159a0dcc0a0816105de074c7dd41b5847e06d20e9c0a70e3a)))) (q (q (ReplayFast.packedGroup 6 0x236c5b08e0b15d2052c18c88e280b324c409a403d822224c40f285f31c1615da018c00f1432006c0108017001e00f4125822b00d600c201ec00f00421c74471889311b22d0400b82551a9e36ec25180f1007a3c9c1f38415061e02741678d59033500f600a81050b8601dc27a8d6b057d00860078a190036003c4e989ad17f2236c574803d140e24245b28385002e2864498806b0796008201ec00f1432006c00789d3135a0e1400b8a1900820f2c01e824b0456016401f86770e9e04dc24c8a3280b3092c0488074807b274c4d68bf911c6224c46c8b4111c229e446d8b6516c20e1449881930af6135c6a78dbb186e2ac4257805c802f003c50c80170037050450a4017801e005c00d8a071432274c4f182f51262038200dc01b001e0344115824b00633c9c00a81050102022a00dc00f13a6278c17a8dc4802f003c4e9811511b62d944f189ad002e006c4e08f27023e03445034021807e032c0678ac88037003c4e98a19022a236c5b28005135a005c03989f10d5223645a08a3f13c60bd44988d21080a00fc0ee81b0802f003c4d6811511b22d04711401194660fe42268011047e0f0c3d5824e801f006c66e80210726005c00783f7071a3bcc6e1400f99ba006c0108393002e24a44e78031137a3dc46ef802303ea0f9c111871f0366236c4718b6511262da40078c5e80633dd466e801b00420e4c00b803d1b863bcc2bd8015020a092c035808280431c7446c8adf1efe337400d80210712005c6828dc30af602a4779402199ba26a4494801b139e2fe41c288db11b22ba45b2883315be01644de8f711bbe07d446a813f1c6a00c450881230df219ec241800f0e02008450181490b5e17c45d1824a80432fe446d8ae9070a0324010403180d600c4150405999ba26a44e78bf91eaa337400d8391002e26a44e78dc31de615ec2b88cdd17f2238453c8a1f11b62d945b08385186e236456f801b002a1d64063824b1466016424c8136818f15fc2bd806b049627b43a786a9050219dc11340bf961213d2034c2b501ae080c31480690ce6095c12040a987ee039c12584f4813b10546f640838106022e51984f480d70f9c20a88d5061e35643db8ded04e6022c0ab815302b208f400588fb00d618a433685530369010646a8e35006100d6115824b092e090404e85ae80630c3c46a841507ce35643db815d161213d42d78015092e054200dc03500361c7446c8adf1ec1006e00d80351e51006e00d8031000200d408880bf002a1c7446d88e111b22d844298adf1d8a02a44ea89d913ae38e4205848f0ac6078c26287a5008208d454b40a9806a00c400d8001002a1c7446c8adf1d8a238442980bf02220df405440bf803600c4000803502221c7c46d88e111b2238c5b08ae910a62b7c44980151d8a02fc48889d513b2275c71c840b091e158c0f681e3098a1e94020849f05062cf42ce862702da06c205fc71f11b22b7c0008ec511b62d840888d3d143a02fc0f6822d021e17c45d7891513ce279454b82d303d60a2a05fc71f11b22b7c47088531d8a02a669e8a1d03c61e946e8804113ce2e6c4f24031806200d600d8cdd0152000472e8d7d006902a666e89df07ce006c00289cf05ea02a4501872111b22b7c69e80be8153273c0c6824b0e9e19dc60b822b049600f42d4403593f2280c0f38c768037006c01a8cdd13be26f471489ec803700d400d80a913be28444de81670e3902a6054801b006a368438f88db11c223644588a7915be0364063403b8aea17cc01d40d99c621a6420081c71521031e5118e3c8153006c1d980351b4202a46db88db16ca031c4948a11137a273c091801703ea0f6a063c0351b6e236c5b0801b018e277473689c2818f00d46db88db0036236456f8b651b421d640fc840f081a384427d8c4b05ea078c0b589ba80f30f9c6ac8078803700d4063871d11b62d9400d809319ba277c4de8a03139e047c4d4409387ce0c240fb806704a2091c035826d0f6e185421f86a0803700d4063871d11b22b7c32b83d90eb2100403c80930036280a03cc30914621edc07580788037368427d871d11b22b7c1ae875911c62d6c00d88db16ca024c4ec89c9136e103c17a81e302d5031e01a804b1b6e23645a080d1018e277c67689a881a3092c03340c7809600d46db88d916822b7c46d8b6107ce0ecc6d084fb0eb20d740d58677018e267426b836c818f046c663810a817f001439088d9147e2b7c0fc89df139e03640e74093800a00343904035806a1c7446c8b4115be2cdc285407380e6019e1f3806709ea06fc11e407387ce094412388fb00d609b417581fb0299019e1f3874f09ea099412082450cce05dc0688dec806300140184035806a30ea013c3f7073a00cc01384f500ce039c30d8073092e16ba01ac03500963dd201ac0051ee6001439088e31126236456f88db16ca2d840fc83e7006a12e43aa87590d2a0adc2008a57017e031c0ae84f50cee05940c3806704121c44179869d0c622e5461b89a90a260cba01ac015006901d611585a9032a16aa01ac075000a1c8401a88d915be2d0465080930ae205742dc84a916c6070c252835d01f213c2049c005006a1c8446c8adf11c6224c6508e1f01223ca41e485a901c616aa01ac0050e42238c44988d9147e2b7c46d8b6103f2277c50889cf135227e469e86c501b21d64200840713da) (q (ReplayFast.packedGroup 6 0x23340e4887111b603c425687230fc627f41c2864d135a014422540378f062f4c2108d49024d009e1778783005a296c0f98029004e281c4e9816f0be6107c1b781b6806b17cc3908b3502762c0446d88d906ba03b406d87d901d100464ee8d9b13d5002e001875300160044017c2ef0f060fdc1ce8851011e24cc46b81a114ba00bc0424011806200440058003006a296c188811c806b15ec0028033932e2892018c017000500be17787830c9a2e2c0908a3300c1004e1fb80948017000c008800b005e005c3a98013062211d200bc783002d00be00180270d2a004a013c685003a0bbc3c186fb0112150c7578c2d0e0a1c34315847b04420fe413b401d87220f9c20a8bbe80273304008c00b0022021c2b98003005a02ac3c186a701ea045c0928051006100460058087072215cc001802d015600ac17787830d4e28d4050864d171628cc5df8461080210540d28a6302f235cc17b8a5d126601fa005ca5b000700040098003002205ca001c001000602ac015801d0b22002c055802b014a1a743a980b3013e2e5c32081a700aa390459388ef11e6072c13f84af106622c468081088017164400080a5172e312c72083df11de14640054003803a0004052869d0ea6004c059822d002a000c3aa88f111e6226c5338d010c7e082c013867711f6113c0b2804f030618c2013c0d1006a037c115824b04ba1d3c5198d35047e06d424c85330e0a151c26140038002007400a84b9014a1a74009857b166e141455f88f111de23cc10584b1095e226c4198d011bce23342bd839105e6000c03f83f712de369c05f400385e6164405982f7000601140bc81e710b60f9c20a80e5033a074c3a7401d8002029434e80870ae6007401580330155007600080870ae6029434e80b3002a12dc63e8073095e05e432f87551a1e01fc47888f311ea0c1418180371136348c5338d01112608140388db90c7e013c51c81968027000405980a5014e009c01580ab0d2e00bc0b980b50af600f403f800505ea00744048b0f119a1f147338591002612c42578825116a05e41ab8ed1062e211c3e1401d8002029c01e807f05ea001405a857b014a1a5c043819f10121f143818e67114a12bc5368821092232ac362801d06520f5c060403d80020fdc060402f8002029401380ab0d2e00ac05380b3045a312c32080b7164e069c478821b04fe299c16d85e3101a20441aa802f0f9d00ce25b80a28063029c018807e804f000405380b3014a00540138173016a36bc06e857b010e05e4058817f0be625340c88025026623340e484b1006e225c43488a5020203fc03f8e0b03ca0862013c001002a029c052869d0066009c01b85c3020a01fc17a8d110496034404140278ea6029c03880fb098e092c068802702f2044c03f40338ea6000405280870ae612dc039808c802b000405280a1002a24d4043403180e203ec17a80870ae60702010c3e702bd005e02f869114ba04bc5e4400b91621432000c00f001600043bb87c9020e02d400b8257030a1d4c15383f700ca11541b98aa50cee1c8c46d8b61119a0bcc6018f38802f002c000800f154a19dc3e485f11b5e084c584801704fa0dcc1c48013004226f44ef89ed10261c8a010c0b50e46236c46c88e316c220cc5a088930c7206b42bd81f11b7608cc02180fb02e9002e000800f020e1f2405a839d002e095c000800f0f921ddc552839d0376108c212800b08360fdc0ad82c503121c344678d43102a04b43b44017954a1f241098162801f005c0008777001e1c5c210876b1c1e19145e94017802e00040078bd30e2e1ddc210876b0aa61a5400380230ea636bc2ef8039054e046439188e111b229e45a080af0092016c011863d0c7e128c105806f06e21fb41798c66802f0004007801197a61c5c3bb84210ed619643bb839108422f4c38b876b0aa6177c0968b170072068c0dd836b1542116c0f086730a4628ca007c001000e02d4002801113be0bd40078e7f140500460078001000a1c7c46d8b6100222ba400380b5002e15d47018142802f03bc0b480bb05a900463a982a701ba23e2007c0010026265c0028a410169000600883f7001e28640008d05017a005c503871d11b62ba401f801b8cee1d3c2f88c6c802f06640f383891a0a0fdc1c680e7090e285401988fb09ea2c243dd82950536184c03e4001801e286400883f713c6005c4e0837d0e3e238458d8a790036281c000803f1e32085c33b8b23142a1d3c34a86d10be2091c06a8237061a079c31780968003003c00d8a0713c6005c4e0837d0e3e238c44988e114f2236c5748a19002224c45f685750be627f400089ad019200fc112868106c5006e00789e3002e27041be871f11c229e450c80111e32285402580f6802f003c00883f7002e008438e88db15d2006c503839d07ee17c40978251048e08041068343017a0c342ce8ec700021bc2010c3f70496006e3a78677007d005e008839d001e0fdc00b8a070aea17cc38e88db15d22d0c4664017801e278c00b89ad099e08c200bc011073a003c0a781608023003c50c801b001e00c4503871d11b620cc00b80111e4e01ac46a85f3030100460078a190062281c38e88e3112623645a088db15d22d8400b80210222274c498803d00b227f4023803f0cee01742f8806b0726017c3a78439002218a43158d831541017638e88d91682) (ReplayFast.packedGroup 5 0x29407e8d1101a1004e005807f000602e40fa8173001a00ac0558a5b18ca0292007c3e702620302006c00b010e01fc00180b9000e029c059800d016a17cc2ba8102801b002c043807f000602e400380a7016605cc006802d014a15cc0b8821716b22de4264840d081e2294258835f03d900360058173010e01fc00380a7000602e461780aa801300244f3400b801e296c0078017001e001c002857b001604c4019400b8af6001c002800b1262278c4e98a070e460bd42f988db11b22c140618c8700362ba45a08c6b1c1a02641d981548017003c003801507660f9c23d80050e42002c0068a008017001439088db16ca07e40018009139226dc4ec82f51f060f6c75840098e42236456f87550d5a0d743ac88db106617cc2ba8d1501b6393c2e9813b086a026c27481e8800f002400383070712002c3c181fd06620cdc162853104ad002e1fb87831d72369c1fa400780121e0c00e800707ce105446a830f013a0b5c010839300320d941b8829708ba076c1768278800f004c00e800b00121e0c1a68003004e1fe400381270af61a54011818f0e46236c47088d9037a233453c8b4105860bec2f1863f156204e2013c003004e274c07983cb1481009e0018ddf138a27ac01187230af62d8c46c8b330d5e1ab45a08bb706d90076005800914b600a400982cb003715ec001801513a603cc1e58a24802b000c6ef89c513ce008c01a400b80fe004c004802d0f06002c0bc841511aa0c3c52d82d7027e021c01085f307262e8c038849d1105002e009857b00160022009c0170011002e00180b9005a00ac6d88897198d00260008003017200243bb8bd3007a01fc0fa800b005618cc44b871708421dac2a980b50af6049c01c8db10352015c0bc400b97a61c5c3bb84210ed6154c05a8753000602e42ef8daf02320a9c04380dd00e217cc0bc838105ee2bba004c001014a05cc004819903ce002c0158c650155002e000817300120c1c0cc81e71a0a029434e80bd07ee000c05c875511e2226c6918ba114ce085410885e3143e002c75c80a900e203e46dd400b810e006c3194009800201fc0b98003017202940048deb0155002600a8001000603f40b980a500d615ec1f384151ab20c3c3db88d5027e1a7468784b70316021c2f880ad0081000e001801300120a4401740098006004c018800b0262265c00480051481002e0048013000a002c018857b13c6249c4e940098006002c00980310af605cc03f80a702620bd401280510011004e005800305de0e4401b80310f0615ec013801d07ee168452d808f1266281c0d28a5d002635cc32689fc803b000c00e857b02e60bbc3c183cb13a6))) (q (ReplayFast.packedGroup 4 0x21c2f98575007621a453b83f7005a03040b980870be60c240268bc1027e0e7c72780791066100478d400d8012021c00280070006003405a803d154a003c2ba8a5d17e60092006c009015600ac04380030172001c05380b3000a05cc00680a5038a004400980b102f2101c69d88f7199215742b088f111de31646fe8ebf03d60432009c3f70612004c0f38e5d06860d240758a31087e0ffc0d781ee802731643198fb301b10046004800d014a021c00180b9000a0fdc00385f30aea03d46258b271c820c2447782d9092222c43348260801b002404380030172001c05380b3000a005c00585f30aea02c40bc80f50fce1f1435786ad110601ec119812b0ba617542748147028a01b400f820f03a100260018007000a000400b81f3001600243e485f10ea60a9c5528a5d17e636840068caf16d605ea006c91113ba27644ea80cd0e4500260028001001607cc00b8007000600244e089bb136226dc4d9857510b900260008005000e002c00b800913c6281c4f8837d03bd002600380050002002c0f98017001a0df46cd8011122a0022006c00103e633dc4ee400b83e61e0c0924005800e000c002800b017201fc00680130eee296c00780c5014a03040bc81f51c8a0f5c3ce4015849205e2009c00b02e6003403f8007014e0bd40018013005a) (q (ReplayFast.packedGroup 2 0x5cc00580a518962c9c4788c5914ce08bc069400b800a001c05380030172002c00a400d8012296c00040098012001c002800d001e05e41fb802d018205cc00180a50172014c053400f801a00140018309001e07dc03380930e8604bc128839f1cba07fc0348bc0801f00141848009001a00b41fb80c102e6) (ReplayFast.packedGroup 1 0x28009001a002c52d80010096001c001806280170014004800b001b296c01e400b801a02ac01580030172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2170212 : (runProg 6 (evenMask 217) (s2170212,get4 s2170212 0) p2170212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h43 h44 h47 h48 h50 h51 h52 h58 h59 h61 h64 h96 h107 h112 h114 h115 h122 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2170212 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4118,Z882,Z882⟩,Z1534,(R Z2354 u62 62)⟩,⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),Z1687,(R u50 Z2766 50)⟩,⟨⟨(R u43 Z493 43),Z3901,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1232 57),Z1895,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z670 70),Z3993,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u57 Z2081 57),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z926,(R u96 Z1567 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3783,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),(R Z1745 u114 114),(R u51 Z2813 51)⟩,⟨⟨Z554,Z3921,Z554,Z554⟩,Z1277,(R u70 Z1938 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4020,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1414 96),Z2147,Z3339⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,Z981,(R u96 Z1621 96),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨Z425,Z3827,Z425,Z425⟩,(R u71 Z1146 71),(R (R Z1823 u44 44) u52 52),Z2847⟩,⟨⟨Z586,Z3946,Z586,Z586⟩,Z1316,(R u7 Z1977 7),(R Z3104 u122 122)⟩,⟨⟨(R Z787 u112 112),Z4047,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1456,Z2263,Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3670,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1019,(R u96 Z1639 96),Z2730⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,Z1190,Z1851,Z2886⟩,⟨⟨(R Z631 u69 69),Z3973,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1365,(R u48 Z2025 48),Z3245⟩,⟨⟨(R u65 Z835 65),Z4074,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1508 96),Z2311,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z897 u114 114),Z4135,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1549,(R u126 Z2363 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),(R u50 Z1699 50),Z2783⟩,⟨⟨Z506,Z3905,Z506,Z506⟩,(R u121 Z1249 121),Z1905,(R u121 Z2938 121)⟩,⟨⟨(R u70 Z677 70),Z4005,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1402 96),(R u121 Z2100 121),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z949 u115 115),Z1575,(R u121 Z2531 121)⟩,⟨⟨Z391,Z3789,Z391,Z391⟩,Z1110,(R u43 Z1751 43),(R u51 Z2818 51)⟩,⟨⟨Z565,Z3931,Z565,Z565⟩,(R Z1292 u58 58),(R u70 Z1946 70),Z3086⟩,⟨⟨(R u71 Z727 71),Z4028,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1418 96),(R Z2164 u122 122),Z3353⟩⟩,⟨⟨⟨Z188,Z3635,Z188,Z188⟩,Z990,(R u96 Z1626 96),Z2690⟩,⟨⟨Z434,Z3831,Z434,Z434⟩,(R u71 Z1153 71),Z1831,(R Z2857 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3950,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u71 Z1994 71),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z800 1),Z4052,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1466,(R (R Z2270 u107 107) u112 112),Z3413⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3707,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1034,(R u1 Z1649 1),Z2738⟩,⟨⟨Z468,Z3875,Z468,Z468⟩,(R u96 Z1198 96),Z1869,Z2896⟩,⟨⟨(R u6 Z638 6),Z3979,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1370,Z2043,(R Z3258 u125 125)⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,Z1512,(R Z2325 u125 125),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z902 51),Z4158,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1555 u32 32),(R Z2377 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3761,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1079,(R u50 Z1710 50),(R u126 Z2794 126)⟩,⟨⟨Z527,Z3909,Z527,Z527⟩,(R u121 Z1257 121),(R u6 Z1915 6),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4009,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1406 96),Z2117,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z954,Z1586,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z403 65),Z3803,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1120 7),(R u51 (R u43 Z1763 43) 51),(R u51 Z2823 51)⟩,⟨⟨Z571,Z3937,Z571,Z571⟩,Z1296,(R u70 Z1951 70),Z3096⟩,⟨⟨Z735,Z4033,Z735,Z735⟩,Z1425,(R Z2169 u122 122),Z3376⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3653,(R u6 Z261 6),(R u6 Z261 6)⟩,Z999,(R u96 Z1631 96),(R (R Z2694 u114 114) u115 115)⟩,⟨⟨Z443,Z3839,Z443,Z443⟩,Z1163,Z1841,Z2863⟩,⟨⟨Z612,Z3957,Z612,Z612⟩,Z1328,(R u71 Z2003 71),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R Z814 u49 49),Z4060,(R Z814 u49 49),(R Z814 u49 49)⟩,(R Z1478 u125 125),Z2276,Z3427⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3713,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1043,(R u65 Z1673 65),(R Z2750 u125 125)⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,Z1212,Z1879,Z2903⟩,⟨⟨(R u6 Z648 6),Z3983,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1374,Z2064,(R Z3263 u125 125)⟩,⟨⟨Z856,Z4089,Z856,Z856⟩,(R u126 Z1517 126),Z2329,Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨(R u51 Z911 51),Z4164,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u96 Z1563 96),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u1 Z370 1),Z3776,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),Z1730,Z2808⟩,⟨⟨(R Z550 u44 44),Z3915,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1263,(R u6 Z1923 6),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,(R (R Z2140 u44 44) u58 58),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3603,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z975 u52 52),(R u96 Z1617 96),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z412 65),Z3813,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1132,Z1799,Z2836⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,Z1303,(R u7 Z1965 7),(R Z3100 u122 122)⟩,⟨⟨(R u48 Z752 48),Z4039,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1440,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3663,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,(R u96 Z1635 96),Z2703⟩,⟨⟨Z451,Z3858,Z451,Z451⟩,Z1176,Z1847,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z625,Z3969,Z625,Z625⟩,(R Z1345 u59 59),(R u48 Z2016 48),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4066,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,Z2303,Z3443⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3721,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1053 u69 69),(R u65 Z1681 65),(R u50 Z2754 50)⟩,⟨⟨(R u43 Z481 43),Z3896,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1225 57),Z1886,Z2908⟩,⟨⟨(R u70 Z661 70),Z3987,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u57 Z2074 57),Z3295⟩,⟨⟨Z866,Z4109,Z866,Z866⟩,(R u126 (R u96 Z1522 96) 126),Z2334,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3531,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u114 114),Z4119,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1545,Z2360⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3737,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),Z1693,(R Z2777 u62 62)⟩,⟨⟨Z495,Z3902,Z495,Z495⟩,(R u57 Z1234 57),(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z673 70),Z3994,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u57 Z2083 57),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z929,(R u96 Z1569 96),(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3784,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z1746,Z2814⟩,⟨⟨Z557,Z3922,Z557,Z557⟩,Z1280,(R u70 Z1940 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z4021,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,Z2152,Z3341⟩⟩,⟨⟨⟨Z163,Z3629,Z163,Z163⟩,Z984,(R u96 Z1622 96),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z428,Z3828,Z428,Z428⟩,(R u71 Z1148 71),(R (R Z1824 u44 44) u52 52),(R Z2853 u115 115)⟩,⟨⟨Z590,Z3947,Z590,Z590⟩,(R Z1317 u122 122),(R u71 Z1988 71),(R u126 Z3198 126)⟩,⟨⟨Z792,Z4048,Z792,Z792⟩,Z1459,Z2264,Z3403⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3689,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1022,Z1640,Z2732⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,(R u96 Z1191 96),Z1852,Z2889⟩,⟨⟨(R Z632 u69 69),Z3974,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1367,(R u48 Z2028 48),Z3247⟩,⟨⟨(R u65 Z837 65),Z4076,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1509 96),Z2313,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4136,Z898,Z898⟩,Z1550,(R u126 Z2365 126)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3758,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),(R u50 Z1701 50),(R u126 Z2787 126)⟩,⟨⟨(R Z522 u107 107),Z3906,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1251 121),(R u6 Z1909 6),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z679 70),Z4006,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R u121 Z2107 121),Z3319⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,(R Z950 u115 115),Z1576,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z396 65),Z3791,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R u51 Z1752 51),(R u51 Z2819 51)⟩,⟨⟨Z566,Z3932,Z566,Z566⟩,(R Z1293 u58 58),(R u70 Z1947 70),Z3087⟩,⟨⟨(R u71 Z729 71),Z4029,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1419 96),(R Z2166 u122 122),Z3372⟩⟩,⟨⟨⟨Z189,Z3639,Z189,Z189⟩,Z992,(R u96 Z1627 96),Z2691⟩,⟨⟨Z437,Z3833,Z437,Z437⟩,(R u71 Z1155 71),Z1833,(R Z2858 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3951,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R (R Z2271 u107 107) u112 112),Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3708,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1037,(R u1 Z1653 1),Z2745⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,(R u96 Z1200 96),(R Z1874 u5 5),Z2898⟩,⟨⟨(R u6 Z642 6),Z3980,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1371,Z2049,(R Z3259 u125 125)⟩,⟨⟨(R u50 Z849 50),Z4085,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1513,(R Z2326 u125 125),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z4159,Z903,Z903⟩,(R Z1558 u32 32),Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3762,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1086 70),Z1715,(R Z2802 u114 114)⟩,⟨⟨Z528,Z3910,Z528,Z528⟩,(R u121 Z1258 121),(R u6 Z1918 6),(R u121 Z3026 121)⟩,⟨⟨(R u7 Z691 7),Z4010,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1407 96),Z2126,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z956,(R u96 Z1614 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3805,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1773,(R u51 Z2824 51)⟩,⟨⟨Z574,Z3938,Z574,Z574⟩,Z1297,Z1952,Z3097⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,Z1428,(R u43 Z2185 43),Z3378⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3656,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,(R u96 Z1632 96),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z446,Z3840,Z446,Z446⟩,Z1164,Z1842,Z2869⟩,⟨⟨Z616,Z3958,Z616,Z616⟩,Z1330,(R u71 Z2004 71),Z3211⟩,⟨⟨(R u65 Z821 65),Z4062,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R (R Z2297 u47 47) u61 61),Z3432⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3716,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1045,(R u65 Z1675 65),(R Z2751 u125 125)⟩,⟨⟨Z477,Z3884,Z477,Z477⟩,Z1216,Z1881,Z2904⟩,⟨⟨(R u6 Z650 6),Z3984,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u57 (R u43 Z2067 43) 57),(R u126 Z3291 126)⟩,⟨⟨(R u50 Z858 50),Z4102,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1518 96),(R u48 Z2330 48),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z913 51),Z4166,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1564 96),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u1 Z373 1),Z3778,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R Z1742 u114 114),Z2809⟩,⟨⟨(R Z551 u44 44),Z3916,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1269,(R u6 Z1924 6),Z3052⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R (R Z2141 u44 44) u58 58),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z976 u52 52),(R u96 Z1618 96),(R u51 Z2613 51)⟩,⟨⟨Z417,Z3817,Z417,Z417⟩,(R u71 Z1139 71),Z1800,Z2840⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,Z1307,(R u7 Z1968 7),(R Z3101 u122 122)⟩,⟨⟨(R Z760 u32 32),Z4043,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1445,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3665,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,(R u96 Z1636 96),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z453,Z3859,Z453,Z453⟩,(R Z1184 u32 32),Z1848,(R Z2882 u52 52)⟩,⟨⟨(R Z627 u69 69),Z3970,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1346 u59 59),Z2017,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4068,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,Z2304,Z3445⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3722,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1056 u69 69),(R u65 Z1682 65),(R u50 Z2759 50)⟩,⟨⟨(R u43 Z484 43),Z3897,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1226 57),Z1889,Z2909⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u57 (R u43 Z2076 43) 57),(R u96 Z3297 96)⟩,⟨⟨Z872,Z4110,Z872,Z872⟩,(R u126 (R u96 Z1523 96) 126),Z2336,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z895 u114 114),Z4120,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1546,(R u126 Z2361 126)⟩,⟨⟨Z315,Z3739,Z315,Z315⟩,(R u6 Z1069 6),(R u50 Z1696 50),(R u126 Z2781 126)⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,(R u57 Z1235 57),(R Z1901 u69 69),(R u121 Z2936 121)⟩,⟨⟨(R u70 Z674 70),Z3997,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u121 Z2096 121),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z935,(R u96 Z1570 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3786,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1103 70),(R u43 Z1748 43),Z2815⟩,⟨⟨Z560,Z3929,Z560,Z560⟩,Z1283,(R u70 Z1941 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,Z2156,Z3351⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,Z986,(R u96 Z1623 96),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z431,Z3829,Z431,Z431⟩,(R u71 Z1150 71),(R (R Z1825 u44 44) u52 52),(R Z2854 u115 115)⟩,⟨⟨Z596,Z3948,Z596,Z596⟩,(R Z1318 u122 122),(R u71 Z1991 71),(R u126 Z3200 126)⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,Z2265,Z3410⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3692,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),(R u1 Z1644 1),Z2733⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,(R u96 Z1194 96),Z1860,Z2890⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,Z1368,Z2034,Z3256⟩,⟨⟨Z840,Z4078,Z840,Z840⟩,(R u96 Z1510 96),(R Z2323 u125 125),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4137,Z899,Z899⟩,Z1552,(R u126 Z2372 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3759,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),(R u50 Z1705 50),(R u126 Z2788 126)⟩,⟨⟨(R Z525 u107 107),Z3907,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u121 Z1252 121),(R u6 Z1912 6),(R u121 Z2943 121)⟩,⟨⟨Z682,Z4007,Z682,Z682⟩,Z1404,(R u121 Z2109 121),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z951,Z1578,(R (R Z2537 u114 114) u115 115)⟩,⟨⟨(R u65 Z399 65),Z3792,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R u51 (R u43 Z1754 43) 51),Z2820⟩,⟨⟨Z568,Z3933,Z568,Z568⟩,(R Z1294 u58 58),(R u70 Z1949 70),Z3088⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1420 96),(R Z2167 u122 122),Z3373⟩⟩,⟨⟨⟨Z190,Z3641,Z190,Z190⟩,Z996,(R u96 Z1628 96),Z2692⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,(R u71 Z1156 71),Z1837,Z2859⟩,⟨⟨(R Z604 u5 5),Z3952,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1322,(R u71 Z2000 71),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z806 1),Z4058,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1476 u125 125),(R (R Z2272 u107 107) u112 112),Z3422⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3710,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1039,(R Z1661 u49 49),(R Z2747 u125 125)⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,(R u96 Z1204 96),(R Z1875 u5 5),Z2899⟩,⟨⟨(R u6 Z644 6),Z3981,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1372,(R Z2059 u112 112),(R Z3260 u125 125)⟩,⟨⟨(R u50 Z852 50),Z4086,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u126 Z1514 126),(R Z2327 u125 125),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z4161,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 Z1561 96),Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3763,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1089 70),Z1720,Z2806⟩,⟨⟨Z529,Z3911,Z529,Z529⟩,(R u121 Z1260 121),(R u6 Z1920 6),(R u121 Z3029 121)⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1408 96),Z2135,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3598,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z965,(R u96 Z1615 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z409 65),Z3806,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1129 7),(R (R Z1796 u107 107) u115 115),Z2834⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,Z1300,Z1958,Z3098⟩,⟨⟨(R u48 Z743 48),Z4036,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1431,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3658,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,(R u96 Z1633 96),(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z448,Z3841,Z448,Z448⟩,Z1167,Z1845,Z2875⟩,⟨⟨Z618,Z3961,Z618,Z618⟩,Z1334,Z2005,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),(R (R Z2299 u47 47) u61 61),Z3434⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3718,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1048,(R u65 Z1676 65),(R Z2752 u125 125)⟩,⟨⟨(R u43 Z478 43),Z3885,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1220 57),Z1883,Z2906⟩,⟨⟨(R u6 Z651 6),Z3985,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R u57 Z2070 57),(R u126 Z3292 126)⟩,⟨⟨(R u50 Z860 50),Z4104,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1519 96),(R u48 Z2331 48),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u51 Z916 51),(R u96 Z1565 96),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u1 Z376 1),Z3780,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R Z1743 u114 114),(R u51 Z2811 51)⟩,⟨⟨(R Z552 u44 44),Z3917,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1271,(R u6 Z1925 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4017,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1412 96),(R (R Z2143 u44 44) u58 58),Z3335⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,(R Z977 u52 52),(R u96 Z1619 96),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,(R u71 Z1142 71),Z1806,Z2841⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,Z1309,(R u7 Z1971 7),(R Z3102 u122 122)⟩,⟨⟨(R u96 Z771 96),Z4044,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1450 u61 61),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3666,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1008,(R u96 Z1637 96),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z454,Z3860,Z454,Z454⟩,(R Z1187 u32 32),Z1849,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3971,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1347 u59 59),(R u48 Z2019 48),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u65 Z832 65),Z4072,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1505 u32 32) u62 62),Z2306,Z3446⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3724,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,(R u65 Z1684 65),(R u50 Z2760 50)⟩,⟨⟨(R u43 Z487 43),Z3898,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 Z1229 57),Z1890,Z2910⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u57 (R u43 Z2078 43) 57),(R u96 Z3299 96)⟩,⟨⟨Z873,Z4112,Z873,Z873⟩,(R u126 Z1525 126),(R u48 Z2340 48),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z896 u114 114),Z4122,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1547,Z2362⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3749,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1698,Z2782⟩,⟨⟨Z503,Z3904,Z503,Z503⟩,(R u121 Z1246 121),(R Z1903 u69 69),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u121 Z2098 121),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z947 u115 115),Z1573,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3787,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1105,(R u51 Z1749 51),(R u51 Z2817 51)⟩,⟨⟨Z563,Z3930,Z563,Z563⟩,(R Z1291 u58 58),(R u70 Z1944 70),Z3083⟩,⟨⟨(R u71 Z726 71),Z4027,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2161,Z3352⟩⟩,⟨⟨⟨Z187,Z3633,Z187,Z187⟩,Z989,(R u96 Z1624 96),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,(R u71 Z1152 71),Z1828,(R Z2855 u115 115)⟩,⟨⟨Z599,Z3949,Z599,Z599⟩,(R Z1319 u122 122),(R u71 Z1993 71),(R u126 Z3204 126)⟩,⟨⟨(R u1 Z798 1),Z4051,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1465,Z2269,Z3412⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3696,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1032,(R u1 Z1647 1),Z2736⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,Z1196,Z1866,Z2892⟩,⟨⟨(R u6 Z635 6),Z3978,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1369,Z2038,Z3257⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,(R u126 (R u96 Z1511 96) 126),Z2324,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z4139,Z900,Z900⟩,Z1553,(R u126 Z2374 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3760,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),(R u50 Z1707 50),(R u126 Z2793 126)⟩,⟨⟨(R Z526 u107 107),Z3908,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u121 Z1255 121),(R u6 Z1914 6),(R u121 Z2944 121)⟩,⟨⟨Z686,Z4008,Z686,Z686⟩,Z1405,(R Z2112 u107 107),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,Z1579,(R u50 Z2560 50)⟩,⟨⟨(R u65 Z402 65),Z3801,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1118 7),(R u51 (R u43 Z1760 43) 51),Z2821⟩,⟨⟨Z569,Z3934,Z569,Z569⟩,(R Z1295 u58 58),(R u70 Z1950 70),Z3095⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R Z2168 u122 122),Z3375⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3652,(R u6 Z259 6),(R u6 Z259 6)⟩,Z998,(R u96 Z1629 96),Z2693⟩,⟨⟨Z442,Z3837,Z442,Z442⟩,Z1158,Z1839,Z2862⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,Z1325,(R u71 Z2002 71),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z809 1),Z4059,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1477 u125 125),(R (R Z2274 u107 107) u112 112),Z3425⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3712,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1041,(R u65 Z1670 65),(R Z2748 u125 125)⟩,⟨⟨Z473,Z3882,Z473,Z473⟩,(R u96 Z1207 96),(R Z1876 u5 5),Z2901⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1373,(R Z2061 u112 112),(R Z3261 u125 125)⟩,⟨⟨(R u50 Z854 50),Z4087,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u126 Z1516 126),(R Z2328 u125 125),Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z907 51),Z4162,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u96 Z1562 96),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z368,Z3775,Z368,Z368⟩,(R u70 Z1091 70),Z1721,(R u51 Z2807 51)⟩,⟨⟨Z538,Z3912,Z538,Z538⟩,(R u121 Z1261 121),(R u6 Z1921 6),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R (R Z2138 u44 44) u58 58),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z973 u52 52),(R u96 Z1616 96),(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u65 Z411 65),Z3811,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1130 7),(R (R Z1798 u107 107) u115 115),Z2835⟩,⟨⟨Z576,Z3941,Z576,Z576⟩,Z1301,(R u7 Z1962 7),(R Z3099 u122 122)⟩,⟨⟨(R u48 Z746 48),Z4037,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1434,(R (R (R u43 Z2192 43) u44 44) u47 47),Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,(R u96 Z1634 96),Z2700⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1170,Z1846,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,(R Z1344 u59 59),Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4065,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,(R (R Z2302 u47 47) u61 61),Z3437⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3719,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1051 u69 69),(R u65 Z1679 65),Z2753⟩,⟨⟨Z480,Z3886,Z480,Z480⟩,(R u57 Z1223 57),Z1884,Z2907⟩,⟨⟨(R u6 Z653 6),Z3986,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u57 Z2072 57),(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u50 Z863 50),Z4108,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u126 (R u96 Z1520 96) 126),(R u48 Z2333 48),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z919,(R u96 Z1566 96),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3782,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),(R Z1744 u114 114),(R u51 Z2812 51)⟩,⟨⟨(R Z553 u44 44),Z3918,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1272,(R u70 Z1935 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4018,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1413 96),Z2144,Z3337⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,Z978,(R u96 Z1620 96),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z424,Z3826,Z424,Z424⟩,(R u71 Z1144 71),(R (R Z1820 u44 44) u52 52),Z2846⟩,⟨⟨Z580,Z3945,Z580,Z580⟩,Z1312,(R u7 Z1974 7),Z3103⟩,⟨⟨(R u96 Z777 96),Z4045,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1451 u61 61),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3668,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1013,(R u96 Z1638 96),Z2727⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,(R Z1189 u32 32),Z1850,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3972,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1349,(R u48 Z2022 48),Z3243⟩,⟨⟨(R u65 Z834 65),Z4073,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1507 u32 32) u62 62),Z2307,Z3469⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3733,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1060 6),(R u65 Z1685 65),(R u50 Z2765 50)⟩,⟨⟨(R u43 Z490 43),Z3900,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1231 57),Z1892,Z2911⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u57 (R u43 Z2080 43) 57),(R u126 Z3301 126)⟩,⟨⟨Z876,Z4114,Z876,Z876⟩,(R u126 Z1526 126),(R u48 Z2342 48),Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2170212 ok2170212)
