import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140754603065566) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 6241820749)) (node (node (lf 1433735) (lf 3178785) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 1612349146651181126)) (node (node (lf 47830836371475) (lf 3342663) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526761) (lf 139652339056726) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 7315742797)) (node (node (lf 12684861589) (lf 3441009) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 51132995510293) (lf 1657386792662171696))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 12913288357932668928030)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 44535120437257) (lf 1071984270166999206)) (node (node (lf 1261025489527685128) (lf 3342675) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959840803) (lf 131957099724906) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 62129856929895)) (node (node (lf 10805829787) (lf 3473785) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 1761367) (lf 141303419314385))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 53332555735073)) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 1117024664621465768)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136010772) (lf 14966972615) (lf 110621361578709332567834670)) (node (node (lf 53328528777241) (lf 1187845) (lf 53328528777241) (lf 53328528777241)) (lf 4094124061) (lf 122060220711062) (lf 3080313))) (node (node (node (lf 1417361) (lf 3162391) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 1187936) (lf 101716705222793) (lf 101716705222793)) (lf 954875284611965060) (lf 15504007331)) (node (node (lf 117108525670547) (lf 3440961) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 136352864600136) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 131407411962059)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (lf 3422871575) (lf 132505178595529) (lf 140203773485263)) (node (node (lf 87650737709102135901454371) (lf 14362386518) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 122610379350219) (lf 884796)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 10201653272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139650795946142) (lf 121510733455517)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 128653061865496) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 87421443301523) (lf 3457353) (lf 87421443301523) (lf 87421443301523)) (node (lf 797232803100295312) (lf 16107913328) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832738507) (lf 7584194605)) (node (node (lf 1302559) (lf 3539313) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 12544200348022960848916) (lf 132507192107241))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 1106016) (lf 56628003266595) (lf 56628003266595)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 1071983720075411622)) (node (node (lf 119307280507029) (lf 3473749) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170899) (lf 139654083887216) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 69826572574823)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 52232641372183) (lf 9445818464107210014896))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333091880732508196) (lf 12080783412) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5167980613) (lf 1585320401457250336)) (node (node (lf 46732801122323) (lf 3408183) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 128106595131529) (lf 1925227)) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 1712209) (lf 132507192090855)) (node (node (lf 725166411895472272) (lf 10201636888) (lf 725166411895472272) (lf 725166411895472272)) (lf 499757) (lf 136903762043081) (lf 3080313))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 15704662122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 7315677253)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 14227865684) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 1071986469458690250)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 170428463464470) (lf 1080978823360086160) (lf 9372026984762366017742)) (node (node (lf 15235063971) (lf 1089632) (lf 15235063971) (lf 15235063971)) (lf 516127) (lf 122060556427466) (lf 7248511036)))) (node (node (node (node (lf 1204359) (lf 17249009904) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 4228259873) (lf 53332690001999)) (node (node (lf 270353) (lf 3162407) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 98967321215016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486430125394151096454) (lf 128108608643239)) (node (node (lf 711652314142883974) (lf 3195211) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466419) (lf 15704342624) (lf 1466419) (lf 1466419)) (lf 15906513101) (lf 892973)) (node (node (lf 6375612447) (lf 3473779) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 119311307415701) (lf 132507192074417))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 15704580202) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 82814444134824463330082835) (lf 3326251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 14631206964) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 101715094446217) (lf 3424599) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 100949364644900102929465414) (lf 69826572574767)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1540282755446259734) (lf 9445818463007429755056))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333091880732491784) (lf 13422960712) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 112713432342723) (lf 876643)) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 13355938164705535475754)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 1335331) (lf 12080685108) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 119311307448473) (lf 136904835801273))) (node (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 195720318304324)) (node (node (lf 7822230220957683957892) (lf 3178821) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 136353669906516) (lf 3288719401) (lf 3288719401)) (lf 981897982156300482) (lf 1071985919098699946)) (node (node (lf 6241624093) (lf 3506539) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 5704933395) (lf 9372026984762097385646)) (node (node (lf 12013887651) (lf 15704563818) (lf 12013887651) (lf 12013887651)) (lf 4228341807) (lf 120960977551514) (lf 210015244632126)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 13422878792) (lf 810742502000967812) (lf 810742502000967812)) (lf 175926021685280) (lf 69825498701855)) (node (node (lf 1319057) (lf 3326247) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 131407143526599)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 8707854109071898132676) (lf 131957302050988)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 120960776315028) (lf 141303419347177))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 16644104312) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235375299) (lf 1144036915530023070)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 3277149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125476) (lf 16040730831) (lf 69826438324303)) (node (node (lf 2214846489) (lf 3539327) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 122060287959238) (lf 203416228479026))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 101716705222821) (lf 14362484822) (lf 101716705222821) (lf 101716705222821)) (lf 7822338331541218279556) (lf 6913024067)) (node (node (lf 83418980840616371656237060) (lf 3522875) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702699) (lf 13422559304) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 131407546245323)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 101553310987325458780586000) (lf 140203907735727)) (node (node (lf 2886000675) (lf 13422862408) (lf 2886000675) (lf 2886000675)) (lf 103916332482716) (lf 977398781112287384) (lf 136904768684216))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 195720318058532)) (node (node (lf 47830433718291) (lf 3342661) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695672361) (lf 126458199326806) (lf 62125695672361) (lf 62125695672361)) (lf 6241755211) (lf 62129722712109)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 101716906541208) (lf 1744981) (lf 62129856946225)) (node (node (lf 29139809902627) (lf 16644087928) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 6510321749) (lf 141304358887647))))) (node (node (node (node (node (lf 155655) (lf 140754603065534) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 1105937) (lf 3020234789) (lf 3020234789)) (lf 105015844126878) (lf 6241820701)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 14630977560) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 1612349146651181094)) (node (node (lf 5838659603) (lf 3375433) (lf 5838659603) (lf 5838659603)) (node (lf 132503030849709) (lf 1785952) (lf 132503030849709) (lf 132503030849709)) (lf 7315628109) (lf 7315742765)) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (lf 33539064487979) (lf 1531274456545771588) (lf 13577312605488510795824))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 1785863) (lf 3154452519) (lf 3154452519)) (lf 4765294659) (lf 12913288357382309134366)) (node (node (lf 1812111379) (lf 3506473) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154308) (lf 8781695141208057757862)) (node (node (lf 1261025489527668744) (lf 3375445) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 69826572574827)) (node (node (lf 10805829783) (lf 3506553) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 52232641470535) (lf 141303419314353))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 5167947843) (lf 1585320401457348688)) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (lf 114912455598217) (lf 1080992019110232232)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (lf 103916265447603) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 6509830173) (lf 1089553) (lf 6509830173) (lf 6509830173)) (lf 4094074925) (lf 119311441764553) (lf 3080313))) (node (node (node (lf 1679505) (lf 3211543) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 15435874321) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3473729) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 131407411962027)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (lf 4228177943) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 11208532131) (lf 1785861) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 122610379350171) (lf 753724)))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 11274616839) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 121510666272924)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 131951596797976) (lf 129205167055019) (lf 129205167055019)) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 118207768879251) (lf 3490121) (lf 118207768879251) (lf 118207768879251)) (node (lf 1080961229026328720) (lf 16644784248) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906480331) (lf 7584194637)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 11584834534455803985946) (lf 1531274456545656852) (lf 141303419363565))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 6912532515) (lf 15435874311) (lf 6912532515) (lf 6912532515)) (lf 5570650179) (lf 140202699612367)) (node (node (lf 3422740499) (lf 3244331) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 109963242962996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142137864) (lf 136905372803303)) (node (node (lf 119307280507017) (lf 3490133) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824099) (lf 139654620758136) (lf 12550824099) (lf 12550824099)) (lf 6375989319) (lf 62129856897103)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 1540282755446358086) (lf 8892402629997261095088))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920688686960707141640) (lf 12482723857) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5704851525) (lf 1585320401323032608)) (node (node (lf 29139004497941) (lf 3424567) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 128107668971721) (lf 59930565173291)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 53331750412361) (lf 140203907735787)) (node (node (lf 88521290514576) (lf 11274616837) (lf 88521290514576) (lf 88521290514576)) (lf 499741) (lf 119311441666201) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 16107044881) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 7315677221)) (node (node (lf 117110136348821) (lf 3359043) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 1071986469458690218)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (lf 170427658059798) (lf 1080978823225868432) (lf 9372026984762366017710)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 1040447) (lf 999920078253801626) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 12482723847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094042145) (lf 69825498701911)) (node (node (lf 401425) (lf 3211559) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 102265856147496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466154191170060422) (lf 131407277777095)) (node (node (lf 963853893275631750) (lf 3244363) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 434227) (lf 16107044960) (lf 434227) (lf 434227)) (lf 14832738501) (lf 132507057873101)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 121510330671253) (lf 141303419363537))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 16107044871) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 1144036915530088654)) (node (node (lf 10134659219) (lf 3457325) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 12080382004) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 136904835915945)) (node (node (lf 119307280490633) (lf 3473751) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 14027448523) (lf 69826438324327)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 122610110881991) (lf 811091))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 811075)) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 13355938164705535279146)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 136903762026649) (lf 140754200363224))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 17046683665) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 195720318304292)) (node (node (lf 7822230220957885309060) (lf 3195205) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 5839151171) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 16107044869) (lf 15235113123) (lf 15235113123)) (lf 4228341791) (lf 122060489179290) (lf 210015244501054)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 810742502202318980) (lf 14227767303) (lf 810742502202318980) (lf 810742502202318980)) (lf 1441185969645944864) (lf 69825364418639)) (node (node (lf 1450129) (lf 3375401) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 14631108648) (lf 4094009387) (lf 4094009387)) (lf 44535120453701) (lf 127008828350631)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (node (lf 483379) (lf 131956831289446) (lf 483379) (lf 483379)) (lf 1695823) (lf 130307833036972)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 118761551593620) (lf 132507057856721))) (node (node (node (lf 1122439) (lf 3326217) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 17046683655) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1017924579749298371) (lf 1144036915261587614)) (node (node (lf 12013723795) (lf 3375413) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 7969822190145161576596) (lf 3162463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136125460) (lf 13893198023) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 1105925) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 999917878962077846) (lf 1859763))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 1785873) (lf 128104984289445) (lf 128104984289445)) (lf 918844288368394372) (lf 6913024035)) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 131407546245291)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 3422871587) (lf 14227767301) (lf 3422871587) (lf 3422871587)) (lf 103915929829532) (lf 1117012018962530456) (lf 1153058409375531192))) (node (node (node (lf 1433745) (lf 3359007) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 102264782405656) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113812943986883) (lf 1892455)) (node (node (lf 2080579607) (lf 3162439) (lf 2080579607) (lf 2080579607)) (node (lf 7583703085) (lf 128657222615126) (lf 7583703085) (lf 7583703085)) (lf 5436448837) (lf 893035)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 136351858458792) (lf 51132995625029) (lf 62129856716849)) (node (node (lf 2751766563) (lf 17046683653) (lf 2751766563) (lf 2751766563)) (lf 8523341871) (lf 53332555767837) (lf 141304358887615))))) (node (node (node (node (node (lf 286739) (lf 140754602934462) (lf 286739) (lf 286739)) (node (lf 3557105701) (lf 1187975) (lf 3557105701) (lf 3557105701)) (lf 139650796044462) (lf 12839366271999003951132)) (node (node (lf 1433759) (lf 3522851) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 10201333784) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 13208364209366475784230)) (node (node (lf 5838725143) (lf 3408201) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849705) (lf 15436824678) (lf 132503030849705) (lf 132503030849705)) (lf 14027432139) (lf 925805)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 94902964506261946789871642) (lf 1531274456545771540) (lf 1657386792661942320))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 1785991) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 122610245099727)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 1044962122311188646)) (node (node (lf 84122774184073) (lf 3391829) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 139653681234026) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 62129856929871)) (node (node (lf 12819112095) (lf 3539321) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 52232641470487) (lf 141303419117745))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 11275477032) (lf 22542605918217) (lf 22542605918217)) (lf 5704818755) (lf 1585320401457348640)) (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 14631256122) (lf 3288719403) (lf 3288719403)) (lf 128107668906181) (lf 1117020816129196200)) (node (node (lf 17044376608787) (lf 3408225) (lf 17044376608787) (lf 17044376608787)) (lf 101716973740181) (lf 16040845519) (lf 110621361578709332567638062)) (node (node (lf 6509830169) (lf 1187973) (lf 6509830169) (lf 6509830169)) (lf 4094074909) (lf 136903762043093) (lf 3080313))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 15436226662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3506497) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 6241361947) (lf 3506535) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 941365585509941392) (lf 140203773452495)) (node (node (lf 11476967587) (lf 1785989) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 121510733373595) (lf 7248511036)))) (node (node (node (node (lf 1335429) (lf 17249059064) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 11275395112) (lf 99517145063587) (lf 99517145063587)) (lf 4228358193) (lf 121510263619740)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (lf 127008023109831) (lf 131407277777123)) (node (node (lf 118208171548823) (lf 3539273) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026295952) (lf 17047437438) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14027432133) (lf 7584194605)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 121510599237829) (lf 132507192107185))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 6912598055) (lf 15436144742) (lf 6912598055) (lf 6912598055)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 119309428007063) (lf 3359063) (lf 119309428007063) (lf 119309428007063)) (lf 12550824083) (lf 7449731143) (lf 62129856897071)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 1540282755446358038) (lf 9445818464107209818288))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333088032240467976) (lf 12483436602) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 5704884293) (lf 1859683)) (node (node (lf 46731190542357) (lf 3473719) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769540) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 62127843434569) (lf 132507192090831)) (node (node (lf 88521290481808) (lf 11275378728) (lf 88521290481808) (lf 88521290481808)) (lf 4094074925) (lf 136903762043033) (lf 141303956185273))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 16107315312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 6644342821)) (node (node (lf 6641530511650192507012) (lf 3391811) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 128657088397396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (lf 170428463366166) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 12013854883) (lf 15436128358) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 122060556427418) (lf 69826438225983)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 774711505958748292) (lf 12483354682) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441185969645944864) (lf 53332690001951)) (node (node (lf 663569) (lf 3227943) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 8486466157489772093574) (lf 131407277777063)) (node (node (lf 963857191877664902) (lf 3342667) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959857203) (lf 16643981408) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 132507057873069)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 120960776315076) (lf 141303419363505))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 16107233392) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 119309428007061) (lf 3490135) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 14027448519) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 122610110881943) (lf 811059))) (node (node (node (lf 237585) (lf 3424531) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 14228267092) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289283) (lf 811043)) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 13355929156955920744490)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 103916332548268) (lf 136903761928345) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 17046839422) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 195719646969892)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 7583703087) (lf 14631485526) (lf 7583703087) (lf 7583703087)) (lf 1679437) (lf 7584194667)) (node (node (lf 10537361557) (lf 3211631) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 5839151123) (lf 1974385)) (node (node (lf 8338730055520019054755) (lf 16107217008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 1810525) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 175926021586976) (lf 69825364418591)) (node (node (lf 1712273) (lf 3408169) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 11275075624) (lf 7315234859) (lf 7315234859)) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 1261025489527685140) (lf 3342673) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 5436465227) (lf 131957301805228)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 120960574849172) (lf 141303419347121))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 17046757502) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1613893) (lf 53332690051153)) (node (node (lf 12013756563) (lf 3391797) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387137825643986964) (lf 14966972619) (lf 69826438291535)) (node (node (lf 6509830175) (lf 1089543) (lf 6509830175) (lf 6509830175)) (lf 4094124085) (lf 122060287959190) (lf 1851570))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 1786001) (lf 128105521160357) (lf 128105521160357)) (lf 954873085387358340) (lf 15772475619)) (node (node (lf 117108257235091) (lf 3375425) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 128656283091016) (lf 12819243183) (lf 12819243183)) (lf 1486246156383649867) (lf 130307900334283)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228276263) (lf 101553901350691461298487312) (lf 131407411994831)) (node (node (lf 3422904355) (lf 14228168788) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 1117012018962432152) (lf 7315628093))) (node (node (node (lf 1695889) (lf 3408159) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 109961363914776) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 56631493189671)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 7583703081) (lf 131955757547606) (lf 7583703081) (lf 7583703081)) (lf 6241787981) (lf 7315742797)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (lf 136351858458776) (lf 51132995624981) (lf 62129722499121)) (node (node (lf 3020202019) (lf 17046741118) (lf 3020202019) (lf 3020202019)) (lf 8523341855) (lf 6510321741) (lf 141304358756543))))) (node (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 3557138469) (lf 10200743943) (lf 3557138469) (lf 3557138469)) (lf 139650796044446) (lf 121510733455565)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 126454038577176) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 1612345298024710182)) (node (node (lf 84023517438318590189256710) (lf 3424585) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 15705260138) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 7584194637)) (node (node (lf 8117414157133615939732) (lf 3506545) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 1531270608053633044) (lf 1657386792527724592))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 786439) (lf 6912548903) (lf 6912548903)) (lf 5570601027) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 1071984270166769830)) (node (node (lf 101715094462613) (lf 3424597) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (lf 6375989323) (lf 62129856929839)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 47834326425623) (lf 9445818464107210014928))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 12986944728738600452128)) (node (node (lf 46731190509587) (lf 3359031) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 12483035194) (lf 3288719399) (lf 3288719399)) (lf 119310502109321) (lf 1117024664621220008)) (node (node (lf 1270031589472165906) (lf 3440993) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103915996995749) (lf 8781650092566125297862) (lf 110621361574202983892762670)) (node (node (lf 87046200935750735069642768) (lf 10200743941) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 499765) (lf 119311441764505) (lf 3080313))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 15704342545) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 1053968771877191842)) (node (node (lf 117108525703317) (lf 3522881) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 14631469140) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 129207851638955)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (lf 170428463464486) (lf 1080978823360118928) (lf 140203773452463)) (node (node (lf 12013838499) (lf 786437) (lf 12013838499) (lf 12013838499)) (lf 516143) (lf 122610245001371) (lf 7248511036)))) (node (node (node (node (lf 1597573) (lf 17249059056) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 4228358177) (lf 1826911)) (node (node (lf 139273) (lf 3326245) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 7896134315035445444742) (lf 128108608643271)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080961228892078224) (lf 15435874400) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14832771277) (lf 893005)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 121510599237781) (lf 141303419363561))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 15704342535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 119310502125765) (lf 132506789404841)) (node (node (lf 119307817394325) (lf 3408215) (lf 119307817394325) (lf 119307817394325)) (lf 837768498751226002) (lf 7449862223) (lf 69826572574799)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 1540278906820018198) (lf 9445818464106941382832))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508168) (lf 13422362641) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 97926090784102505085681668) (lf 843875)) (node (node (lf 46732801155093) (lf 3506487) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 13355938164705535475786)) (node (node (lf 120407060603027) (lf 3539297) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 62128917192783) (lf 132507192090799)) (node (node (lf 88521156264080) (lf 12080021509) (lf 88521156264080) (lf 88521156264080)) (lf 4094074909) (lf 136903762026697) (lf 141303956054201))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834057990211) (lf 7315431461)) (node (node (lf 7822122132367603810436) (lf 3490115) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 1062978719843958954)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 1396149972701069334) (lf 5704933443) (lf 9372026984762365821102)) (node (node (lf 15235080355) (lf 15704342533) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 999920078253801626) (lf 210015244632158)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 13422362631) (lf 810740302977712260) (lf 810740302977712260)) (lf 175926021685296) (lf 69825498701903)) (node (node (lf 1187977) (lf 3309863) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 8486466157489704943750) (lf 128108608413863)) (node (node (lf 963857191810515078) (lf 3440975) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187619) (lf 17046683744) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 131957302051020)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 990910679573102740) (lf 132507191877809))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 1144036915530088606)) (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 136905372803273)) (node (node (lf 6789122479188201341064) (lf 3539287) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 14966989007) (lf 61030076833839)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 499771) (lf 122609976533143) (lf 679987))) (node (node (node (lf 368657) (lf 3490067) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 14362001425) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 83418980840616371454885892) (lf 3440955) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 14631370824) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 131407546245347)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 3422855203) (lf 13422362629) (lf 3422855203) (lf 3422855203)) (lf 103916332548252) (lf 1117012018962530504) (lf 140754200232120))) (node (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 1603340847549022244)) (node (node (lf 1677910035) (lf 3293509) (lf 1677910035) (lf 1677910035)) (node (lf 3288703017) (lf 14362083414) (lf 3288703017) (lf 3288703017)) (lf 5167996997) (lf 7584194667)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 12470386349580669698066) (lf 62129856946257)) (node (node (lf 1351717) (lf 16643981317) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 53332555767885) (lf 1720444884026638398)))) (node (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 14362001415) (lf 2751782947) (lf 2751782947)) (lf 175925887369248) (lf 12913153249393488019486)) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 44535120453641) (lf 1071984270166999238)) (node (node (lf 1261021641035644936) (lf 3277139) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417811) (lf 139653412798566) (lf 417811) (lf 417811)) (lf 5436465223) (lf 1957999)) (node (node (lf 86441664369572614550798358) (lf 3449251) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276699) (lf 990910679573102740) (lf 132507057660081))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 10200743953) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4899512387) (lf 53332690051105)) (node (node (lf 801725406134829203) (lf 3424565) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906349229) (lf 109963645616186) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 1117024664621465800)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 16040714443) (lf 69826438291503)) (node (node (lf 2214830105) (lf 139269) (lf 2214830105) (lf 2214830105)) (lf 4094124077) (lf 118761685827734) (lf 2039929))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 786449) (lf 128104447385737) (lf 128104447385737)) (lf 954875284410613892) (lf 15504007363)) (node (node (lf 99516339626131) (lf 3408193) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 131954818023496) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (lf 4228276247) (lf 132505178595533) (lf 131407411994799)) (node (node (lf 6644129827) (lf 14362001413) (lf 6644129827) (lf 6644129827)) (lf 516155) (lf 1117012018828214424) (lf 884828))) (node (node (node (lf 1302663) (lf 3490079) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 116558433779736) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 61029808136231)) (node (node (lf 5838675991) (lf 3227975) (lf 5838675991) (lf 5838675991)) (node (lf 91882494582086001678942224) (lf 136353804124246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315529805) (lf 7315742765)) (node (node (lf 14832378013) (lf 3408241) (lf 14832378013) (lf 14832378013)) (lf 136351858360472) (lf 46734814781461) (lf 1657386792662171728)) (node (node (lf 3557072931) (lf 139271) (lf 3557072931) (lf 3557072931)) (lf 140200551866543) (lf 6510321693) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31f43ec4ccb978e2542628c6b119963142677c6ab191d33b61ba85cd01d22efc09d85990c6205fc0e54c7d8fd633b44e5880f004a008463e86ab049a332e66589ea99db1fac675c6b9101d33a632b8ce788da1a02672c0e302b202fa616c02500460c4c6164ce3876e0e2264ac5211929333e2c983589277269c49d4c7b804e00846674c4f804e008c627493d844e2f9a429cc7b13ee008c01087c5134620bc4378cd6904f01dc41388529043213c410893d0c3d31ee07f8c7a99c31fd420e877b0c91337e1de838899bb155c3244cdb998a1fba66cc7bb0dd533460ac85f2991f32f44f54c1b804e008460d4c7b93be31ec2e28cd098cb241444e8027004a0084647824d0956272c2ab8c6498ff19042554c7b81ea277c63d8c7e99a3276c4f38027004600846684c7f8046008463f882d10da335e09181c513cd31fe3e985bf08c6009c01088a11212129c4eb8c7f18a13356217849098f7277c07a80270046008463d89fb13ce07140918869105224946348bbf189e276a63dc3eb18f5334e34d87bc98f7277c0138023004231ec2e289e713b633460e2812310d220a44928c4e98f7009c011802118f627ec40589e713e60714091886b10da20ac41688e11212107420c82fd078e272c4e78c7313ae333e2ab84aa98f7277c07a8c7a999b183c3244c7b93ce008c01081c5024631ec4334ccb995e32f2664c159075d229641888a4998f1cf43f7489f933e227a662cc0d12a1330e4d6883312a219d2660cc27178932fe30b87f4997b009c0128bf299771ca465cc64f0d0132de3278686996b316c4ed4cb38c9e1ca43414cb18c261fca657cc8b113932b63178cab8eca2002654c4850d3d329e32287ef194b30344a14ca3804a008c01081230682324c4344ca185ce022a64fc82b128d2dde5bb89ac993b1aac3e94c9b9926237a64cc86f105e268c3e24c978c2e192464ac5230fdd314601280210d7a3142649c9ab117932465f787ee991f009c0108c7d0956155c4f94c7f8b9231fa646c905191726ac4a94c89929a21ba5ebcbd70fe1321e46389af11b931fe3e98bcf18fd3216415899c90e7269c4394c8387621062640c99d133e238263ec6ab0d7231f44f54c7f93d61af463ec227139531ee41989ad187e1fca63cc8e118ef20ac4ce87c298eb089c4f54c738d7a3062638c1b3081131be3f9852f0fe131b619283a890eb26a443a4c6b804a0084113825113d60bf435589f298d3189c4f14c678e0a2f0a632c6b913e5318e3098c0f8f8a303c3f94c618b5614b43f74c5f8e5e1fba62ec833135a1fca62dc027004615b42c34c59876e1f8a62bc82d114131563128c5389da17ca628c24d1395313e2fc858a989b1d444014c4b981a22ea624c5c50fb1311e2e287d6988b183c3f94c3d918e20cc61e4c4396ae22ea620c6270bd930fe30785bc97cf00940108be704992fc65f888a0987b226c1264c3b8c52170261ccb53118d30de5cd8338986b13bc2f948c590622312619c925186320a4617c99b0f8930b63e3899b135622f419e4c2b905e24aa614c4630b7d309e2c38c2592ae26144944c23925630864a688c2983f241460ec9ab1249306e2ab872909561fc4606890298330dcc3ec4c178cea30565c388c098271ca4608c7c90fe2303e4cc8c0d935e26b2605c64f180530263e48c078d0230165e389989807009c0128c018cea2ffe5ce87c697fb26745fdc99f13012fe63dd835297ef189c2e04bf588d61a025f9c64f0ce92fc64c289a097df2d4c4d64bed932e22525f5c38711a720cc4694be984a22f9e5f088a097cb0094011833c97c712145e8490b905e242a5f0c82d17bf26843e44bdd902a21cc0a34bdb88e616ac297868097b324c45ebc99f13652f5624286a491ff265c47f4bd388da129a5e8c5c30b7d2e6e3e38b9b11792f3e24285c90b7d2f3643c88ad92ee22b25e5c315077a0ce25e4c313044e0cf434388bb178f26bc4ae4bc5889619d25e1c64f0ce52f060c2860b0a12145c3774bbf8b8a16f25dec313135a26cc419882b11762374465833b0832046c1b44bbb858a09da5dcc90f134e23c25d5c54317552ede3b3854301152ed614686f09767194437a86d097631d243784baf8ca21bec3674bad8df62d024b4c9af12d12eae175808a9753202c4004ba78cc200725d2c721161d2e8e28585f097430e642f64b9f8cc21ef25cec953173726ac4cd4b99820a040c5c94b97919a2e564c28962972708ac1168b39967200225c8c0c10b092e3e200863110112e36060833c971706141d44b8982b217b25c3c82d12ad2e1607f83689707089c1b34b8196ee24b25bfc5170dd12df641488bd06752dee32e87bc96f3205c0044b779066248a5afc009040e2d7a5bac6eb0de20afc285806a96e70b9c0fa4b7190962dbe02e8b6d903220fa5b5c7210d052da6409800896cf198c27786ee96cb198c332801c96c703445b0c00916bf01745aec813134e20f25adc7c706ce2d664cc8b57935e231a5a6cb4d10912d564968b5390662d464cc87c0969f243c5a6c9a712312d2e4ae8680969313b45a3c62b0bd12d161fa87f096871c145a0c3c70fc12cfe24285b8967b112c56c447b88f62cee274843a967301dc40b89a910952cde4258076966b262c4d78998966710cc21886e8966308cc3524b2f81d2166a596c02b016a05d40ad807900d5) (ReplayFast.packedGroup 6 0xd626b3c6810d0611b424e846b14b2171c5308a411ac635960e281209ac728044e0808d01ee03ec5c94963813a026c04b85c50ba61ae452c8a410f5e09a4137846d0e3e08741b986851492258c18980ff105a23341b54d618cf6027404d809700fa01ec50286bb0f5e09a4268871f043a118c342895d106626643e38a710b92357e11f801b092d3576134871f043a1a0a6adc6f51a9935663138a5c9aaf1ad434f4d55907a01726a9cd4d14a135263078d489aa315b46a7c0cf0b09353622586709a972ffc3384d498bd229726a3c2d104ed3516613867096d320545b44d4388da16aa6a0c9a31856161269fc3c70fc534f6067833a9a771bdc3ef4d39889619c461285829a6f01dc3a18851127e25e25aecb5d001134d660a8672921f269c48743d78862141c22f43d587ae01941ea4d33906626b45a24d3181760442697c7551a3b08dc3504c03891a300a22cc51308b1345600d848b0d3e1a943aa82389a23144c22f4d0f8eaa1eba683c06100c6027438d87b097c301140914bd396021714579493d8b7a12d42e0490989061a7a450c9c113761d9c3b2808a90a7314449e885313962f844eb8d0713be009401087c7134220b4450825105fa27cc0138909095615245e989eb05de266c4148953133220cc4d68d0f1a621eb2683cc5117c2275c07a802700421f244cc89a1106620b44d68909094e118c4f18d150b812fa635686a097c3314442989cb004a00843e38999133626844198829105a26b44a988a1049a094411382fd13d627cc3568d1090a7214c4ef8be913ae24f462889e7004e009401087c517c226644cd89a113d620cc414882d135a254c4848c7b13e61abc33c84ab0de6152468787a690a7214c4e38d1d1a0d34b63078cf89a0f2fa462880f51a0d2fa66968be9139d34b66288853138e34b44ef8d2f0ba2346a698c6f30cf134be6288d2d13be214c4e38371009a03d409e80e91a37346c4ed4d2d90a6271c07a85cb0b7e3144618848513d6254c65e4d079a0e16fa695cc330b0d341e4eb8463004e00846834d1f930a24225f0cbe117a5341e2538be197c22422601c7530d3d24f6628893d185a273a5f4cc2d18a12f9e38f8c90927b341c6288853138e009c010893d0f92266c4d08829105a24944848be918b6276c2e889e713ae2f4c2538c7b13d6118c4f9878f0d5e272c6018be71a271934634c21d0d512fa668f893d98a224f44ed8d1b18a21f244cc8833135a31a249ecd0718a21efc42989c701ea27044dd801f01d2344c4ef87c3134220b4484893d027a166c26489d700a62f4c4f586af102124f662887c3134220b44848853138e009c010837113962fa449e8be713e627ac10e878f0d5a275c60184a70c9a348e23186a89a27214c4e380e901ea007c2df859b0b3212c4217851308b5341e6838d1318a2214c4e38d1f0f8a26644cd89a1106620a441688c7135a24944848c5b13b603a42e889e713ae31ec4f98bd313d6348c18887bb064a274c69289fb0ea234a635083df1a4f08741b34d2587ea32c2691c35507621f845bd8d218df627ba5e9c02700422f4a68fc853138e277c68ec5c713ce34744ed4cd399a6170268ecc510f8a266c4148925189d346e3e28c5b1a3330744cd4d079a26314442989c701ea27044dd801f0f8a26644cd8833105226b44928c6918b6276c074813d0276341c029859b0b3217d4289817f00d608441ad8d1787621f8a683cd1310a6271c07a8c510f8a266c4148925133220cc4d68c6918b6276c074813d12a601344e5893d13d6341c5f48d0f13e531a607a8c6913bd3456313860f19f227ea689cc5110a6271c1b889cb17d227cc49e87c513d626644cd8833105226b44a98d119a0e343e38f875113f634361f587f09a0f009c012867517ce193410e86a097d3009401082fd17d133ee1ba87d6996b0dd43ea4c6b906624b42d54c658b9a1f62628c9f719f6214c4e38c51139e341c4ef8c65004a008c1bb89cb06260cf445e88c3105220bc44e892b18d61f4c2e98cb49a171d2c5d44d0790a6271c2e687d710a6271c2e68c51139e0094011837713960c4c19e88bd105222743e98c6b804a00846354cfb93ee33ec68389e69a1320a445e8bca9a0f31444e7802500460c4c19e88bb106626b468189fb10162d0c4f94d05878e105a681c61319f133ee4fb8cfb13bd34061e38cff8bf21f8a67ecc15068133ee42989c70b9a31444e780f5004a008c189833d117620cc4d68c698b7a183c67c8c6913f533e61f587f299ef184c6588cef97b216aa498c99f126131f65c085aa98eb26bc4964c5198fa214c4e3837518a231963ea89e70fae174c2ea89db13ae316c492882918c9314663e8cf70f9633bc4fd880b13ce27cc42989c706ea03d44e089bb004a008400f8cf913960bf4128889d1052249462d89db01d204f402986b118ea314267cc6b318e627ac4eb8cbd19163192677cc7d19ee0fac3f589e7196226b4419895119de203a67bc853138e0dd4013802119ee27ec40589e713e61f642e985d513b6275c62d85f90aae24944148905128a12942d4864299ef214c4e3837507d61f642e989db13ce316c5bb8cb098d731ac1264ced85760d5a63ec9df10a6271c1ba85cd0fae03d44e08c7d13f6202c67689e713e6276c67ac5f919e71c143ef4cf185fa094263ec9df10a6271c1ba85cd0fae)) (q (ReplayFast.packedGroup 6 0x3636193832900391bf632886fd089a19c26c5c05f138a0d4c1ad832901dd22564a98a690ca222546c04d89918e26bc4334d878ca2360637d86709ad71bec3f04895828a29140fd8203131a24945348651140227040468b7914b2225452885cf0baa29545308a41089a11142b68d6b0b0a17ec02e883d102a204c004831f0f7135ae50089c1011a03140668b60912b2de43378145148a081452481fb040626340fb809b089210fc44a8a6d1ad61f3c3e88d069ad7298452c8d8114d219446b54d819402270404685750012204c40a883d00ba35e62ff87de9ad72fec1a98d4787621f8244ac145148a112c52a85d3148201145308b7914b219bc2ab889499a70c6c3dc4895838a22525fdc3110f7122f61d88352912b03fc17e81210f0e1a165fd886a828b26340fb8a690ca228044e0809b012e02343428a65028a29c4359826904de08743e7837306ee292452081ff040e0c4c44a8a6d0dea22f45bc8a5901fe1ee41b584270ada15d44638a55001220cc2e7881310ce294440a835f089235525bcc5c90b8a29442258a54917b254c3384895813a026c6b187af14ea1c7c1f5877b86ce2f5c46541458d0a29940a28a6912a61dec40e8a6d1ac629d404e809b00c601843e28999106626b41f587f110f71c7c6af484b87d60db240ec6510dea19c23bdc6510d5e19c437a8a6c828b1a145348cd3028a29b21afc1bf019604720a2c66f087a299412089530ca228044e087c1133a20ac4c08a61028a0d7c40e8a511a9a10fc2ab8a550f0e1dfc2e3877b0e4e29040e9822f01ee002444988179352205a40ec09d012e1ad424284d08ef70a7c3e0899d105626044a389991066231c3378651140227040468d4d089210fc2ab8a550efe171c39287230e4e290453a8d6b01f60f7403b8849102a20f402e81c10ef50d7e53087c1134620bc437899d1056260447089991066231c3378a65048225ac4a981f70ca228044e0809b012e0d7c40e826f0d6a29442ab8787053e0dac1898d46903b090450089c106d60c4c5248d4706e20a9414f8a411033071420f435f8cde299412081f71402270404d8097011a08740e982690d6a29446a684490aae29543c3877f0b8e0a7c1658a41045e224440a883d110e017410480cb038204720a2ca610f8226744158981133220cc43d866f14ca09040fb8a011382026c04b808d14b20d7c10e81d304d21ad45288449087e155c3c3877f053e0b2c392822f1122224c44a88151032207441e8817109a017400480770386040c0a2861507d2067a1afca5903ee10f433787c1133220cc463892d1af203fc5208103020a03d4530899d105626044a388e10f7e25ac45e865114022704046835f06ce0f746c08371149207fc10383eb07ce29d41e38d8708221dec3bf85570a9e294403b85d11096295440c844516f11dee38f877b199a20226c3c7810f0e107c39284fb1b0b070c5b8cb7100ed360e2fa860f0c893606530809b0132025c13781370d6a030452885d70aae03a43c38a49081a0cea1afc24114022704189835f1a8e35fe1528d7d853e105a6bcca5914c235e45208d7b0b5a183c3098a751afa0dc41b58313149135f604d809704ca09bc34a869110121ef41ee831106dd35ee3db836a9af329643df809d012e04642ee836b0d6a13443db8d7788c616ba669c1f70d0a299404d80970d5e09a43e489991066231c4d68cd314c135c607f85ae99a7358c53a821d07d633e4681836706da183c52c831101ea334a6b1c09d0136018c03087511abf1c6c3d54d4783ae0c6c18f8209110e205440988a7001210943678d470da923de152829f083d20fe0908815037e216406b482381fe0daa342ca690ca21a1453686f50e4209044a981f71402270404d8097011a19c46af8a710f8226644ce89a3106620ac417895d130221bc34186810efe1e0410e81d3084613ec24d851f053e099441f8a4904120dc44438889111a290440a88191046358c409883711ee0024025844f018a047a6afc43d0cf6357c528844b14aa171452c8a61169711b42ab877f12fa26bc5a54d5f813a026c04b807d00f628142e486bd04d2357c268483f924a22f450089c1011a1f044cc899d106620ac463895d13021a0c340877f0f02108c27d849b0a3e35c440c8817107e23cc004805d089e0c640638571067605c42c24d71858e2804046884b11fa01dc23a8d6787d204144b1c31306d11a160fb896314d235c43e78a710f822664419895d12a6194404e809b012e018c030871b0df6359c3388a51087a1aec26882690f56118c10e871f0d0935d63998d0c9acf1f3c53887c1134620bc437899d105623844cc883312ba1dd412089530ca228044e0808d0df61f7c3f086711a9a14041e583c9087e295402e8d67107a20fc39b8735102a206442488b700ee0bfc5308d73837a0fa420e4d718ca2026c04b826504de08743e586bb0f1e29c452887c1133220cc4ae86830d0e1ccc2368a7514b21bec3ef87e10bea29741d883c7076e189c2f68a49149a20241cf835292c729a437d89629adf15b452c496392a629a432889630ce12d4e5a9895c9ac30714324496394d219440fb843d1ac229442258a5512c629c43e389a3105e21bc4cc883312ba10fc04e809b00c601846b3871f0e361eb26b6c3b3083135ae50089c1011a0d9c1b681d7063e03ec59c4d698b1e) (ReplayFast.packedGroup 6 0x267c4b04e01840a0ce460a8bc49a8335043e34dff8e521c8c5328a691bfb19743744dfb8f8a37e64cc8df7906626b467c482f924a20bc4c34c6b88c631aa6fac935129a233a4c5c83313161ee26f9c0170032199a6f8c92f135626326f7c56d08da2e0622585ab1702160a6f6c09d012e01f45028063138a125c22f84d0974f28144e2865f174d34663e28d19107937ae0e287c50c8a327e64f899c98fb31f441e4de3840a2fca6edc2fd049d24b607f81c50b5a24b441989430c89255e2b680cf12ae20f26bcc1c50c89336e1ba814097f731d44cc49579bc6248a43dc43909e120a65348651028a20a437d867312a220cc4c5895d10f6027404d809700c627144058d630f5e299438f868108c611b452885cf09a2295422f856d08662fec3de495385fa1e0243dca6114ea29a441481450ca2184c66d8a6d0df619cc4a88833135a027404d806300c221ea414ca690df620a452885cf105b369452a482994d219440a286fb0ce6255c4168929105229542b6844b1b2e160a414c7cb14d219440a286fb0ce62544419895d12a620a44bf89450ba629045308d791ad61f7c2fe8dda9bd315b42c14daf83d21ef240acdaf0baa290453486fb1029379e38f86809bbb310c1b44dc78e461fba6d7ca5114d205145308651013a026c03180611bba29d43098cdb14da371c3398951106625744d68daf10f721ec3f74cdb8ca21bd43918cdb0ce537765288de71bba29b26f3ca51028a29a4031806110161c6c328809d01361ec43d686ab0e3e2994236868112ba20cc4a88de58df619ca6eeca69028a377452a8a690dea174c40a8a409bc720cc4968de181fe16b26efc60f0e3e20026eec6510ada112c6604dd797fe2f126e5ca69028a372c52086510df6369452a85d31bad372e06081451b8e372c40a8a709b2b0dcc3ea483d8ada161240aca690ca20514530806300c21c6c04e809b0ce625444a98833105225744d68869128a25fc6b587df02e217e42fe8a550b9e17145288a591bb61f2c40a8a6d0f56202c6ca4815940227040468557124a1dfc16582a10e4a017441e88151092071403b811d033619226edca69140227040468ddb14da155c492877f05960a8438f87250e46017453a883d102a2004424860f00ee06ec3244ddb80c6018438d8a690ca2027404d8d070f5a1aac38f8ce714c9376602e84db121e20f26ebcdc914e137562b68b358f722cd43e34daf8d5636bc5324dd3838a33726e8c6510ce5373e27985e89b9b13cc2f94dcb94d219446e4cbff0ce5371e37d8a689b8b005c00c86670f79239e4dc8419106320c44734dc389e617c26e0c9ad106625443394db9844e29126d7c46d1b331ccc3404d958e3e105653a82458c261fba0a2ca690ca207dc0a2882910d2232446f895f118e29c41228d95148a08145248415064a0d5c1a980c1076236bc52c86fb1b3236e45204d998ba6366452a47e78bf21f9a20ac65103ee365452282051492293420a80c11b5e29646e08a410ba6175452a8a510ada112c2c389231066262c6694dc1948a293420a80c11b5e36e452c4daf8b9217345308a51148207145f0441583ee026404b835706b60c441d883df06d20d9c07a8243026e10546d68a40848b231c53881451052241446f88c910d207dc3e88dc114920dcc1ba8a45148236bc52683df06360da41b380ff043a090c122822714b229942e48b7914c2294425381c508c6105409186a5076203043dd83589b5f231c5388145105223246e08a4906ea290443481f7064a370c52c80ff1b5e03041ac8da914d1370e0a288291192231c5388dc114920dd45208373148a1f443e78905013617245bc8a6114a2011425585571a0e29b26e0c7d10f9e07dc04d8097040a29141bb826914820874189836b06ce03fc1ee83eb14b229d46ac88049b7f0c6c1b44dbd844e1a0a6ddc2430f01365604d809704ca09bc10e86b90d6629b45b58a64986329845aec5570efd24962ab8786918f30c40a2489588da1a1a437c7330d0520fe2fa859c828b29a46d481449027090c20b41459b2a05145228925040a29240fd8203131a254c0fb8a690ca228044e0808d1026290407485d106b229445fd857516b9204e44a8a711b2a051452287c7134620bc43789991066231c4928579040a29240fd898d03ee29a43288a01138236ec1ac831117f615cc2ba80ff06d600246d78245107e204a6ddc89514e236543e389a3105e21bc0608db981fe36ba6dbc4490ce136c621f8465094d2d7632886fb0ce235ac21f8b5d1b6136d62b98b689b67183c2f44db18ca21bec1e586710fbe140402e4daf823a36b60e28a609b5703fc6d3c3df06d124965348925131a05145228205149236546d38a609b530ec46b54da78ca229542b68bfb03ee17e42c185850cde03041ac8d9b87621f926cac95314d2194452c8d9b0df636526d2ca611b4717e43ef4d9b912a051452c837f1b3536862fa8d9f887a16726cec2270d0d366e0a28a45112a29c41028a4903f6080c4a981f714d2194450089c1011a1bec338843d1b2a29046cd85c314a229840228449087e35e43e487df00ba268c2fa883d105e167440a886f0182204c08f80f70011366e6ca8a551b160ec46ccc7e71b2f17e45304d958b96171c5288d4d14a9364e2fd8d918ade15c45b04d8f96b20da2415c7c9133a20ac1ef88e10831))) (q (q (ReplayFast.packedGroup 6 0xdb41b4821d0f6e35dc3534fa58f6a0c7410486729f470ab41854fa1830a18347cfc06907b53e7627685e89f3713b43774f99891a1aa27cbce3f0fe13e563d485390f613e4e24d877e9f2313b432e875d0dd13e3e276854692df26144b74f8d87f61fc27c5c04d02813e2648784da9f0f1b7c2f84f85867222fe4cf88be92d726ac4b54f83835a0ea27c0c7130e2a01aa7bfc16f0fc5212642480769efb0acc1484f7b88da3ca27bcc5ff079e1f8a7bbc2d705aa0d9a7bac3fd1ee718643f94f7182de0cea6bdcd7b1bc120864108076908b017449f88449edf1ecc3384f6d8f023dae63b89809ed31bdc3f04f67887a128a720c5571c8209127b2c31301fe0dac6fa85b09ec717f43ef4817902e00225b6c05d16da22da66cccd9074d3d8602e844f108223d64cb88f49ebf0b2416383669ebb1ca41224f5b81820cea7acc7b71bc123ce4d488f29eaf1af42ea87da9eab1af43ea4f53816a05d40784f5183ca08627a7c04d026d3d360f681eb074d3d2e02685d5027d3d2607f8a7e9e8f2f646f04f458baa1f627a1c2af074d3d063ad88089e7f1c7c4044f3d8456196c3414f3b8e661fba5a6cb4d00ed3ce614683a69e6f11f42df4f35864a0e9a750c32d1d413cce23e85b89e63189c4044f2f90ce04820e4c1a102e60722794cf290d013cb638287e09c7b1dfc4aece3d12b93cae35e87d89e531ecc2d74719875e0e9c0bb8b748e2f1c5c034871891f7269c47d4f278ce619e4329844e9e4b0c6c1fa8388880f06bc0d98bbe880b101c04284049e4711b43e08bfb0b613c864a385ff1d833b043f14f1f87fa18743f94bd79c822d124b0cbd712c13c7624785350a861eaa78dc5570e421bdc3bf4c058f8630143434f1986ae0d4c0c080ee9e2f0edc56545118a22159269cc64f1a713c5618d8f1387be0d9a788c6b91b2926364c687b89e1f126c3214ca1807e3282786c7591e170ffc4014f09944a022a783c5c50b313bee1028efb1c453c1651c808a9e0706bc2e04f0180323bfe00d8e949be3193c3288b1899a7334c6f88de09dfb32bc1264849934e212277dcc1506713be621884f29def2c2c2e78ad699971a0466586709deb1ee46f885aa9de700ac017859c9de320444004973934e25ca777c31506713bb622584a3183e160a775c1c508313ba640587d29dcf1adc74b4ee59ca21eaa4d6c9af135a340a771c2fd0f0d3b862fa8c589ce3027404b846308da39c276fc64f1cc53b7617e878492ab267c21e89550ce1249e4cf89270b053b6e4cf89269db30e8c3de4ed7984a19c23f2c3b70fc93b560e28e150c893b4e2fa8d3a9da3267c4aa4ecf86221ef2435c99f10d53ae675c89b49d9b08145e44ecb8bea34fa764c3790fb13b1e37385f2920f267c4834ec58b862cfa5b2c07b00c227145028b649d871c7c6864ec182d2191275fc6570e6636f275ecc3906d93aee071835491a323a44684c078f82193c6034eb9972a1a0275bc0f50b81391e2fa8c591c8d3ad637383ae9d671ca43918a650cba29a25b2c1f316ca0a42758c07900be3abe05e815a9d5b0ecc7004eab8032122c08885c09d530f1c19d4ea78c9e1c146a64ea58e3e1baa6c6c9c5140a36343de4e479c8e29324cec7c1133a267c4d98d0c9d470f743f84ea181720ea274fc5571d3b07143254e9b8b561a0474ccb9512653a5e04e8097140a01f426a84d708a6125a74ac32f0f79382e705899f1302254a705c9611c153a4e4c188e29b731ae46dc4e91997638143f94dff8e3e37fa747ce050fdd3a3604e809b0de61bec3d5874914d13a2e11986a09d131e144c1c985130536e66dc86829d0f11b42ab84a298430ca43de492b9256308419d4e85889630ce61985829d0711b465c4e818dea374273fc72908da33bc3f748c794d21bd44638dd086c70d8c3444e7d86d22e641b3484d909a01da73dc46d0b5d39e638f87ac994b3294322494b929a252a73bc079140a03a407181109c8f29742fa8e771c8e1ef273bc5f51cb21eec71b85f5140a27145b281590be61b9c73acd17075939ce00c81591b9939c62678a509cdf0f1c3f44e6d8e962022735c6f50ce539a63798e678bea1f7a723c3251c8d39962778b67074617ca731c7050ce139861d88e5c9c6b026404b83750ba638d272fc7050fd139762fa87e29ca70ef43f14e379c6e29b4721c5f519e538e619287bc9c6f38e472185f500fa01e472987fd0c6a178c71b4e538bea38e47298e5b8e96396672a8a689caf31d44a14e558df61f7a729c09d01361eb4728c6f30fbd393e35d8a449c9b29a43a587ac9c97183c6fd4e498c9e3672723cd3f1491391603c8a05024e02cc0884e439ab238e62fa807d00f218e42f18e389c831dfc71fc9ad1c7b26bc4be4e3b8ee21ba271cc07b00f2102471bc7e307620f1c1db8a4918da293271ac0e9028138ce3948c909c631acc5224e2f8e42195c3404c2981ea30a2716c3130671379e2318de69c4b0304712482f905e252a715c0e306b138a620786449c4f0dec074837e9c4b10f42cd4e23840a2f0a710c43d099d20ce41989ad1c35387e37183ae9c3b173467d4e1b87d61fd270cc6ab0f5d385e3798670993f382464f87c09c2b37dc4a14e13813a025c708c4850d62172426a4e0f8f8629c2706c0cf0679382e35e8a450c9e36f2704c5570c85381e4d988cb933e232a702c9b31c07) (ReplayFast.packedGroup 6 0x2b8c809c2fd124940463e28999181a3e92807c2f30f0940361fc83f716e1402e5cd89d8a013035440fc81f10bd401e35587d4a00b0c6c7fa42ab84060ed417b82730555400e42e8840a003155c2544fff8d621f4a7fec09501221922784c5d50fad297652e8f089ff70bf44d34ff9862a23a2155c6ff05553fde432884c9feb23a44d84ff3801224027f8c9b11f493fbe2fb8fed889a160a7f5cb0d1606184c57a4fe986360d9a7f3c27f0dd93f962cd842f0b7d3f8e317863100293f8629b854109a93f7e1ef8fdd876e105a7edc28d0e313f662aa854f16e13f5e56583df07113f562d680ff151112fe25f84c50f553f4e6b5893e9fa303fc2d84fcf85ca0ba40fa4fcd846e1aa27e5c28d1f021baa7e4cf810dd13f1e044853d1f8b1bc44d4828e9f871ab434f4fc18a8214f421d4fbf808200f42df4fbd836204527ddc5370ad13ee62a0849690df195c4374fb19f623ede37d8b249f6b1c843674fb3835a056a7d8cfa9164936066f88d809f5f2c947d6c3b71ad53eae49f8fa98ca219c27d3c7050df62c827d2c3f50fe53d462ab8045095139265538e49163d38de2a287711a2b021431d4cd58cca18de19387bc8c6718dc0438632974b020c03f863a947b1e3c3cc86e89473198c3de4a3588ae133a518c453099d28b60d881169453197c34f4a25974a2c42510c3270f7a07a41a94a1d86aa0d6c193821480a7025c0294a1982b617c250ac0ff1505284600d81f109e21bc2506c6630cca0072502ca05158928262cd81830b29275671b860713a928163f083bd1561280e15686ea93f310c422a89dc939b005c19489cc93eb1a8435484b90d8d27c61de8f2c93db019c0ad49e5808200fc35449e18c9e089c47486870b4f169c1b549dd8dd226a438e421383ca084a4ecc205179527562f08609135201aa4e6c0e313930d5c1aa82bb0429271627784e70bc2270e22d8594937b173c4ddc6b10fb126be1ef8416935713bc21d49a98dd20acc3784213855e084a4d3c31b07be089c1b3899f990e105a4cbc2031785264e1898fa49323197c68a401d93ea00724c7c9e1132526364ee8990930b27a44c7497793f226324a6c9fd130924fe4f88976926b27644a6492193a224fa48fc9c91269245e4f689209223273448f48ef93aa245a476c9e51221236e4e288ee8077270c4764029805200ea018c9bd0061007e00f88da932b00b47a8408b85b23352029c02900a5013e014804e80a300a40284049811e0122023c08f008d012e047804a809300cc02440478066011a025c0330095005600a808a8027004c04540118022022a00eca350039264e510801c9323287400e498f945200724c6ca390039261651e801c92ef28c400e494d9432007249fca11003924d6504801c924328b400e491f941a007248bca1500392446512801c91df281400e48ed94060072040c081003901fe03f801c8083010400e403f807e007201dc03b003900c6018801c91b726ec00e40838106007201ec03d0039017646d805c8013236c00448b191b622c2447c8db111d226646d88989077236c41d4077927e01da421c977108520964bb8824903f25dc40f481b932e206a445c997111521964cb886490bb265c42e4839932e20e2475c9a9122122a64d488a8911326a4444485b9352216a453c9a7114d22464d3889090c3269c430487f933e21fa058c99f016123a64d5898c885b26ac21648d593562352428c9af10a1078647481e091b323a446c487191d221c242ac94d10a9067e4a6819e908f253442348b3929a24d2155c98505551ee64ca87b8910b264c3dc487f931e1ee243ec9910f7115de48f857690af24842bb4531922e14c2216c8ed08592156477842c90a323ac21642ab91660aaa0f0c88503c1067e43f819e909f21f40cf40b190aa02c2423c857016101de42880769087213c03b405d908e0172420c84100b92096421805c80132094004481f903e002240dc81b00112ed63328bb49997193c6654d15802a34525ccc03517312e4e01b8b929e3b010478e4dc5817a3712755c0151d5530163278c049dcf173c7734d078136341a7d1c72119d13d5e1bb8f569e970ddc7a54d2f8cc234ba5dbc041176d041e01a8106976319745d842ff81260bfa0e3c091038d035601180d481af008c06b4209804a0822117c037045d11d601c847488f300e423c4477807211da227c027089d156604a85588093008402440478042011a06cc02301b1157604a855c8ab702542ad404b8042012a069c02301a53d461578f5099ab026c7d14511813a144222cc04119a900be01784589a2300bc6884d31807a34c22b4c09d0ad1125e0208496891f010424744938082124a24ac04109291246020849088bb00bc22e40538076014a2b5c09d0ad5159604e85648acf02742b340ed805603b2077c02b01dd03c601580f08613026c184430d81360c32187c09b061d073604c81cc809f00ec02741cf8132073a028c03b00a12eee14b8bba975701045d54111807a044208ac03d0229044e01e8112847b00fc11e4239807e08e208bc03d022d03ce01580f28617026c185421b805a086a0e5c099039508ee01f823a847f00fc11f445f805e117a22dc02f08b511860178460843300b410c4215805a085210bc02d042d084e0168212839302640e44f5380563d4a77cc5071df10f5e01783d69aef)) (q (ReplayFast.packedGroup 6 0x27ec58b8315077a0f7c7bc820111762d5c4698389070e394c3f0829d0bfa4336412887906d212960c980a9028d0806579900b16560ef418a833b01823de45398a3b13f6394c3f085f50bfa3c1c2cc859d1602174c2e7843d151e2b8c061804521a215cc23284a5040221144578eef03f20c541c48387219a01cc0cb86cb1de943d621e84aaa1e70b2412750f18a9611a425450ef833a184459b50ed8a96128a252c8d7120e24c4252863d0b5501d68348075153a0fd45f5ca5f13ce0c541de8e530fc2140c5f5908b02ca05bc1c4833b117e235a845c605104a24e25cdcb9b067501d683483f500ea422c54b50c980262442845c9cb14860c541de8f7921161fcc4d989b1117e2354777833b1ca60e241c3829903aa028c2fe8845104a22bc43c81471ad601cc13c508b8c262a6430b86190c1e3de450589cb14860c541de8e530fc217d42fe863d1bba1f1455285c51e0e40e42ca85b9018210f423184b106762a544608d1f0945377618a899b1332324c46a8c0d1dde0e1c3f882a721152df6009897680eb43ac7bc90d700073de418a83bd1ca61f842fe8beb00061fcc4d989b1136e21ac45f88d512962f94777833b07120e1c0fc80a31ffa2dbc420884500e9000e72985f50f7e0c541de86131bba000c52b85c51e0e30fc0608b7c9bbb31446ee8be4800718641de87e117d6394c2fe8f79062a43244128003006a21e41b481471192439e46a8388a1af0c541de8e530fc217f45f590d721ce43b203ad0cd123621744578074a1cf439c61689f6a1db1fcc4d989b1136e21ac45f88d512962f94777833b07120e1c5b78d55104a07e405190cd1236229c42f807580e601d40c9818b01aa09e437b8649024201142ad50e7a1ce43243e28a36a1d73de452989db062a0ef487587f3136626c445f88cb11aa0da47298389032617f486650eb9436294c4ed90c98c2e186418a83bd1ca61f842fe8beb16de2cdc86487f1136626c445f88d5219a0e225f5c31517d543a652989db15e21f0c873c315077a266c4cc8c9311aa30347298f7907121fcc2fe861921990ee62fe83b8a1cb02842ba85aca1c7001406a50e18e662c7286fc0c10b3143762a58648a1b717142e98a808d971b2c13c4cd78046008466b50d989ce159286bc3bd20c229ba86ac4ab149d434e4618c89023d4346777820103f22d82867c575015216b2866c31504020cec41280a3219721e40a350c79eb61662862c005000e15da834d06921722c5a860c18f0c8941a61fa90b9153a41a486087f3218a26ca860c315077a065c8638388a0d32a748608a5f13ce0c541de90c920d21fc2864c315077a0b441c390c791ae431645f89d8a1832a7451389e714be0c541de90c518de41a64d989b1117e235483482011ca60e2430090c110e63552862c315077a212472987e10c02180c6aa8beb84020a745f588baa1872a741de906116291b363668278a1830c54834833b0192051a85fc5710192161285ecb9510f9318630d8c60a17714b42d54cef8c3633bc66350b98bf2394a844c617211142de3288ab6a16b2adc3918ab8a167033409150b188c6128a857c849166e413c8508d410b0611342228d55018e205a856c6ad195136fe07a8dbea15702841b4444190922cdc827844121423502220c0cd018a35542208816a15319543298816a14f184c83850a5944a2c4a440c7331621187e1d983e5062a22ec4618c9311a6303461588df07120e1c3f887f30832105c0cb82d10a5e058417b8849166e209c4408d5510ea25040e381470c3e033c2ba883d0a02161a851cb130e462c426a7d04f1a9e42862b78571102d2f864618c891856230468f8b87019e0114225908f18fe2f8284fcf47196142764248b37109a206c6aa904f0881426e0f5828e987f23244d883690fe603d461f5099913a092284bc0d1019235544208b6910720884024824ca0ef0ecc83b50958ada2c02849c5cb090a16fa848c08f01260942847c44b0b061ecc5e2508d85960b54124508b85a22dc2220c56f0882160a7fbc3691eee3fdc0835089992a190a843c0c90b0d42161c49083828617b2840c65d0dd541fe2e48ffe979b051c5e68278a0fb194457d507b820e0da283cc5d51ffd41de0678eeb20eb326c19d50738cca0a0c37550718ada16b2837c3b320db06f420c506b81fe29da760c5fb1d8141a618a83bb01a20cea833c015002200fa832c0450955418e38385550efd41861028b9b1ddd417e645905d840a19e282dc60f1f4921de4dc8831136223544d988bf062a0f941d98876a0b314f477c5057a0a20e2282ac7490d3d414e3918b44a0a323644dc504f8bf617dc5b74201862a0802826c33d20971ecc2bf8674a093347c436504798862762493c44b124d3b762ab8edca08b15bc2b88b68a08717dc1dc50418c1e40fe07a8bbea07b108c23c503b8aae1c8c3bf50398b8a1f4a81bca6314562dc281ac2051c4b322c64986751c4a0cf2699c7c31a662662819c22504422ce2818c3b3067540be3998c90a05b26cc642902b8f822c2a1dcc5510c8508061dc8201067140a617e8818a04f155c4da89831db94096590855715b9408e4878d54a04332c4775901f906226e280ecfa507ea089c7038fe890ef0cec1c48eeb08320584051818b028e035442e8876a0370fd41b450198cae1ccc47489b10fdd405e2a1848ea02b) (q (ReplayFast.packedGroup 6 0x2d828d7c04d09a52dae32b8b6a9f8b1eec7e251ad88ae37728d5c013002a00f28d4c7490d41469e2b98816a34b16fc2a08458a34710f42ca50d5812a023c86a51a181822e6a14cc1d5053209e28cfc2d1166d434e011802118a22f9486989c6a33b21c449b519b8e0a1e1a8ccc7050efd465e6158884a32b194443f51938ada2a5a8c8c4b1231f10bc22d518d886a14ec247518b9c0624c48bb4e81840a3a02611cc230b0d46262368ad2a30f1fbc6e387291631461640e8cc51b8d460e5c3887ca28302548a043f787ee460639887f0a2ff112c40e517d840a42428bdc97f0efd45e601c80350b5d459639187f0a1d320d4024506d8cae23a2596c55913fb017448e4813889a1c1c82e45eb8a022d8203ac38113fa2af45488ab322ca01d4836860f0c32185c3098ab1155e204c62c85f50bf22ab42e28f07177e16542dc80b321d20434073812702b644d42f5853b08b1204e1f28a47141e204c2e487f10b72121455a87330e7e2adc59b8a47139e0e0462c91710bea17f42fc85e90bda2dbc55684e7052a2cb4783506d87ca0edc5598a910fe626cc4dc88cb120e20c462c85f50bf22ab44098aab220e29e42e98595087a41b28bbc46d22eb1a043d985aaa26b1aac3ec506d8832105c7f48641048e12aa409cc590bf22ab42fe85f5076e1f848b889b9106226cc70188cb1da20f9452389cf0d6e173c2ca8d6b0e2210f455b8b6f20da44d455a864f17e6204c34151358d6e1d2489a506d87ca291c507871f226a2ad439e873f20da2cda89ac65d226a1a828b9d16b22e235542fe870b0fbd45c62ff83c10fc501d64078074a267155c70483b90c9217fc899516f85f21e1a8b6c9471e420ee46aa516b877e45a638687e0a2cf32cc3828dbb178545964068074a2c70efc3f05161838a10728afc2271fd1457632d82210d05456e21891598a0e116a8abc5ed22ab44442ce513d87ca3baa4fec003154e402c59583bd14e627ec58b831513e208144ec8b29118222ec4618c93170e234c644894b11be394c7bc87e11f5e44f43798873114e27f48aa8a8e93fb2c5c2fc8af30bea27f42e991530b2a037421e8bf3163e1d2432e87bd16661bac0f889e4a2ab2c5c2fc8af313f617f4539871116de28ec0e2910107c20f8c59b915517a6173c30890dd15c5455658b85f915e61c442fa91530b2a030421e811d094a19d40ef838ca2a717d42cc515188da128a8a7c5bd01ea369a4d7c2fd135d453641c8840a29711948a25149838605bc3225147818216726eec5c30b292fae0508106971b193c58f488383ee2e3230fc5c70b31000e0018a9d17d6187c57441c79106071a30fc9e714be289c30f89d897d70f945f546cb93e22c4a0efc1df0d952fae2bc8bea90ef22fc19d4003800621dc85c8a9690ef000c1de8ddd062a0fd443b87f31962183c54c8bbf01ea0da469f8b570c7e237420c50eb8aae2a52001c00307ea42e487540039bba15e41fa80029d731cf42358eb9198d45162b985aaa2870be43868780a283024c3c2513f812a3f6289ec3bd1ca63de43f085fd0e22355243bc57910ed44ee10e8cb2a273118c89bc56d0b5526ee2ea89baa26b08747f44b3f8b922cfa899c1bb16e144c629a8566a25f3ecc2f85115a2223c1a874cf07222217b2861d1150bd137766ee90c2a1af217406a50c3962a430c85c8af0a1872c5486b8aa49bbb430c5f790e91416272c52183f50fe631bc30c87c31ef20ef472987e10bfa3772874d0b921ae0fd487450d79ef215e41fa90d6a25b17ec068883ca25706341b45129914e09e2893c651164544961f2912387663baa890c5571c1205ac324511f8e462c4a88ec6650f79348e10e8d22a23701142535119835a02fa88bd1110be144560d685f09107210c44151138c9213f4322511182ea02d4076503d91aa237a800c045095240f42554f71807200cc8008a1696b31f0c5ac8fe887770c541dd8f70a21f140c5b750fd88c612a283bc4630952293a824c31520ed338e13886ea80eb01d45588075157a2acc82489b31362232c46a8c5906360fd467190d9877e1f8414e838699c70fd42ff85fd148e273c6aa887306360da42528ce2a01f1cc4807504980ea2af487d8aad21fa2acc86c8fa50bea183c309863f0c7a2abc2e28bbf20723c1c2dc87d70b2a03d40608463024e10f42588a791556047482484a2a21b1c444cb501b8636406a883c3e5220143667d290d9168943f603a90fd136632143e08abaa1fb01d455d8abd21f62ab4559910721fa3e92884c0e1030d43f654887c51342315c4cd88d5148e283c4e7860f0c32185c3098aaf21fa17f42ff83f50fe2442459b887516de0efc3f0829d22170e1c1c58323028d43f63098aaf0c2e18643078a910f8a268462b8a47141e273c3f187df077e0f041fa87f121fa4426165873f05aa2ad41278ec5008a2aaa883ca79157643ec5568ab31f4a183c3098aaf0b8e0c6c1fa87c513322d5c1b480f50b7944161138b5aa1b31f8c3ef83bf07824362881c5050ac944061db8eeaa1ff292400880150026248286ccab30c262abc30b86190de6291c50789cf21b243f659b870f16dd436638f873f0e761cc455a8ab71572197435590d8a1f72acc87cc5f918b1436637487a7180632a486c50f7a11e112c38781fb1b22160a834c5f915cd08060bf814080eb41a403a8aa714e6) (ReplayFast.packedGroup 6 0x4bfe10192fd83f62d8297dc1ff062e0cf297cc0ff0239308e2b680cf18454bde32e875f0019309e3ad88029847112c6138c2287870f0c1038340a5eb12442e052f385ee080c12452e1808a4b82978c3b3062a3bea977c74b10054bb61ae801c9847081461187b517894bae39987f0a5d3152417787aaa5cf10fc3298674a5cb071408e52e3906a011a970c467094d4b7e0de8b70a5bb1ac426852db87de2dc296cc5f91bd14b5e2b688e8a5ab15b42d752d38bd24b462a286e8a59f1d843158808a59b063c0c887f2a59720243c78804a58f0b4c96352c983b6074c19c52c7858e105a94ec31f0ae223a22aec51f0ab948d60e28deb1aef192c290855a93a3112c91a8d4c805b232c4988d7680570f74626400f90163272005d29d13a2003c015802d00154b16796801ca587055c2f652c1888a160a005c3590762002a95fc9b31a0548661ff83a69afb0f0c6be833880b7016c1e2833b083e05bc90c82fea57b2014404875110214aee1e281c3248d4ae63a58810990720c464152b78b8e166a95ac6af0d41002e00587e2a567453402352b18a561a02957cbed045d4ab614586f0a5570bac20452a985160ffc1d752a7878e0fac18989b3137222fc465883106720d9c1218d04a54b0f1c19c52a38c3611a42d54d6d87be35b20d1c1a3022d4a8635987d8a53f111440d529d801634fa94dc61121b94a661f58c3e97c3033c5f05297823e4a566c4836aa3d7089c8f55293844e11b47b2529184721aa2947c73910914a361fe83692517066c3f952898e1e4174943c5010fbd4a161e69168a5070ff45fdc0fb06d127a63e28bfb0b5d002e00589e8a5030cdc825527f973241c293ec6010fbd14a6294927b884a136a93ccd17075149de468836aa18318548605275820a16b2939cb5706d549c631685e8a4df345c1ac526d8bd223b2935c5c7022141be1f1906e9ee70fe47b94cbf8e5e32fa934c41d02d2105a933c4fb09fa37a2932d263083205ac0b3883ca4c705c40b6883ca4c3172c2de525f9346252c4d089830f0a1044325525d8e5e185c3f750a183fe428292dc2f51eee1e0292cc3b70fc1495e1de87e0a433155c3254ef387f63ddc3f8400f93d2002c90c400d85161baa005c00f001a002c2fa85f91de6263292ac3eb06cd494e92787de8b03160419e52518e9242b2927cc1d11d219a42c1524d840a3722925c1b3035a0eaa924c1c5248f31e420c5245a08a221c10452438d3e1a943aa82389cf3193c1138fe9119223346458c571a3e2e54338824f09561a0c37982ef0a9239e2920c3b71e5948fe0a0813d021a072a91ec6530caa2da25f0c20517c20cf2611c205184546f617e8227237a1a0a611c44b178a0cf43d98c22925724ac2c5523b86ee1f5a91cc2fd0491477e38291dea46f1bcc5a052358f66161a919c8d50bda050c79251c5840a0bf48e288e1082d48c60a0813d0346072a898c4d32262135a917c92f1bc148b6358848ea4571d44914cfa70fbd489e679801ca44b1a1c07e9032a4471c1400e52218de61fa290fc7051cdd4876226921b888a2d8290cc00f001a002c62c88ef064a485e69f8920a42b072c0d0920f0bd9484e29e85f0a42306ac201520f834e072a906c71107921fa26e8c2071ba1482e113865906d6040c40d520986ea481e0748354a40b019c032871aa40716bc900ce990d0d47fe11380ff08da01146b88933126e315c43888d1049e0484208836ca3fb1adc26b51fb88e211cc59c51f991a21ee28fbc1510be147d62178496a3e718447e851f18a4e13728f7c313182e0ce28f6c0ff151d47ae4af8682a3d30f7c56851e7875e0ac41ed51e586263aa28f1c3a905620eba8f0c31323bf0f1c77d51dd954e476e1db8ffaa3b33dac3bf42cd859a076413b51d78c9a47568d18670a3a71ef405b832b0081474632887230ce2473e4a991cd991625fa8c1c65123063a028e5c3cb037e107a8e4c36923660fa442451c789fa422a596c7e10fbe0f2c1e484fd1659471676888bf0ce647063da8338a37f13dc2275167a30619c282aca61002600444c24b5f83fe2d7a7c9c65d20a923f61e688f38e221f822d1c655062e23a21aec7050c9e1ca48b387f106ba1a0470189810fc210343c0435d8e52459c3f887ef0c9e1c1401c8f930a5646fc4c08ed11c062f0c3388cbd19661f7c21188f311fa11d42d1835c91e714040e988f3102e113c2b8835d86ba21fa8dbc039236d46fe39491670fde14ac7c980390fe246fc0ce870522821dfc42489190fbe13f431e8558a2cf1ca43278705136626d47688e0313062f0c3388cbd1966459c3ef87e122820a940e9850102e221144468b4104113e4e394864f0e0a47043f789b3136a3b444c18f930ce1470623684630e52183c8e0914114ae26047688c851d4e294c3e08a6f238717142dc51c18e521c148e18781238232f44a88c0d0fe210343f051c380721ca43278705130225f47688c0d178619c465e87df0fc21fc4152844902e246fc8dbcb6f236d470601c87290c9e1c143bf87810aa6126c3388951181a1fc43ef87e1237e46dc0b882a116dd46fe394870505a60b2465991bd92ba1e028ddc1a9022146e632f8661127d46de29591b5833a2cda8d9c36905a60daa232c57308ca16ba8d8c0c306320cea065c3c7117e3b441a083390196030c3da83170ce619d43878711087e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4ac8c2b01e635bc52a939b14a217242ea8a59148229842fc8d50a737018c7238eb301e635bc52a89591856112c9cd8a410b9a296496c8a60a737018c7238eb301e635bc52a844b12b230ac0678d970b1535be2e793a10b3903ce4ac890b185625445e383311d661934030805f1b9619743328a6504324e6c52880f30b8a174c52c8a4114c211b42ab8687095208740229333148903ce02f8331273629440608a5501e6112c2e68d6f0b0d4e6e2ea85cf01e53ace723809d0136025c03d807900c201f403193b314aa16542cc843301823acc536845b277619743308ba70d6229a407184d521fe086434d939b04d22914740820519f94eee72393b314aa16542198eb314da166403d807900fa4eec33288db01c64efe5a190fea7773acc5368a6500c6391c9d98a550b2a10cc22d843d14d21bd43908d81191625fc5a18953149231cc5224eb39c8e4ecc52a859508661664031845b0d6e3acc5d38e8d277d3ace0318e47276629542ca843308b61adc759880b0b32027404d807b00c201f477393bb277e236c332871b0ee61eaa9dfc07b00f201f407193bd968243fa9ddc09d013601e403e86f30df61eac53486e10cca236c05a80b30be218e42de53b39d66391c04e809700fa018c2bc93b5276e29b440591fd14ea298452885f927664ee45328def0fbe296437d8a690cca198c46d84910b7e042c76a8a40994b071465253b98cba39629dbc7051b4922f63dd864d191619cc71187e903ee22f29dac43308bd4ece03d807900fa018c307938b14b216e42de8d49086e297427985ed0cca02e446d53b1971229729d7c6f31b454eb60ac85f0a757380c6de48bd917a29229d4c5f91a754e7e2ab844b0efe47343384eb3a73e29d49d48a6d1d662984723864d00c61c141ae8a650cba197c7ff8a6908b629442ca855714aa1dfc8e68d5aa7534e7c53a8a610fa6391c326809d0136018c64e86b714ca4e842ca8a551b461bcc3d6871f07d636e64b08db8a74f25445e38db8a73f29843e98e4700c64e7c53686b72742165452a8da31c9b027404d86f30df639329d2c74b14d14e8e4a58e08a73f4e7c53087d70fa61eec0308705168629241b98375148a290417e81c527461ac45328e0b044e1c7c390880314d20f74332866322c2236c98588e111ba2d5c06080e31db60d9c52a87b70bf216129d1ca450e0a1dd43dd806114a21b0c02289250cc22604985886b0182048a9d0c43308b5382e532877506e6291470586c2a73f0ec453087d71c8e018402f83db069a166452a85f91cbd4e762199328a7370184330865d00f60a445d387bb076201ec03c807d077a29341d6815914b94e6638f875b0f021bdc53453978b42026404b807b00f201f42b685f91a82030409c80f5022e16b405c860f270d4e5604c809700f24e229c9c31d043e49529c8cc0d18bd4e3e59b83c916dd4e366fd938b8c2629829c4c13f028202cc08b53878bda29729c2c5e914b94e0e0748598a70319d43da833ca6ff13548fa84d6a6fb10d43744e71887a39c269ac2051a6a27629bdc6f50d9d169e3db85a6a2b32ccc8ac5379851a1bba9b9c35706a606049b95377864a0d4c9bac3d107a601aa9b9c2bf00d54dc6413897a96e7199436c82bd16e61c629b7c3ff0ec620229b6c28b074e0bac3755181859246029b5c6b3183148965e38c7522ea16ac2d8873d0f6615cc2ba9224a2eb2f1c63a9174a6d30dcc1ba804ea6cf0cd433588e89edb0bf47b653658c5205542f653638b8a16529b0c517030a01aa9afc325240d4d762428be3215a1a9c514810b0cc200fa9adc6af26b308d43504db78e1e36da9abc3b90c8619142a5816916e14d567628be3036204429a9c7e326a318fc923534f864e0ca498c534d8fe231bc96682cb166d4d2e194865d064e27941928fc50a1610d434f86a904721abc38e5349804e009433c5347a53a0c7440d53458cd64702634c3f5168a0d9c38f8c68a427484c2f653439482004c00a8011123d4d061898366a67f15542fb9306a67b0604076533b8e422ada99cd33506ce0da411380ff150d4cde5488ab515723fec554533595f2457c561402f898a00ba36ec6dd0be22972618ce03130230c2999c09b012e09a4998c7d104c94c9617d8b70a35710f42ce81c50f8a268c6449324a28b108c8a2400b801646aa8e9c00b23a5419e00590669f97002c7e54fdb80163f6a040c00b01012e960058ba49f93002c7e449d58016275203fc00b00fd00f6005803c8107002c041403f801600fa7dfc00b1f7d0106005804093cb002c4f2471980161c627c0c00b1f013c660058f1880d7002c0354b7580162dd21e1ca01011a270406781c525f60f0c0918d4f106e012a997c18502f20eaa996c8e90fbe3de421385fd0bf23d82995cb531f454ca628a845aa64f0714992c0c125f14c8e5ff881ca6431744076531f8ba204e298cc00b26314c7628384f0a6370adc18553198b8a3efa98bc17702b54c56157828ea61b002c9864c37862630da8dac52123694c4e5f78d74a6230bf4987d161123d4c3638f872913ca245a985c35506b20dcc10a53098cba1aa2983c6130c852d7e226844516bd1a8e32e87490d454c165ed847109ba2152819c64f25fe4bf49809032a60716bc29585aca5fb2f0c4cb92fca06740cc59b824905462dba980c225211a1a0a0c8c1910239) (ReplayFast.packedGroup 6 0x135a6aec43d013a025c21b84cf089629426a4c167028a16e421b85bd14c2166452a85f900f601e403e8d6f11b602e49c34ba782ce02640a28a610b3229542fc8097027203d46a48ba714ca357452c85b9086e236c6b7c6651cb135760798a710f8a266c60e856d13d239c46f44d49828a29840798a71021629645aa939696bf13cc9c2441590ba034a0a2c16701e629c403d807900c201f40a2865d0cca198c53288db0f82027c4cd8c93082a43fc10c8d5d1a92295472d8b5f14b235bc52080cf14ba2e245268315206135be2e5810b25e92d7e0798a710f82266c47e8c93183a35bc0678b5e9cb718046cbc70f0fbd2d7e0798a710f82266c60e8c9311fa35bc068856d1342315c500808d1382396c225844516be365c84b8a449cb7322c326867126ce19d26b7c56d140202344e092fb107a161c30186012435352603e807b00f2105487f8061028a199410c8d5d0cc6236c0b38d489abb03cc53881450cba29943e089a1172a266c645864d013a026c04b8063087a4e843388675098a1bcc382820514da29146ae87aa882b03cc53881450f822664606899b1916198c33288db0c9a027404d80631ade383c2ce843d274219c426285c30de61c145308a5914da1eac38f874b0829383e331866511b619745328d6f02ce1eec03d807900c2017c03e806314aa4ed472d82151c1d396e6b781670f7601ec03c806100be01f46cb81f71c1f0d649d883d89b2f03cc53887c113422e544cd8c8b0c9a027404d809718ce37245e28a6d0de6294435d84d11bce1eaa6b7c16700f601e403e80b5270d09ee64983cf1efe0d020f0ca01011a27044208d551036229c18b827b03c1354611f82649a9329742ce80b50bd905160798a710c9a29a40a286fb1b91059e0b38a750c1e37e40798e0e82cf059c03180611a92294438d86630cca236c0798a710de6183c32687c1133626646458c750ce21f7c21e8d5914b245146b74d4981e6298424c81670de60184031871b2742368c332866314aa236c6ac8b658b2a22f62ce80dd0bb9059e6a48d5114da22f40b38d9714c2396c3fe8b65277229925b2c0f314e21264307867b1bd6290462c8a4d0fc603cc3dd8099012e0ec41e383a9074e29243628b6506e202d475081369cb7027404d8e5b0f59365e0b38d490c1e35646cb8a550b2a16740798a7114b21f044cc8c751336324c060849900f601e403e85dd01d2037487f8ba714ca350c3db8ea882cf35246a88a6d117a03cc538807b00f201f452886ad0d76299452281671ab2365c52c8a550b2a16742e88dcb148229843e086650cc6266c46d8c8b01c643fc10291ab17e5059e0798a711a92354453688bd14a21ab453286bb148a183c530816714aa16542e88deb1481059e0798a710c1e1934046807b00f2270403e87c1133626844cc89a3191630745ca8c7512964434321864514ba189c52c856d107a499c5ed816713fb27f42ad4ded9236156a6a8cded0b2a35426f6cded1ab203cc5288e9b130229842eb85dd0b3a03745d38a651e3648bc5344e9b81e631dc5384ded81e629c46ac8a590c1e193438287c1133626646458c75118e19c43328663228a236c3ef8d6f94c2140424c808d00f601e44e0807d0bf217fc52a844f0b3a038c47c90ff11fa01726a4c433087a03cc538864d00c64ed422d8d4914da22f435d84c5148a16643e0899b191619c433a86fb040a29a4524866501c6236a6a4c0f314e210f432687051a9522f604e809b0f561fe43d848299b46295236ec0e30b3903ce7598e470c9a01ec03c807d00c603cc53688bd14ca20a42e285cf1ade29645288a610182372c23686650cc6236c07190ff0dba352435c8ecd14891b7603e807b00f220a40318e471d6635bc6e586650cc6236c05a86dc9a93027404d87ab0e3e1d2c3408a75194f2e544da8244905322f40798a6d1d66027404b806314aa4ed44148a510b921adc6f648299d4e03cc53688291d661f2c04e809b194e1eb43798da4994f03cc53688290d722914759844b117a2994723864d140202344e0871f0e961b8453a8a611b4635242fc87110fde37bc9d389b314b23b6c2e6858b21ee03345204829917a29940798a6d1d6619346538a59105215b423693b30e3e1d2c74d938b14e94ece04e809b0f561bcc6cb8d38994f03cc5368eb3013a026c2e68a6114823a9c65393af0f55329e0798a6d1c8e1c7c3a586e114ea35242fc81c5194d3a9e5308a691abf1bec6d148bd81e629b47598e470c9a01f4031865d0cbe1aac53481451ac622f427986fb14ea1c7c3398951181a35243f748bd813a026c03080631abd03ce3ba8eb31c8e018c0798a491d4e4ecc532870506ba29d445e93a1276e29542ce8dcb01c648be332866311b522f652c8eb3013a025c03185cf276a22f46f6cded086e134245eceb30b9e295453085f90ada17545208a651c8e01ec03c807d0fa21f2c35e8a45117a48bc307880114ba1db437085e8a76703cc5248eb30f76018432e866114d2372c6d4930a9d4f3acc2e28d51a76e2952079ceb30c9a03cc735865d1aa229942e485c514a23a9c52a539b8f9e1f2c1374e6b94d205147354d5194ca03cc3268a01011a2704332866311b6027c6a88a510e0a36dc6338671040e07fc21f881b14c221042ff83cf0fd135465328eb30b9e37b435e8a450e0a388a079ceb31c8e)) (q (ReplayFast.packedGroup 6 0x36e63558db914c934b623c83c3148a0fac03d87eb00f210245a08a491a5a29a43288d8d14da37fc3f889b112d61f8436883b1076e09c479a8a4c9bff1fac04e809b0e3e1ccc3d587ad14ca1aac4064d8d8e4638d2696c07900f601f45308a5d08f20f0c52283eb01e636345368e471c6a1c7c6ff86eb09de338469682fd136a26e44c188310fbe3b8c320841c9c6b3e5c4a94d8d80f201ec03e8a5d078629145a08a4908f20fac0798883270a1ba223cc06100c61c7423c871a910f0bc44244479878629143798b4114920fac441807900f601f423c8a5c91071c7c3a487f114ca26cc32793aa88f311e472380f300be006427785e90de217c476c8fb288f303cc6c643c381e6027404d809700f6018403183c314da11e438f888314e21ae43d586f30e362d04524837304da221c11f934b0f7935be04d809700c209a413683730431221e04d809704de078c136488394c20f0c53684790e3e1f0c4cc8c0d16ae266c64587bf07d61fac500808d1382220c532864f0e7a1cfc44386bb14a236dc7ba8cf910924d4c1e483cb1aa934b669685ec99c301e402f8ce1002e0a340ad4ce180f6018446d8159051d32fe21a8490910f027404d880d0f5d220e07986af0d420874767925488f311e44ce8a7088f30fac3f883c314da1ae41f5809b012e01ec4d989b7119624c44a58e3508f229241b9826f04da083411f888714b2338465f8a5488f3232c45f8e470136025c189934108f235bc10e8a5514b209a44418f069c6b232c35c83eb14c201ec03c807d0c1e184c52c8a5d1c6a43fc189847906d240fc52a4e359c8e3ac26b7c09b012e0c4c9a08b85043a29041bb826c99c338d45208f59170932fe49886b90132025c2b684791bc216ac2d68a491482118c07a8c1906e63e4c6e58136910f1ae45308e131aa2295423c8a491832173452085f91af111e646588bf0136025c1899341043a09a413681f706ee383452043c384820fac5308a01011a27041e18a710f86266c4cc89a3134a322c6068b57129620c465f8479038a338420c841d05420bd4424884d166e221c5f68d0d0e521de44c9836924aa03dc11790a903a6372223cca710f86266460689a11a3e0fac23c8a550fe2290453083eb197e0904500808d0e6239dc52c85c71ade29447ba8cf90aae212430788350b72011c87e4e779a06298223cca7108f24e3452c44798f86266460682410b4211e452887f11adf03cc38f872914ca1ad46544ce187d618640de8ce088f329843e18999181a32fc4d08d1f133630746458557089612ac2518047106a20dc47d8d6f182611e26b7c44b14c202344e0865308524b9c6a68583054e413a1e1c7750fd639dc99f83c314820ddc2e693c30efb203c67d43c3a67e39dc52a83eb14c22804046807b00f2270403e81c50efa183c30b861914ba0f0c47089470832107415082f5166e413c32585571fb229441e293c08787298408c8e4700f2241c1e185570896128c23185c11ade04421e1c8bf10d63b6c530824114a20f0c9e0c6bd0b923064524477d94c2071412083eb011a270467c89b3136e26e476888cb129620c47608649083210742aa854f05421df49e088412506222c4c9533f9cee29545308a590c2615b499f8a411bc24e5649892bea67f39dc52a8a590ada09041f5811906ee4e542ea8a5108964f6499f53dba09e20da9ecca610c2603cc6068c750fea350c2d5871f14ca118c359869ea67f29842ab861314020234491894312fa237448192650c924cfc25584a3037a011c23488352782212439887849cef29849ec8a510aae354452c8e771482174c1bb93949cef184c1f581c518ba39164a186489aa3391c04d809700f6018403193630b8a3c1c22d801b085e16fc7228e770fb208643598d50a7b3391c1f58a6101e6027404b807b00f2017c03e85cf18e61af487f84d50fb20c4c231837714824f5452c8f0701da4f5e05b87bca7ab184c5c28df51fa14f4e0b5841896db2db417f53d19c7229229e7c0f30f794f363b886eaa7971fcc0cc85aca7930f2c9e3c6030fc523ce1e488f2888f18042238582a78b4a9c67c53c38132025c02f8141027e02cc07853c1940202344e0932585ea4c929ddc3dd08354ee62b68c32a76f2e4c3434e19813a026c3a88e18a76711b49128902a76303cc71c4f8d8e623e32310c827128218829d3c3c922d14e5e38687e105421e0285dc52f2175318663a8c0d18c14e2e1f693878e7e1fc2678c04519e13a6e2778e9a9d6303cc2f687bd064a3ac29c2c4ef1b194d9e3de9267817a3ac419588daa45f0f2420b521b864a0d628d5c5210a5e1dfa84bc3eb17093dfe27785e89d67012c0914ea785fa107a750c07b00f201f452e4e9b83a2236a74bc6f51b9139c618d8da69cb303ec0dd81209c9f06ec3224e0f886e12426b7c0b90bd9357621b84969a930a8c20b4ba786260cea0b3c3dd1dd505160ac83ac81e7391c0798a7117fe018c0a28d4914aa16540b393a1086610f45d3864d00f601e403e86750ce21c1437d8a6d14d2197433288db0166038c2de90ff1d2e08147274d49974e059c53085f90af201ec03c807d0fbe297437d85ed14d2383c7a94ba7974e29040a28a610b3229542fc80f314e2352452c856d0f8a35044cd80cf183a29242c18cf31ade29b40a28a551aba10f404e80970896383c52886670d5a) (ReplayFast.packedGroup 6 0x358c53687c50dea266c6458671118e2fb240ac09d012e018c70986b114b2205499f84d69aa322445288bff040a194404c8a75013a026c740867314da1bcc3a886ad0f5507060e08a711122294402d80f327c61f1c4cc8b571d9e0daa46dc31306d507064488a511c8e026453a80f3013a025c03d806100c61ac40e085cf09ae1354229871d11b61d6c37586a12136474c2cc48db9122294435885cf013a025c26b84531c8e03cc03d807900fa3be452e93670be1224602d8e47013229d453080f300c2018c24c889114da155c6b78a71038a36b452286b31c6a1c7446d8a690ca233d452a8d5114b203fc6dd869f0e3e1dfc4c08ed110d639ac86f811c9b7701f4247842f188316546e5859c91b703cc03d806100fa018c3ad86eb0dd21a8434f84350466426c24788db09e205646204dad94c207142ab808d1382011417e90fd049e228c62b889f1912242c471898102464194254881922c21e1c3c2816d08920aa416b91b69adf29844488a6d0f7e155c04c8a750e0a20440e287c91342268c4c1894b0efe356e6ef86489123016c04c8a750232027404d809700f601843a881c114e21f244cd899919162d5c4488a450d5e1eac6b18e8d16be356c0fb826f06fa4d2c5bd4d5b940202344e086790ce64b9c3f084490f6a19541e5836b1aaa03dc5b44b5f87921f82448c09914ea070453887c9134632244d08c57133630746458a61038a016c02292f30242048c12680a1040a29244488b5f18b239545268a6919c30c945bd4b5f94c202344e085fd0bfe209442f80d691232984500808d138203342fc90f70fbd07064058e1880b729845af8a51043a03cc6ad86a90d42118c02d86af0d562914538821f044601143e389a11346347c64484a9094e152c21f81c11b5a04820e0ca01011a270407d80f71671016e10e80f31ab61aa423186a114c22d7c528867b011a270453685571ade23844a389811b7629c436387c50482266c4d08c8b1926347c251844919c229a437a8e9723b21e1c79a829f05aa08bc449889111122dbc45a89930412070402d4ce196be0874079809914ea356c3548e4700fa018c71086f30dd21bac21a848f09e2189c67085ec9e6b19540e986729c4302645308b5f14a229b42ab8d6f128e26046dd8a71043a03cc6ad86a908c61f144d08d1f23b20b5447084a308923882718d3710e8d38863c38a750d9219ec530808d1382071417d86490c96183c8d588090e8e0f744ba8f35083136ee5368d6f13022d7c6ad8e35043a03cc35086b3148a29848098a509adf29845af8a510aae08740798d5b0d52118c3508907190a12a43e280451c6229c26adc09914ea2d7c528821d1c8e2984079807d0e3e1d443ad8a6d14d2155c32886f50efe26047688c851b76356c3e28a4514aa29c43598d510d4a35bc00d848e9b7701143288a610aae3b444358907190a356c83287c514aa10f4538936314b203fc8a3811e9b6703cc04c8a7517d229b404e80971c412d7e079809914ea0874723807b00f201f40318dbb16be233c46888b3134a1f145388e130d62296435086a50eb6118c23f8a5d1fa213cc6d94dbb813229d4079821d17d229b407f8a59090a384c35286a914e21ad438f875b0f92291453489a10dea3a5c4c18dba96bf026453a80f3043a2fa4536809d012e2d7c3da87b7234629c43e4899b1332322c63a93e51c431aa43ad8a69118e388499153e588c612142d78a58a34703cc04c8a7517d229b404e80971c261ac452c86a10d4a1d6c2318a690b5e1bd44978c8b1cd619c45f6c43d09ad2d7e079809914ea08745f48a6d0cf646cc1b48b5f07ba29548d18a7127ce1f244cd89a1133230744c18c7517da296424286a50d521ad438f875b148a29a412193998dea1e025f6c1d314c2280404689c10ada41c49818615109a11045f68203045d468e52a80f3013229d470986b114b21a84352856d0eb6118c53485af0ca223a44974b5f81e6026453a8be914da0da41ee8b5f03ee4e6453887c9133231d49f287c91336322c7238a69118e468c991539981e6026453a8be914da027404d80970b9e1ac426b86a104d210f43ad8a4514d20bf438286510ce247349cc4b5f81e6026453a8e47013a025c03d807900fa018c9f38a710b9e1ac43e984d70d421fe4229875b16bd4f9e079809914ea2fa453687c9133231d474b8a6927cb1d6c40486a90c1e118c2428fd114b13a5e3288e9697d31d445f453e381ea03fc5f18a58a7c31cfc9efc7f105a639da9eec1f71b914f664cd864f2787322c3384c3d987a0daa9e0c3131709270e00c89c2a7570064076538d9c0a1fd27b7cf6f0b054cfe26a842f08bd43f602281c505fa155c32489471292227c483898304a241943378924a1bb174c89a50a985460aa420f503f8a0613fc3254fd985420bfa7cbc61721b93cd60b88b6e9cef193c3414e358e0a29b43558e8c9bff1bec3288d6b0ce636e61d881f706a534b60f1821491071c246aa447987d6193c11389610d050f0e4d9893120e102661e18a4507d629843f5809d013601ec03c807d08f234b438286fb14da29a444187ab0f5a20343e58e470d561f3435b8a6514a2193c1138db90e7a1cfc04c89b31a0633e452e8a590c1e17a465f85b881330fac5008099012e02344e088cb1c0649541b68687063a0c7c07a8467027e206c52080fb1099))) (q (q (ReplayFast.packedGroup 6 0x29b2030c2f300c101e6102905d182a3bba030c05b013229d45f6880b14da1c145bc405f83ca085202dc05f00b61dd4408405b94e2291453687c913362944538805f00b629043e4899b01e6292437d8a69013628f438787110f1e1e64530807900c217d42fc8c4114aa29648ac406180be2924388870f0df629a4079809b147a29c43e4899b00f21e3c3cc86eb00c21f8c62c83b1149a0a34192821506b101e660e805b14822984500808d00f601e44e0807d018203a406d8a550bf24f242c28d55208a3a6c52e4a51983a322c02d8a41148a03cc02f8a6d14921bec534809b147a1e3c3cc86af0d760dc45328a5122b2193c62087e318b20ec4526935f14aa2f1422581f70b1631fe060835a988329842fa85f914aa03a42ce4a4580f601e403e90ff14da026c5248a71078e31041028a450d76294433787c9134a20c44d08d1f0e1e1c4402d8a61011a27043f18f79108a2dbc45c88371026011c63f4c4194e21f244cd8c930e1e1c4402d8a61011a270413d833906821f8c41283190bf2217c06a409d851a1baa04dca49013229d404e809b0de61bec9d287aa94931f8492c8a4d078e4ec4524405f97da205402f4c3181d20d625f6c81516f301ec03c807d277929662e88598938730746458f6e918f087478a482986e217440748f8a80b7016c40a807b00f201f4414805f11230f1c87f482980b61f8440ac09914ea1c147268a6c80c71c148f0405b80b62e1c4d0809914ea01ec03c807d0f8229c44058a6d0e0a4efc02fc0f305e61ef202dc05b14ca193c04c8a7514c2017c5368063102a202c53887c1134a20c44148a4d105b0f7c8804829813229d4031805b14ca193c02f8a6d102a202c53880f327a20f1c61b4815813229d472686728883212404bc47323e5018e04c8a7500b6017c536809714c20714079808d00f601e44e0807d00c61ef417990ff040a081c0ff83c71d4239bc2fa85fd0bfe2dbc45b881311c222fc220842124ce17b46ac860f1262296463b8a7122963b9c52842f3864a4964526406380be29b404c8a7505e61d2c079807b00c201f403186f30dd61ba440a8a49105213c400d8a39064a0a3a414c0f32709205602f8a6d013229d4726880b14e229843e089a510621c3c38881c5011a270410283c71ef21a52409c419083e0b2417f46958832107c5b782c9116e0bfa179ca6905e619fe37d8e6685e729a437d809700b629943278671087a31020e0c1c50245025e52a805f14da016c532864f013229d404b880b1c9a070435b8d528383026453a809d01361ebc3a58d06812f295453085f900be29b402d8119013229d4079808d138201f453887c11336268c60e894b1caa29a43a58da50de61c4438786e91bd6183c9e48b6f123648d424c844b197e177c6f485b914b1017e02d8a650c9e1c14338843d18ce07dc530877501e6017c4088e470f7a070452280970b2a20a204bc09b012e4e6a0e0c20505fa29241928a4d076e269a02fc05b14ca193c3828671087a298404c8a7500f601e403e805f14e2070467985f50bf2295452e859d01820bcc3138eb085e729843e089a31912266463a8b5714b203fc08e863f0c8237842d891d90cfe169a0e0c05b14ca29843e0899b1926193c382867118ce01ec03c807d21fe23f40ff8e6f0bfa070421f84408383298402d8a650f823de447e89a1172a193c3828671011a270402e88f905e607043408423089d0bce382805b14ca388c53087c11ef2270404688fd16de20dc0258d5513463224500872d0e563964424405f80b6299432787050ce2319c0fb811900f601e403e8e4705e643fc711805f148911065308a01011a27041e391b11ef22d82179c09914ea016c532864f0e0a19c421e8c6703ee298404e8097038a0bcc52282fd0882089c6d68a510d2a135c2678e0b08c61c7c343880312ce0f7441891608d2b10f402d8a650c9e027404b8b790fa2173c52c84d114aa03fc231856d240511063ba805b023229843ea87d70d86173c52a8d8b0bf20ec472f42f3813229d43278a610136025c1b982650faa1f5c10e86bd16f2294452c855708da1a1c4b28c311296356a02fc2f30136025c02f806304d24ccc35e8a51089629542cc89c301d90bce02d80f300f608fc0f0c1ed0f79070602d8a6514c21f044d08b951cee260c3278d4d0efe1e042a782c700b6299453087c11336324c06792fb1346322460e8a01011a27047118bc3040e353c220883703763aca02dc119112229440e081e114920bcc53888130d6a1f144cd8999191631d434a8815090a016c52c87b701fe4f9202dc2f314e2224452887c513322d5c02d84851046296240ac0f30d5201ec1bf8239002e07b40f18f188d2b1a543498db290270bcc53881c11122294404c8a750232027404b8d510ea21d6c5368a690f8a266c64588c717da2072179ce35038220b20f0c1c114aa2244528805b013229d407988150eb607845388e130d62296434f856d01fe0c4c1b58df527c9078604c8a75102a1d6c36481c114aa033c530889114a2016c08c87bf1aa21ad43568a4514da08143e2899b134226946458c1d1926315c409938106823834124844505421ed43db831506320bcc2c285fb03c13546079809d012e018c34f8ca908fe176c22f84d6902b070452a80cf1122294404c8a75013a025c5348651102a29c46a88a450d6a) (ReplayFast.packedGroup 6 0xad4185548b9ad62b72a44c6610cbe00f2a43cf1901de019410a54858d6a1a9aa41c0530bae04f2a40cfe30b8151fe3a783050f5551f60f681e704d151ee1948327129951e62b68ef4a51f1cec94754778ada27a2714c6130bf21f8c3e28999134630344a58e29196151d6044808700d605742769473061a1c5c16054738f461e6416054719e0e4d8c0c0851500d551be2f685e902a251b6273806aa21f0f1c47089b31a0a10645a08d3f05464d340b5910ea8d732d467d85d50d8551a62e786b71dd10e2e1c7838b06420c8c1e083bf16c1519e6b9913e9d1f1ccc747886ea8cb0bf48b05463841a0d4a80bc6a1202e1a921c1c9b3136225ac43f83830da10a261448012a8c31d9c401545f86a6517671383589a6f1fc46378d3690532ad45758a9f150e20a456d4d4985523522a2dc8d51e49516614083a69a671c7c6995457900620141728545002151561d09400a8a71d343a78010a8a3514433186651221514637486ef05ca1d348644b7381ba296202dc05b16e54d8602d9360a6d3016c9b4537380b64dca9bbc05b26ed3f2e02d8fca9fb7016c7ed4fc980b63f22009c05b0025004602d8010802b016c00a4fe380b63f8a38cc05b0e313e0602d8f80976f016c5db404f80b6013a028c05b00a12eae02d8baa80d7016c0354b7580b62dd2a27c20717860aa419c544d89061a9aa25c05b1882004400a801300821a9aa24c05b0c12181c035544781d251160bf85989bcb19446f2544385760862a20c6610cbe25daa1fc2bd06b12df602d801516f93c1602d862b0c5a3c12a1ec5150a2e1672a1dc3eb165150e62db8fbca86f2f1c5ab8d9d0f6a0daaa1ac227161d50ce1f58368a25344a43e154319c5e2e5c1b4537580b64dd2a17c2bb285b06141ec542b857e0af41ad49fd8c8645244fe54298cbe1984488542780b61ac426884cd0baa013aa12c7c528470f7c89454218b7217042e58110a193016c00a90c8a83f14fc2f98bf70bd250760bc91b0a83716f4a0cc0b30221505e1ff83a705ca20227c1c1b31f053bf677e8bf2a82b11ac2a584a8a8271eec3528a2928230ba411c540f8fea4e367028e7699671ca49c68cb2a81b181c2f8540b8dde1ba4172828ea813016c0098011002a23baa01c6e928061bb2a03c3df1cf9216e42d8862a80b016c3a58fc90dda200ca01c66528030b8c14753ff83060d527aecb95136a3d729fec46d1f463a6674c85b0a2331eec0d89118a7f714ec21a84f089d7006c2758290a7f31acc3504bd58d6a2f529fbc32d065624829fac767101146c60d491b0a7e7186459b53f183664fa249cc44b094518163288d6b0df6395439d86731b6e05c4152882516de24e459b86190c094fbe0a883aca7db12042dc53eb8e662ada723c6bb1c8d4fa60d585eca7cf089c1158208a7cb154c22484a29327355442088491116264c92d5129934a20c44cc8b57133623541db831b18b249648b58fe907120e1c28181650dee355496381d922514f8e3ab8800a7a3087473b53cf821e01fa9dfcedb1bd14ec60d780bea60f17e43098def0ada26cc4db8edb1262252c6f4883d0b561f7c3f19307089a05b4239871113f94e9602d8261009d4e6e2999102a70b0fd418d836ea6f701d4554537986ba2ae29b8c2ad06114d6e2b6935b155d4d9e4e18944a6b7189c558534b8b9232fa9a3c23304d54cfe2258ccaa677027c5b453379aaa229c13b533388da4c563998ccaa6131ccc23c52ff89de123a97dc46d19954bce2b68d38a4cf0c6c55452358a1213ca8fdcacd1526018c56451df840a2a4a8e8caa9076e4cda8dfc1af080546ee2f985e902f2056a8dcc0650c1946d63828acca36302e40ad4e5980b6201472c8800a34729e44168aa8a28f1c14584400b80b6004400550f7840a38b286fc64f0ce1426e6808b0ea0cf2ae499d8ab4a06f41a45814b638ade07fc5b15013850e0e9a7e6cfc70be617a40bc850f0c193f1e29985050acd3dbe1eb85f30bd205e4289860c9dcf04342de4ecf819e4b92759c18107b53ac6317876110013a86175876c9d37134c26a850d08bd3a3667a8b1a9cd70b741364e59835e2eaa726cafd23be2a62723c04d04d938d61748c4180b63102710c6fb0e0a2bec3a58afc9c3341a43ef4c69863631a26e8c6f523a136063648d808dff1bfc6e8476b80b605d403547698ed202243b54e138f6a4d1a706c02525fd382e01c91fa93f310cc4fc4a118f7628426efc9eb206d372e328937a9b7715147e34d998cae36626d9c75526b536b604a91b49b4b19847e64d8b8cca4de26c2c75b26110a7621291be83bf0a740ef4d6f85c2426a65fc53b197d358e0f293149ab702e48dd4d598cba46e26a9c4d30a6a135a6a8c05b0026004400a8916921324246a7c05b0022005400989e49a0f037405f4ca180b63282620c01320cd30561fa8fe897db1edc92a4b79838a03fc64c811c96630f1c7164a7586561ef2538cd3f21fd29b60de8d8494d330746f44a658aae1c8471e8fa294a329442ce4a618fa204e252ac5b117b232c2528c34b0f7929361db89ae949310d42f44a45878e0fac5de8cf89483185c6634a018f8a266c6498ea8938303a440ac37106ad0bce2478b3081e7174c04dc3770fb1026619687bc811b0fac9a0407d83da08e203dc1e10471018693b896680b74f3c02d809914ea018438288151016)) (q (ReplayFast.packedGroup 6 0x56c655e95af96862ca2ad6d5ab0fe655144d955ab957a2a9c58f8fb723c1569e5cf801b2b4a569ca3186c308ae01acad4c20f0581569e35b87ad0a1a116aad2c7cd14415506acc8cc31df217a430793f100260ffc1ee843d2a8255ccac9c7c52ae2266462e8fb0aa83566466193f100261984ac983ff1df217a421e81f70c1e0f74aa08b2b16461fcc6628de4ab33330c9f8959900254a4e58d8aa315be2a2c9498afcab4703fc9fe55a18b66123aacfc80f0fad567680f9106ab335664acdc6652af556660428a190036005ca6b815b2ac6565e0339595aac2116aac9c32b05ce562614381f49ba30ffc200801294332864661801b07ba10f41eb845d1b1617a40d9801319420ffc6e895890d7a1adcac8c60f2b1f37c4ac1958d8fe626cc768958b9f4e19c2ac4c1b300260ffc1ee8d8b2ae6183caa0cc0f2a813746143860f06561ab435886610d6a07d40fb95890fe626cc64287c1164e2a946e88b22ab132c94a848b2aab0f4bacac2ce051d7d546ea8d8b1aab072a9c58f8b2516523ec41138951178e2daaac0c7c3159d55fe3f987f12a461ca4a92557da20a29daabdc2eb05c61baaabcc8d519bd286600d845f07ae019c50c557795a255d69208b28aae7551c595557192a22e1c60689a10fe655be3e18b2aaadb0c6c8b34a19943255ae0d981ab0bdd286600b8a18aad301d4ab3cad1159255961ae8accaac705d40ad489596022c7c44a8ae2aac313142cc555f862a337aaaecb21159a2a8c37d8079877a01e2aadcfa312bb257478d5559956a2abc55b8fa3155507860f086a89987330caabc089010e100a078c13d027e05ec07855558cae1a0aaa9cb0f15922ad48918a86aaa32b3455c8b1320922a2aaa7caef0ada2bf2aa6caed0cae2baaa82c5f92a0950d6a1a8a9caa732b0c2b68ac0a8eb131425885b8998751d400d8cc30d6e116c2839538aa972b8c5538b2516022c7c547846d1b02089c07f943712a15516768953f9be254ee33a8d81156e08145504cc3aa7651d41ee843d2a7e5514307853d1b16550c66186af181e551a661d53b2a8a14f46c594752a7e189429b8545198555263e08d871645330e044801b087a54d4034845b098a1ab46615545a8ea54eca9f801b0bd2137c276853f0a66116c26286ad0036116c21e93ed19870f742cc880d0f5a0bbcaa195472a8a551c3e1899b190a322c66180251b02299c517910f156d551607495450f91551e5918b1d25d633146c055459332269460688312a8a4baca9287f2aa8b2c448b08a88aa872cacaa0c7c1173a3ec2661cdf119863004870d0e1164554fe9098151010e006c3158b4709be14ec22d84c509921aec2dc806b0396166471393892222083c9bb553d96562bcca898b16aa770f5ca9ccb472a1d330e66187f0aa6f08146005535861220343d6553396562a9c7db924d157954c61138e8ea8c70dcca3151879be23e9c98a9529230e54be4d9952d9da219c2a95c37306a554a658b8ae3164a2c7c7d891cd1e354c567d38b2916362c8457e951d2629549e1ae9525961e184c57c552396522bf43098b12aa430c34160551f96522c6c7478b20aa3b2c6c2368adeaa37374458c5519847a07d2a8bd51716015456a8a8b26aa2f2c5c96c8af2aa2b2c8c57893a91629544e2fc8c32a8eb51d4a87551195fe184c58a550f811254360438408aa170d4c1ac837101dd54263288c00aa0f2c449918b14aa0b30cc69d8b22a9ef2bf440e8afaa8eb18aca7b832b002e484c1d0839502a217a43de84df0a7e07a49d088010d7a51d2a81c3d70bd15406a32883112b553fe57e93a915f553f65598ab9156e4ea455654fb86264412a7cc7c3134a20c4a5954f7902218ac2f4853f100153d6a7794f39f4e2d02a78c8c913361f0454693c115fd53be55d8ab926462ada986d30d0e521c8c6ac8916a9db0c9488845538f021dfc3f087df0aa605c4150908aa9d72e4c1b354e9a94a3544008905516fa007c01d80310f8226844cc8b95181a1f7c3f18c6f1eea4f8438782a916e1539e03584e71f91539619286eb0e263e049f7d37527dd538e1738408a9c306a405c8116a9bf182478354dd8ca2459a5a9c20504990fce5a98e7687e30fc41f98b36a9b706ec322819b0241536611287370d05529600994a4a17f1c146e44b63978a42fc2c58b630b05535e9098ef90be15356a3d8358a34346842ce54d38e9a1d3c00554d19bd22bd29a3c20d268d533e0608140a99b1eec1ab4f6b85fa3daaa65c5c727054ace0e181c52565532607492b69ed73dac49254c78d8e1a9aa42c485290953161eb84d0a6bb1ab49ae54c3821602faa60c6f71681473e74086f5239d52fe1de8f68a7db170c9f654bd838a0f1c5a18812a97707fc5b454b98b3628240765481802a121ca40544d8eca513295ac751256952de27786e8a96b122c02054b3878e1062a53c1c5162d528ea5194a6a96338d435254af8cc21aa43a98755002552b647f8840a957122c35454a985ba1eb2a53c1b30a8a0baca52c011002a2532a51c54503660bac00950b3837e42caa50c75f0eba002aa4fc7530eaa002a15cc7af0f4e0ae4184549d91162102a4dc4ef281552661db8f68a92f122c24680110081525600a80110026263aa49d44b1a9e1a3c2e0549190222012841cc59071217d4841455d894e1574255548f87620d6aa46c26d04d6) (q (ReplayFast.packedGroup 6 0x528e60785f2a623006460785f303661ff43ff86270c56328400a86a905ba37c43d68fa72b794c3e2b6956c981f05e40d5815a94334dd41ac49eda61e55ac9f889ed2c1a582cb0494c714320f7498884530106253460786b70d6200741ae8d50981f2534041860f181d4c469f896090c1e0f748ad96130be21c7c2a294a307420054377893529e2193432e8d510fee26cc7018ce726325252987d56b27e227b4b06960b2c12531c50c843d0ffa1ffc313862b1666584caee8ca12b2a456c6c284c51aa2193c82a83dd261e25dc35b86bd003a244438280630ce243fc4ad938310624c42987c3dd261d582eb06956b27e227b4a638a1901120bac1ff960b2c26456c26284b116e61664a0c8bd10c755836ab593f113da531c50c83dd087a3dfc5c4946f0bda17a40408083050a0e548ad84c50982585c4a696190dd6193432e8d5106ba007435b8b7d261e2ffcb065619929a020404183dd0e3e58546088b7cac2f2864a6389ed17123dfc040808327e217b41ca8041007a13142dd839f28de0a14032803f005217a41ee843d1b0a354432787bd0dc22004b06895b170e20c44d087c512ee342c35e87cd141a244482a81cb27124c42b06d1d70cea1c140fb9473003955ae4f694c714320f741eb956b275a17a4b0596130ffe151400a860f08ba020cb0696158d6e1ac43b856138dda0e842f8560b85d62ccc04054f18022582a7cecf9d0021303e6078b7c93db4fc44f68402a61f005482a801118021f044cd89a5191620c43388705003a1eb435d82ef1222081487f9383261d45662f485ed22b656fcab049ed9432531c4f6843d05d655ecb088b3322b219342738081098a12c42cc80b317a253c2afacb2b2b4f569c58e54f181c62dcc16e82e307ba57d40fb82170d7a300455d8675191653c24f6c3d72ad658444f685e91b7615149da8069280527b61eb89ecac230bac7f39402ac172534307960aac1f3814975560d92ee303c4a6560b8fe62fbc4bb5609802214f49d6560797125816af385e89c570ca4715511b95ba2a8458c8afb22362a22b01c7e30bf22bb47b48aeeac0317042dc85cd1ab557ee3e195faabf3266460687f32bf157fe5928af316524ea458b55fd8ede353a85ad0b5157952fe5678b23164e52fc55d55fb959e2cac0018abaabf32b445928b29297e2af299ad335153157de5678abb062a0e22afac0e301c20f54160806aa23711b488d55f396562c8c5708aff163a4bac23695f19c0a366266bccd7138d57be56586f7159957ae59286f7165157a6a9c8ac31bc229ea7fac6571fea4baaab8c07515a1312e6258d3ca9eb183caf454c7a9ea531c50c94d702b2579c1ca839f27e210f4af59571081157b640687ad0d7d57ae2f483dd07fe2d1c00a8985127e194437d867112b62e1c41889a1168243fc3de86670f823c1490486ab0d664d0c00e9465219157a621e9548abcf3be42188082aa5354a459455e5a7061664a0c80e3296a16faaf1d1df1551578658b8ae3151e2ca45538fb10aae32366469064aba357442f753eba7d62ad2999cb2315c22bfc58e86fb2665531ea638404abbf038c04055dd8962563aaedc7231e2d5766566925715715746adf8598ab3b1664adf94d6ab2f56747d2558f885e123aaaed5950f5a1f2c40654c7a9ea2864a6b81ab2b7e563c307862b0ffe1ff43138ca12b2a531c00a80112b2e056aa63c1ab2b7e0f7421e82dd0f5a531c217845308661aa4a77d4ef1f4e37c43388951178e56cc92c8f1715862b247d18abea9df3e9c92c8acca98f10f404080bd298e16646e284c50ba61f4435989c929de55747d395d115260f1c8e254ef95722aac5488ab321fa29e2a63c0bd087a53bc61085991b8a1a3c26285dd298e572e22d95412b8d53bea7795cb2ba33e9c92b55cb95962b3c9918accab8f0dc41aa5595898214342b2558fa9ea535c0d595bf0bd2141c2189594aa071e8c35d821707aa0b02a7ad5c707ae55ac6618a1907ba10f4ae595d129ea540c307958f002a10cc2a2958d2baf1acc948558f8c1e10f4ac7845ca9eb2864a7a95c72ba20f5c35b845d086617c4aeac39f0f79574e18487acaba3572c1ee843d2a06183caa455cf8f8257365ce8d80ab970f5cab5843d168e0054008845d127e1bec7d58951170e2f1c4d087c116fa1adc35886bd003a43246a895c9844e2daaae3d4f507ae28642f88159073e55c6ab88080ab8b232c4b1557188661ef2aa4d5711f621fcc4d98c852a9153d6a7a83d72ad6102c1eb8b4713db17c400a801113da117aae1caf3165256d667a8b16a9eb0f5c50c85e92b6a53d2ac7c6b10d7a563aae0c56d230556fe05a9562a9eb0f5c2f885e9080a0214acd82e705d6189ca7a86b12b7d236646c87b8ab7f37c421e8fa71b8a56f42198080ab7b1ef4addc31122ce4964a9c54f5887a53d4adccdf12b6f5454ac5c7c11336322cac554f5810a566c661843d0d521ad43dd865f276a02040349541016a08541ac94f4ab6b0b7417595990f5a1ff4202558d9be25634ad655b39f4e1f82ad6caf31f6e368c58b55a786ba2c9aacdc45d08c200644f6559989821434230554180ce01a41ec4cc3896210bc22e4a1999864fc4009959b2b32330c50c93f100260ffca6b83951df217a4307815106560b7417182eb07ba10f4aa08b9f2b4e54be6f895ad0d723e9cad8952f0fe5) (ReplayFast.packedGroup 6 0x36045c389a126374964ac0531187220a4c8ad845b08ba019c289940d24e237140ad4691959e2afc5618ac908da3012149c6ad0ea2456c22d845d100620240338069281a1e8c316862b02b63abc00b801105260bb434887bc9f370814a844e758fc6395478b49eda3462aca205c40b0e521c8c58c440b96361ccc5904391881639d498889ed0bea48a4205931b1cea10cc4f68f9b28924c44b06842f0862540420486b905ba1ef4b2e8390aa030ffcad39659175214e400a4f9b881639d4988931b13da144c23086b72ce139d6b3989ed0a264c6cb37840b0bea10f48c8845f08b618242c994490992130435e86b1050a3e6cb2387bb0cca54042f28e74aa031bb417596150a8a33440414f9b87ba0ffc2008f8f03963e6c6a8801120aa002c864801d263e1c1432786712a024d0ab31d1c32cc616fab39c9ed0a264c6cb3796718bea48a2b2ec3252cb959be35b845a8ff759643fd8546ab7b0b8c16e82c0a637102c98d95bd262310cc21886ef2af62ccc1d085f303664c42b36cc2b2cda2bbc40e8aecacdb30aca7b93b91646207459355bd88164c6cb068433086210f4ade9648acd7395459055bdab7a59661ff862b0029595e14286eeac9357542f955a787fe100400a862b0eae151a98dc9ed2c924c6c28996572cd200bc205843d2322116c35a94490bea48a4b23864d2cb20f74b35956f0f86569ab35c99b1332322c606957f1cc7398c5945659a89259641758fe70bc216e2b34c6bb08b5599e39186f71c81599657d86131621541ea83899b0c26322ca7b56638c4a002ab06c1b32c1959863de832d06563efab2bc9ed08164c6c2fa96570d8248a432e92f708121ef4196832b00fd597e58c94fb1541596e6008976acaf27b4289845b0d5a130498d96492892164c205843d101a52a4b2b8409035e055c0d9960d2c321ef4b2d965d8656085ab0cc7bb0cca5862b2dc2850f7a1bac3c88390acb310240d781b30b75595ea24832526ea28640fb82af041e0eb40ac8977122e59563278c00ac6b2c8c69d8b26a9f3189cb258bab10014c6e4f696490816182420081cb07fe51242c9802f0a2617d41ee843d2322116c26484c12c964c6c15d82af2caa58d4b2b820b04ba48a40a08f8f2686004482a90ff038a53e44bb5657acae29d410b5635855e0aec19282112c69595635d9655064a58d61aa83ad06fe538498f531b88020ffc1ee8a192c6a5954b2b86b524520a147cd823f1f1e00440058139263625da7c7c62b0ec23e3a98dc7bb0c9a0df43e2826513364c6c64583ad02b2398c50656578f761b045bd9228acab1ab435d9651050a3e6c3a586ed09da594e00890ff1aa24324a7d8976ac6b10041ff83dd2ca648a41428f9b0dd61d840089055001643fc4bb83c7027258d2b29c6ad0d765944142874b0dd55946b26964f9a7e2aeab26c7c11336322ca9f564b8c4e16e250cc3251431592668889ecac8f55ec14286eb0dde13b43b85645835e002ab21c5f52c8334fcb16439d96462c9ca608aba87230e741c882c0ac7f178437485450ee100be2c6802eac7b0914561563b8bc21ffc3745639959e58de7298abaac6b49249a15633a7722632b17d62b0c19528e00c84ef294553fea7f8af6aafb3164abe55efac5e57bc3ef5631864e0ca47df562f9ca658b655c8d3b156d24ae5678abb077a2bc45678a8d1576033c18a892aac57060c0c28358ac532b0c07f8a7aaab3556455c562785d620028a8cad922a22c3ab10ceaf0be555f656095391865531e0fa8080a623151400a440ba62227b420585e12c22531aab5d5e31801531e0d984028817102c2024f9b8506004c3328f9a881727b498894c72ad6114c2c984c9098a102cabe96210d7a1ac4b1382eb0ff6100c8df87d7034a06ac09c83790be633543708c2100fd589ea2486090bea41cc40087cd2c4e01fc4e691d11ca647eab13c1cb08060504abd9611010204543dd85e5017d58862fa83dd102220041758403237e06940d581390be61b84b1096259842588e66a807eac4331645638a7b159e2aa41e39248ac3302fc03f557d93da4c44a6384c10992131420585130bea10f43a58b3308be164ca2490730e962ea435686bb07ba586420191bf034a06ac09c837f00fe02fc4e6831122be2384aa995950f8655f44cc8b57170a4cd2b0cc74b05c60b74abd87ad0c9a1eec33295030fc60ec41ac81f70cea2e1c4d087c32b2b3164567515f919632143e18acf154a457c58e54c78a26531a205c9ed0a26464420586272b29102e98889ed2c3206cc2f09611081558664f6851323225656aca84c50b715656289846122b618242c69594a9530baca5454c7a2b6531c22d5311a6221012acac5bb236217ca988c9ed0a2617d421e931103661ff43ff862b2b2a5884b0c80150022004c22d86b7244d588631587ff0ffa06ccb0c961f9e0a587600a8013002224fcb0dc6fb17fe3ea2b0cc2dd0f5a48a2b0bc64d0d5237c2988c9ed2622006421894a2a62358344f6851308b64c44201529183c24a42b06c08703563be42f9531193da4c443048089010a0bac77c85f302b620046e286b10d5a2042b05ccf3164d30ae4ac8b8718562684ab6c7c115e237a457f531193da144c23093b51a22566466183d7087a4c44ab685f52b7a1adc914551baa362a7aadec60f07ba5522ab6c9ed2ad70f5c68894c78032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dbc22b84c5125617d42c994492d5e49bc1938329244d5ace10581f4ad63072c98f492b8bd213b42cc9159125602143b8526f842249bab57ccf32d5b2b34b55ce5315715aa63b1827f0dd55a960aa807ead0f0a4c1c89490abf71ad47c8865d2d0e456c22d967d0dd25034033875f035a5672a50ccc505260e4421e86c70d8212c4a5085f52bf65a26b528f40abf71b0432e95fb2d46308491354a1998a0a4c36386c1098a12c4b4394a1072210f4b4496a52bf63e4431d865d2c495a9632e8f91184e18b43fc8d850dd60b846a75689998a17b414986c70d821314b438457087a16648ac892b016a01fc3ad8cd52bf757ec03a899b236a578c6458678a94319747c885b917c618a400594a10dd61aa413f8d6ead0f19747c88d1108be0f5c03486ef21860a24a0556839596495c55b56738ece08d4354550790125a842f455059f4e10f4a8a87c11336322c3388fa90f662c8457695051621331614983912a0e59c4b44843d2d0659cca6b96770c1e06b4262859108b6019c7578cc52a8557e61088352998b3314b5287c113365a1cafc56a7a4ae2acab52d5412d2f0d5412e8358ad075a2421e845d07ae1ad4b4185e8ad172bbc1ae8aeaad1359c4b44843d2ce65a6426296792d1a1afab44cfa7087a117435a8df11a965452a83c293087a1b1c26284b12d2e5a2cb3b85f52c165a14a8385b90c1e5a22a83d60b2a0e5a12b51c327173d59deb3994d72cee1662b50c53f1df15a761588358aa0f5a243e195072a455a2e21e8d1107ae5a2c2f4569785261b1c26283912d2e59c4b4cd67329ae166431695bead2f1b0421e8d1107ae17a4b3c968d8ece59564088802aabb41441c35503877a0e32713c5bf01663efa348c66505121baa149c691052610f471385131a22164ca24845b2cd21304356955d2a061c7cb4686e12c4a5952b46d68d00fe05542f9860f03625aa419480bead1b199414186eeaa075574406967f0f5a0ab415a82b70dd61eecb0c835901ea01d4a818aceaabb2034aae874f28a61d34009894d11de25dc4c296a5076e0f949a9555d8f5a0ab415a8303056e1bac37687bb09da5a5a713c6910526389cb3486bb00ce01a4283845d2cfa17c4b4f90c31f66005ca2986ed051e166404483052ab920ae86184e7010a59fc2f681b1017e20aca9a567f82960554415806a9c4f1a44149969109921314b3f968d0e3e430c1eb86e10b32389cb4c860f2c4a5aa2b4cc5ed02ea02d48d881a1027e5894076568dacfe0a4cb4886ad09821314348968d08ae5a9c2cc568d810a117c0349534acff0a4cb4886ad2cfe1c7c3a794530e9a43246a88b7d044e0fcab3fc2932d221ab434884b1098a0e44b3f84570b324564b4f860f09da5a84b5186650dce5a64ab5823b00d60c0c176567f887a117c1eb80670bd217c43748fb30c1e050c75791b10c9a199404f85bf2d3a5a349338cf9136626c443f967f2a715aa603a8acf19222b42b53c43d1256183cb50965580ea2b3caf1965515912e765ce8bf2ad4b1d3ca2994a5281240445be56a38dd65a8414496a304fe55aab51c06b051e038404056a181d6038c0359073129a23bc8088976ad3f17a4b3b85f0ad23456c36287491bf91a4614986910a26464422d84c11f1e1d2c68894492cd2164cb48862d13aa17843dd86ed1fce0abc158969786b255aab48c391259555ae00890c928122df480590feaa07499c3e1899b1332322c5ab8da72bc62fcc564492b8bda45643b580b5105741cc03f46918d22131435d839105265a443a5880310561eec1888a3d0dd60f5c0f88599016e43b2415c39105264b2c316874b10061a4435d9691098a12c4b2584c90f7a19343329699241e20ac1bd93891256115c2cc806b2b7e540c37385f0925710f41eb86ed0be209c40a1956b162a2bc42fc892aaad71f144cd88d524ce5a5cab5482bad3a16649c180e3123e26144778977038a0edc415569d88be0f5c03495410be20854b4dd5bf06b15a66033845f0b3203ac070926721db245c48888ef12ee0f7c882469187220a4cb48874b087a456c22d845d2cfa1b1437486ed0be249c4033860f0c4e19343dd827102863eccadf809f0b321774aa095c724ce1a444fb8a3714de2b3c5708b15163a2bfc23683df2d2e3bd446b85731196241c8768e7c8d231f044cd89a1133232146458c9311aa347c63a90d524ce1a44b4bc3df071d1a4693389d314262afc5618ac715522b24348944f22965a56115969396d245b2933c31324cd5a46356865d184e456c51e568f95f62c44b3d8cb0ad1b29cc4fd8a3b15a22cac58f8aa715e60c6c11387c7133626844cc8c8b11d22e545ab86750ade392473b836703f6205c29683f0acef06b4adf4293852659dc21e968b8c1e550cb448cc5959e2c8c37d8fa5198a3ea2b41c60f2a8655ceab987c3133626646458c0d2d061fcab44c7c113365524b43cc8b2d070fd4b4141a3828227340d1813cad0b395459256839b0e2b2ab40cacb2bc6194433a567f91aa0edc792567da2b6116c28985e8acf70f945655573959e0fd4ab9531186fe0d52149d311098a0e4414956798c5618b4b0f559d8022056a149c2932cee18b4b3c96752b3959e621e9500acef3dbcb3996758bea39d2b39c5e922b2021c77c55818cce07cc00981ef0eb2200c3d182ecaa03540478b950995da33fc58855018df6) (ReplayFast.packedGroup 6 0x22468a5527aece58f4b478cf90e665492495c2932d6e305c495915b08b6019c03485132ee9461ea9493152a4e461abbad7710b8a17a42f890c31c6e3ecc31d801728ae3712bb9c28f0dd95dc6b4f8598aedf0204041807f1cc524ae14986bd182e55a4495976d8bea5da2bb5c72908f15da6679972a92571314b5b859912565d52bb3c9b313723b444188d812e4d24aeb5b8457098a1664075806b01c612c460b892b2ece33547135767974a38dc839407995a22ca4553807915795d3e553974f15795d9666a894caec726cc67c56b78526117435886b7098a117c0338cc307ae344460b85e90be25adc6e28fb2ab6b56d4579576195a22c7c5948ffb154d5d7e9538d0caebb36f45485755ad3e535c77c974b810e56fa8eecb191ff62a8271dcb8d25a638ea8edcad1163e47745944c1785260e4460b86b122b6116c22e80670a265d04b4f87bd0b321a348ed4c1787220a4cba58c172ea95d6e8fd8aa880f31c1403c5755a2b6116cb3e80670a265034316862b2d3e3eccace85991b8a1d8c8edc7cb1005305e14983912e965d548ed8c172eb317d4b9957579cde2aa267eca9f13b22ad260bc6bd098a5d548ed843d0b32030460b95e315922b345548c67078e33f260bcc17163627c455a4c17aeae2a8c60b8ab8aeaf27c48e857558d6e59bc40592cb22b6019ca0688030c5a18ac3ac959ca3b7476c8ad845b0d86019c289954106e65d04b4f8354a3b71af421e97551dc2476abaaca9315922b348da864f0ce2322c4bf89530e3e1c844018acb0f9a33544e688eea3b71af426296770b32335407191db1221568e55f8ac92b462b32949d2931571568e5618a7b2b462b2aba9cb572e6d5d36ba38b12a3b700748ed8916ae970a4c688845f08ba0f5c35b86bd2e9a5d2cb99575199e62bbaba6d70d2e965d345758aef152e2ab4ba7c70525e15d36ba285f92e99305e3278205182e2762ba6c9f115655d2eaa080672e8201a43de969f06b207a49854c1f957e2b1c5648ac1159a307c5615749998a2baaba3d1db15395d162fc8b12ae870d641a9837501dd5d062f890c31d5d5cfe575973dae6e2a5ab9dcd3b127d5ce68609356ae6f089c78a50ed865243b2b9ad64b1e62150c24857338fc65cc61db83c7155136ae18d8daaae5f3b84567572d8fc61f7c78b86f72e57316456656df80fe5b7ab94c71f16895576aae8fa4ae4f2b2c588910715115c961f28abeae47266c4cc8c1d181a1fbcb90873315f22bac96c8b0eae432bec58892d915d959ee3f9967b0e665c22b8fc54109215bd6b7a8b2aae033e94b808acaae3b0ec4b8dc0c106b15bd653996f4ae331bdcb8bcb4115515c562058c9080072b340018ab8ae272b2c0018ab6817302e401e57119216261ab87c075158d5c3656385f915815c2e84a953cae130f945645511aa222caab83cad12bd64962b82c1a90b815c0e1228ac6a12b425457956c7ad8e1fbab80cdc7159958f65a2963d158d5bfeae289b2adfb171c6ad85c0a5a713b496956fb8512531ab7cc28903e94b4627692d0adef2b1c3098ac2adeb27ec56894251651531e3758e35298e1dc25bbcb7725b15bce2f685f10c563be2b78c38d070e06560ca8146addf0f7caaf56ed9736128c1b380a108d6119c5c956eb80a20df41324fd59faa2bea151c78505461dfa814ca7f20522a5a753cea7153d5ba61c68389059e09e2b73c14b00d5307e2ab846d25b2307c25156e595865b3c72952718c5a021c93885ed0a0e3be43a5967eadc75aa403556df96fa004ca04801d003e5b7ab70cbe5139d5b7e01d9424adbb0dec09b50ed86220dec19390ecadb711b46ce533595860f7c99a56d9876e3fec00e551396fa004c82a951313195b5e032814f01020a3ab6acffd14bd5b4e5678aa5163a476c59356d196262b1c52f89e728495b3e57b85f915c95b3677c96a10c56201aa4ed49d04115b2e695816f18655b2618d88e8ad0f353c6d289e4abf708b40818e0aa9431994976c0b3007949be1bf89c8998b17e45874b8d8dd20b943774293998a0a4c21e94a12bf65a1c307926f2bea1f044cd899925da322c6068b8d2d8f5b143948fa515995b167d28ac8a5db266c4cc8c8b181a1fbc5c64e6380224bb25c6cb8d1cc54bb66a8801325da5292b5bcd1108be0f5c03380690be2430c8d88fb3002e16fc71b863b28af1bb4044828ea4df3314a5095fb05261afc26284b12d0e18b42608f8f072210f4a2b96c524de1eecb5b94492d525ae65ff8edead6f10f41498cc5294257ec35f84c52d0e12c42608f8f0722515cb6284570c5a1664b5b96b8ad8b18b45678f05164e582c3b187050bea1a442cc897701c65aee92b8abaa4df0a4c66294a12bf61afc1c884c52d0e12c42608f8f28ae115c316926f2d765b0e2fa96aead831d8c7f356bb85263314a5095fb0d7e131425884c11f1e5a1c316839128ae115c937843d0b325ae606096b900d65aec61756bf846207d2b5dc391087a322c6498edf0ec60c0413f96a905da094c160926707625aecb5ec70523ad5aee19d8ab89dbf004476f56b981c21f044cd8c8b1dbe1d8c3488080a4df10f4b5b85f50b2649bca2456b78b32038c075806b0f82266c6458edf0ec65ad683980809dbf35440098edf0039515e3168d1108be0f5c03385f11f6656743b186ed1022515ab43c293198a5284afd96870d7e)) (q (ReplayFast.packedGroup 6 0x544adb50198ada4062adbc32b087a56cc1d883a705020a1c035801308ae56dabd1c40b0fdd5df6bbe807907fa0f5c1c897a32de60544195843d2cf21d6414383a707b60c0c17681ef0f795e8e1c89506aefb01e41fe839106565bcc0ab95b90c565df400957a19ad62c8aadcc32b2f2e0a04adc43fd87f601e4b03860f20b24eb44bb8917127e0ff403c960720b24eb4040843d2cf15e7e0a883daaf2f17a42f685072d230544035502f881634321fed02f12990fee03c839107f63e4497b905f07fa0cac1468013230b055c1d7505f8d5a1abcb4843fd87f65e1403c865d20be1ad48ad967d275a1ba430783fca0bf0fecbc280790cba0f5c21e905f0c1e02648c2505f9712417abc2cf9107225a243ad84b11e62123a8d3c60f2c1243fca5293c5219146164bb801d129a4c346484f9ba75a1ba41fed78512ed0fee03c91850d5a59f48ad90c307ae1abc9d697971f36116c034821b06565e4c312851b03a2183c27a843d2a8655248d38ab714ce28bc4f7979d07fa0fec1e783cd16e1469eb0d89f7146e29bc57f8abb06260ff41fd86fb0ca2459c59b8575234d5e765918ab72d7a2a827cdc43d1f355e5e356915b275a10f45a387510c4e5774b3c8da50101461603c839129ae055c0ac97972f324612bcdc5410a8a1aa2bccc66114e9461621e96070c1e4612bcbc43d2a0e189c31595dd2f12198400987672d0d5e561959792ab6f1894adb57938cc2562411b8012a30b007449f918512995e4614081f4af1f0cacb2d578d8d6211727cdc977124224447cd893eaf17094c176578992ee0074991893eaf0f2aec5d68b22ad7b081461b56b7803a244449f871f239d417e4bb8921003a24443e0870520be266ab2dc081010601fcafe53b3ae8a2bba938c96b0da13d0ea608b1a998707145434933851a0eba1ebc07907220c941eb89330a26164ca2493751e862862499c3d700f20c941c8843d198624cc26285910b8a1f2c3e8915b08b659f41ab87bd275a430c03481e9042a24d40408083131e2e9435986b91aa2200c00e846d0e3e1c14665493380f20f5c6618325087a16649c180e312661ac435586b30f7a2e7c00e89110cba24d44c2891f0e0a155c6468faa92670f5c2cc80e3270601e4661839124e2456c22d967d281a24ccb2d93b31749596e31284911ab616fa9d9ccc3087a01e41eb938307221664938967d0c1e456c4998d8b2cb61ae4192954b1c7207cc1d383b12ee635ac88dca67145e2b7458c89ef15122a849d9911aacb71b0c1b9959e9267183c861859901c64e0c19297350c561ef4326965b126a245c48f898f0cce11b47e8892f1266322c5ca96bd1b3a007435c9450acb70c946c581f32b0256e2938c0eb064a115c9ba806b074e1ef414082850ccd330e03c83d7064a0e4421e8cc3098a16448ad845b2cfa50349d680690a1a596c5bd927101020a441d383b11fa5596e30783250d8a5e1c6f896b703ee0834b2d56b78d8a183c1ab881504c6177431395ed2a861c7c64896b6af0f0c946c58977008200f448b864f180207dc1ac8815073617743768bf72f0b1c7caf2cc911299564e1f59592ab9f21c44ad4cc387ae1664075839100f2330c07195cf2cfa456c861843d24e225dc02080810106579431d96892c395e0eaa183eb2a91573e192843d08ae4dd403583a718da0a04142827d02ae25dc041961c99870f5c2cc80e301d64e0c03c8391087a573c2838457218617a43078cc312ee247c76b95299f7e2e9276bc9170106020449a97351dae5252661c07907ae10f41c893830b3203ac07195cf0a0e17a4307845700a21b1486197831986362c5a386252a8637eca9455cf864a4dd403583a705020a14ae78976af070c9421e86bf08ae5ddc9ba945900d55e0637b91d89daf03fc7914cc3864a0834009828704620c141d3834d04c90f5e68883d7098a11723b9c30b04c90f5e03c839107ae4eb421e845f08ba330c03387730d6e1ac4bc0976f2c963b5abc0cd8b2a260c941d381e52e855dfe2fc8aec9daf263448b801d130a263c32787051dae4b62bbec2872b730e9ca89c3b12b651dce22e807907ae4eb43b986ad24e2544aadbd5152b6e1f04328959993363074b905513931a007467a8984a4e30c945cf477388be13d403c959908ba0e441eb93ad064a10f4adc86bb2a26362c93887730bd2430c3128013050e0e9cbbdc3b12a1335aca844773887a4eb422f84f52a2601a46c587730bd218ec2a280892a691dce04380850ee654d2938c39100f20f5c21e93ad08be13d422e95b90d76544c6c58b4724e2560471c57798cea30046158af10bf22c52a89c977131a244448b8081006200ec041807f130a193c3e085f92a26266c600856f0ae23074706858b02da1f8aadcc07907ae4eb421e97771b1656e2bbbc9770102020c03f96b8ab9f573c49f5775a7c22dc2bb9caf915324c2457d576795d62a5c9848aecad6f0facaa355f396362bac58c8cc51a755626ac48012aa530facaf9492b8e96539a149c6e9171a1dc203ccc1705265adc49586ab0d6654a421e807900ea000c54991b515520f1c1f591c4ae2701d4b89800315262aa439191ceaa531ac48ad845b00ce144cba086b32ee216443e88b9f139124ae14996b7182e24ac35b966f22b6019c03485132ee217142f485f121863ecc31d80171b8a02243a697729a2b) (ReplayFast.packedGroup 6 0x2bcc87c8b16aa0b2b3c57890f916295146b3d87eea5df2ab41028a969f9f0b6c35449579f9e2b72228c213086210cc28390c3085e255c315801508a2541422986bf258b59cc3634451842610c42f881510866141c4ab8627218618ac00a842f072210f43ac84510d5a1abc35482e1258a1ef4188832525de2c8c5708af1154a2aec32883c71c014bbe3e0961b2b314b163578c4d086217c40a8843308aa01ac9629013a02651ca228c60f086610f46f892ef2ef207dca28845128b25ebaa98cd5f162951663e095cd16a95146035827d06064b1416052ef8eb210cc22984550d8a01ac1808f4d258b0e643de503ba6ea0e9a809d65d074d3e2600d82170c1e108421e806b052a0b04138827d002a146ca7a9543202627dc5378abb16462b845528b150df6194482e895112b23b444b4894b22da1b541dc8f88a0271f044cd89a1133232146458d1f181a43543f782d71b0e27bc56e8b110e8625cc8b64b5595ba2d547e7caed16322bec7cdc56d1a853d3613e978b0581255e10984310866141c307843d2f051b8e29b85450f59154e7a695932f41141e86192d3171a00521fdcab915fa2bbc9d989571515084e10983fb0aa60ec437185e90a0e59bcad94f5d96322c9456e8afb16222c842058f5d19cd2e864058f0c8dc7154c1fd83b12b660fec03c83d70426154c82c85f102a23e7cb37455387f6084c03c83d70722154cb039797065651622a9c43d20b24eb486185530c56189c371832b2026004a371c93f1242263c37194c100391b8e35b86ab101624d448b88030df611b438f8cca8aa71b8c5d09059275a10f449f801f007600744a687230dee5dbc7d586b12f1a322c49a857912fe40ec2a946e3a0b2183c3718ba186560e9c3b9c1f30f791b8e35586b9275a24fc4a689172a6224421fdc21300f20e4437183fb171217a42f6946f1742055c1cd82bb0ee6202437087bc8ee7141cb3784ed00f21dcc33297932df51dce283966f09da02043b98fcf0dd50fee1c88079279a0fec37183b11f36531c9624f9b872201e49e68f9b275a56dc7e7c65d2edd3e6e1c88079279a084c29e8eb522b61ac41cb87bc87f71b8c10980790d6e456c2f8839b0dda1d2c1fd46e3842601e41eb83911e721b8c5c485e90bda51bc490803d010201fc0148083008205441428cd90b821dcc4028985242a1f2c3e6938901da1664719cd0113191dceb0a915a8dc738cc1c880791e72084c1eb8f9b2f0a531c48b801d124200fc04080291f9e17c476c87bb074e265414286e31006018c3e687731221469e1d186ee9f9f456c35e806312213e6e719839100f23ce41098f9b275a17c4bb7865d1db33b643774f9b8bce456c1d486b1065a5dba719c39100f23ce410983fb1057202c97743fb842601e435b915b275a1ae41eb8083010259f486191a68427084c1fd8079072210f47e793cd10563e6ca28843d2b6e141c9e68e33298e5ddaa28ceb528a13e6e1fd882b072201e41098fcf279a10f47cd9451a75a5dda7cdc21307f620ac1c880791f9e4f3421e85e707520cb4bbb482b872201e41098fcf279a183c7cd882b2cd2141c9d685f112ee0e6c376871f0e965792415cf9b072201e41098fcf279a0fec1eb86c5098220aa9e6cd8b0bce24ca415c3b110563ad49d6897712425af44884eb58f76179c75a482b887a56dc28393cd2b6e179c3078be7075e0a1414586e500d606045ce882b2c113e6e7e7860f04260fec03c8391087a3ce47cd96690d76141c9d690c312ee007c01d8081122e24d404187c31342266468f8c0d18ea33e44a68627292a26142368f2322963014251854b17313ce61958f389f373f3c109807907ae0e4421e8f9b0c9a1eec1d383a91f061b9c0ac945112ee54dc4904f9b87f63f3c109807907ae0e4421e8f9b279b531c5ce4f9b8c1e10f47cd85e707520cb45ce4e33ab6e179c49992d30c1e0e5c1d78285051601ac0c08e332a925822719c977122e0074719894c872f0cb41cb808127992f9e196839712ee25345f386eaab6f17c41cd86ee92670cac4995549836202faa63c62d065a056495496089f9f084c1fd8079072210f45c485e90bda51bc28384ed02ae0a147e79669298e0e9c195897701025ae2a63c28502ae2e245d082bb2a92531c332976eaa93055c9b796b916f93f3e1eb821300f251bc14285ed02ae17a427683fb072210f43608fcf074e3364b2e879105813f3e5c48ba105762e743328fdb1f9e004a5cec9771242245c48887c3040a2e72a99c23105d90ff654f87331541084e03c97a720b2430c30795b707f65df41fe832b03a20e4421e82130d765c8c1d3828700261894aa1954926661f04a9997399be21f044cd89a11332268c6458d1f181a252c86a87ef0ce230046c082d70e221f740128a2f15f62b74b9c8b10ae4756dc109966900d20f5c03c97a720b25e7c2f85533934226646428d1f18ea1f8486a86fb0e2228bc58c89ef15f62b745888f232296350c8b680ad16d13d366b58b2484275df41eb80792f4e41642f881512186183c1fd83fd065637c41c8843d0d8a54ccbd583a71e9a084c14081f32b1201ac31284572e461f04bd7cb232f5b2c546af8af0af5710f4bd4c3b12c9a5e82bd3d5b700f20ff419583d7072259f4bcb86bb05020e9cbd2c3b12b7335acbce55b787f61afc03c83fd072256e482c85f12186))) (q (q (ReplayFast.packedGroup 6 0x6c2198453002a1ef436196c1065e0dcc10894f506b554068f18325279a0cb43dd96572a02114c35e93f72a4f244400e8063122d540622d801504fa0eaca7ac3b11f133e9c3f44cdb998600bc109860f0a26345466d845f276a11843588e372c7e585266dcd150426144c8c88cc3005e512466d801b08663e24a7a91872bad53d6109944919b6330c2fa8b67050a5da27c4c2132892336c2298cc30bea38dc7c48df11caa3d7266dc2130bc60e4466d4f898426178459986ed050a01e273ccb8d2451336e03c93cd23c60cb45d24cc3805e084c2f185130bea0e4435b86b92cde46449d0846100a6006400d858d0c12164ca248e79198618a4b318fe50f7a3e241978111241e336a73cc80b2a4d330e109802f0a261adc23094490b2618242c6966f00321ae402986ab0bc60e4421e8cc31cf228b49078faf82723eba73cc60f0bea478c19295452d09330e109802f0a261adc23094490b26163435c8053274259bc35585e10c1e17d421e8b3316ce4b4451e871f050a18ec0d881a70272330c5718b1f154e2b448f48a8f008a39e2661d63d136626dc46589311c06252c99a94ef19865142a77cabf152a5cdc56d4cc3a2ee330c322545198b22b1a9d1c2e505c21aa2371c62b0c5a518400a45538f825d4c4cc402f8aa64e8c01782130bc6183c28985f5072210f430681850dc659b43139591086610bcaff94512e0226cc64287c32c6951461d582e105ca1aa4b8a95148dc7084c28985530c1a06149d185e30c1e17d41c8843d0dc6189c23096850d5a1aecab985f518da5942371c2130a26154c30681852746178c2fa8391087a118435686bb18565404636953e8aa74e8c109967504264e8c2fa92290722084c2f194490b1a00bc9d1842f0c1e10f4371964b2b2209f41d583b10aa51b8e1c882130bc651249d185f5087a1b8cb3c8f8984fa345c1d546e3805e084c22993a3086610bc00d860f0bea10f4aa194f50dc60214a2886af1f115146aa193332e721f8a7c4c6c504721aa438f8c911caa2c8a371c213289218ec7c482b7101a1b8a7c4c5450a6e084c3ba83910bc651248f183250c1200bc22993a30a260eac15695ed0cf61abc7c453a3805e10cc10985e1087a2ccc9688b8d0e3e564400a93a30c5a183c2fa970b0fde26cc76d8c852ad94e8e01782130bc210cc5c692d1002a18b4599871f16ce183c2fa845328920a14a2896f519f232444db8b1515c24e8c5935451805e084c2f08433171a4b4400a862d16ce5124142959108a62ccc38f860f0bea1d24228c4511f9f3164568445199f232444d98ae1163a462c57f402f84260e4403c84510a26117c2f1802f28924f348f1832d087a3f3a9e6c32b05020eba7e7c0812cf254a2228c213072201e401785e10bea10f49e684510f760cb437789771f7e0a144c794492c6511462f183af050a51246884213842610c422885e88ed3174c9c14451a8a2084c21884330a0e114400d8019072210f43b48fcf2de618ac31686272d3e3ecc98b801500ca53bc22986bd0d6208546f88fa72b3656ec1ac559b9f4e560e5a091d0a9df5bcc7d980670c4e10f423096990f965184a774fcf8ed2514410984310866141c2288fcf2bc210c421e959b0d7a560aacdc0852b3554b66f8952cabc3183c8c38fcf2c295646312862900293f3e218801908a63f3aac6c62929bf1714b3151878a8a1dba7e7c43d0be2430cb4f96771f664c5ca6f85d30fa201948c395e1143a5c4a3b4c213086217c40a890c328a210cc28384510ed218ac31380151f9e53cc71c94fc9f9f10cc217843d08a611547d387bd00d60c941cc83a31f9e0c0435982c11be207dc338895112b62f1c4628b312ab11da610984310be20544a28860f0866141c2288391087a57943b495910d66570c1f5958cab23183c2199590ab071ac4ac15591887a570c3de83252b2233e2af2c431218610f400a86252bca1af48c3561baefe2c428c3c6b3230d5856219842f0036575caff843d2f4626cc7688fa71be219c2af2c433087a183c3de83252b2233e4ad855919f4e26cc768952faa5e3ea455b5583ab06546cac8835d28751da6219842f08a611540358fcf0d660c043b495131e993f3e13e86c30f7a0e64b2e82c105be3f3aa97cfa920ba2a82611cadd15422bec55b8aed18462a22a28c213086210cc283952f08a21adc35c86ab0c1e006c00c843d2bca118403380692a825d047d982152de656b4ba1945100ea26cc7689680abcb0e44109843108a210cc283952f0d5610f4af285d30b8a1f2c7d795278c5618b4401875900293ebea938faeabcb084c21884330a0e54bcb3b512f80ce44baa97c4512bca084c21890c32cf610cc28386ab0c1e10f4ad68e3907d654baaf2c21308a210c4861967b0866141c35586b90d6e10f4b0a85d30b8a5794aa55615842610c42f8815108aa01ac2198451218659ec28386ab0d721adc217843d2c2a5794b0d567b8c562e8400a561baa964e0cad55615acc61ef4181827d0732597416055e58d561ae43078e392a8b5514bb1559bab3617c2228c213086211442f455cdab321f044cd8999191630346c3968eab6f4c5cb4d5593904629fa228c213086210cc28384510be2050cac99599959e3eb45915593887a1f044cd8c8b11aa1ef41888e752a921f847d48f16aa931f7437d8fd69f5f3ebc568553795a2) (ReplayFast.packedGroup 6 0x16f2752cc85077a495c3798ea486c711b41b18f7aaf275d4ca249154ad7b03acb5e4ea591ae26cc1c387f104e23a92bc6c3bd062a0e1a905c65b241543ce11290f2837f06fc5b85789828657dabc2cf8707595e0e5a08abaaeff2d04aac577d81ca0dfabbccdfb2e715d8e1f58b2aaebf17e458b5753a89217b2b9ccb4115795cb6791907115d55c8e67f8af096fb10041ff801116f95c5627993acac132b4c2fc8ad8ab9b58245c44b7d87ba0ffc2008b7ca9f757345a34b7d9aa22df4a7d90c8ae2718ac9f1570b8752178c96554fba9f643fab80c313172e4952b32cc0d18ba54949759664adf70cac1d782ed02ae004a0a2c32d0289597eb2f8ab6adeb13bc21d86e90a860a4ab6ecd8b051a07d427686eb05d21dc2b5ed4490b3940ee192815920762e22b4dc47d08755a66976859aad1f17b42f4815109c601aab44c5f509b217a2b40c1591712478c1d485f328920614b3dc5090c1959be0a88b9cacdb5124990c59d2642165223dc47b010559a60088b7c801b1d3c00656639f420eaab2eccbf0b814bd600a800b25e95946276874d0dd158d63818b60ac6716542ce80e90bb9585639f8848abcb181c50c55e1a3c65122ae6c4e9010557262748014a37301a48dc55bb953a3afc588559b8c262612aa5caf3162e55166808abca0bf1cccbaf503b8be614249ba8e7998da0eb417182909b0f31846ef4be794ce28bc4f7910e973b0aec1ed42139a7e2af203ccb1d1b322c8a017c1a100f2084c01786ab2ed90e463b795d6805f068403c82130a261ac49d0915b005e17cc35585f5173901e61c8802f00f220149658810966700540ab85f280f3068401782130a2617d48c88be700f2006421885f302f246c40ad8c3b1b0e2ccc82f871f1ede114cb7a963d136626dc642894b0f822b845938b152a2238226c3c513232210c42f98179236200640ad8c3b087a5734aa14be78426144c8c8802f072255142c694490b72361c21885e523c639e43dd8be69b0f55140d0802f042651242fa843d0be605646c3954b0866197433097889b0f551401781a10426144c8c8858d0b720e44a248593207617d421e905f0d5e361caa1558d9da2251a6c3cd87154a2c5457f8abb254e340a6c3c7c11336322c6c38c1697cf0a145f355738f8626646068b5718d155b657593b915f1378e58e8aa51bc62aeaaa5d657245106860d09545805e3dbaa93c3c7157554860bc85f2aa3f014cb6e551b95322be457d82272aa95406574855715a54ed61eb8afaa6672df4009963329294c56642956e9f5f34fc55a4ed9844e2a5a60bcd3f156d130669f8aae87af2c8c9dc8aec834300bc10985f5072218242c9944907ae068440292cb10121f342608c17003210c42f9815b010e02143b68b6705620abc1ad973289830f5c01782130a2646440d08391259651242c985f520763ebc26084530d7a4c540ac85e51db23e9c99987bd0cce0a046cd83a6a6675974195839907460204a904ed982ae05649b78f8f1db243246a890ff00c6283298ad3cd23c64fdc19695269f5f456c9d085f3173b3b64914439784220d5a0d0c3d7005e084c28991912386068430485f5087a0e5c03c8019086210cc22985f302b6021c1498cf326290e5e10981a10bea0e449149449072e0a145b341a187ae00bc10985132322470cb3780190d6e1ae4029915b2892164c304858d0bea0e4421e85f3173a4ccc8d8815b03423eba999c05302ae53840e5813920764cccaa5503b94320c94157903aa6675dccaa286131caa2c425cec3d70d6e456c01785f30426144c8c891c30d72014c9d0966f2892164c304858d0bea2ccc5b38b8d2cae1c7c3a682b1055e00548d881a102725ccc1ac83110fc62e744d988cb1c064cd4a778e83153e2c7c1f59338973b58f45ce43d787ae00bc1c8949107220f5c01792ca87af084c2fa839107ae1afc2298079072e48a2661c2312d650e5ea2483970f7619948f181592edd0e5eb2b82850bca13b49e691e3072e0eaa1ebc2130b1a00bc28983d7232216e2228c041007a16ea1ebc2132892164c28985f5087a0f5c22984511be25a1499987c11332303473a87df0df630045888afb03ee091469f8a1927d5114621984311666595c38f84512a221f144cc8c0d2c7a3f3a5cec3b715a10f5e1099449005e144c1c8843d00f20f5cb348cc31cf205645ce832b05025ea41d34e798be64f348f1832d2bcd330ea24828517ce1eec33291e302b22e725f3d4490dde17949e691e307560cb45f3898f130a184c4a6445f8d621182017c02f0426178c2f0860f0a260e4421e8cc308be189c3128e792a3e1af435893b50526540474c94f51d3237c4205951b19f226cc7688e030ce239dc37a8227154154062fa860d030a5402a8fce790426144c23054f5963e2a9c5928ad12b922e5cb9b4e9995462c6c113951e9cf3117c31382130bc60e442c694491cf2114c03c91e3279a0cb4a944e79842600bc22f8cc30bc2144c2fa9191274239e4ac64e89952e2bb48e78aac99d32bf457b8ad5153238242ab82fd1d12252266dcce908da3a6222fccdb0c5a18ac1c88cc30426178c2f085130bea53d43068185276a117c00a8b8d2e5a54061d483252c8153d666d862b2bba0e4466182130bea53d4b449228a9eb330c66d82132892164c017862d0c560e442f185e10a2617d4a808c170032)) (q (ReplayFast.packedGroup 6 0x272c32793752fe20f74a9a87f3136626dc4dc8ed11262252c418910d162a5eac546857914de27dc24c81c522c2106417783cb2b362bfc32291130fba0174be48670b0174514227559b8b865a6c6ee859b2892038c14295a912ed54d64e5959b0e3e11e280ec169163a407436252798e22368a80ecaf1154a602c93c901d159d49e655288f309321dd41928b150bf26024c0797f100d2139c2b195350e9a1d3cb34815724f154d64069534b01f17e45378a3713ee0f743f989b3136e380c4a597e9279201745b7891d0c8e1cf423c4647966e156c0de8646b01700bc307980b09ce158c28c85f52a225a6c2f99595301b362c0ac8976b017183c4798af1005e29bc51b89f7162a54442fc86170c325a6cc04980d2b2a3a8ebf8980b1d45603647989b31c065fa4bf7580b94de28dc4fb871f0e7e2cdc5b7815f00d618348398b8912ed60263878da2b00f2324b9b5805a89251bab4dc66309de5a6abf0caa9249a2a4aab0d4492d7a03acab0416982d237eabedd6bd00d5265e7bc8b7087af1f046f58999134632442ff85fd181a252c39e873f11e65f6a0b4c6c507ae05a44e5860f132e54942e197e10e2a5124ba9876b0b315f8636283d702d2272c4cb8b0f2fc22b24b849801876e4d4abf0c6c507ae05a44e589970f8226646068c8513d628ac53197e093971c4c273856308ae181c28c499787ae05a430789970e2a5124ba9876b17fe193c70b859c932f265c54e8a431416272c3e097dd933626844cc9287172a303447993e12fdd265e5f787c1005e0f5c0b497dd07d6193c4d08b952fbe266c6458cbd134a20c464287f1132e1c7cc01980100ea443c55458018c1e558c2fa9800b0070244049841caac717b47bf86dd0b3a59fcab1580193422e54bf4864f2fbe266c6458cbd250e3164bf78ac6afbb269441889a118ae0f5cc00809101265f7420e9375064a0f74bf1580193422e5432797df1336322c65e8c852fc30fac01786c507ae05a430787f10e3e566cbf08f7f171251bc839910f12415f862fa9449050a1bac3dd8d172ff5566e3079375064a5fec7bf8b8928de3774839959b2fc15feea2482852ff61bb20b4c1691bf55ffe00890c8affb147c34057fb8bca0eb2bfcc6450c864b3442489190ab6113427f8670afef139c2b18518a01b45c480657f5816a0d62a9ad5350f5a5fce16c86ecafe34dd419297e387520e9c0a897e2afaf2d9c4c6508da50e4c4a45ac7f10e7e2cdc4248b6f116a0bfc93448ff9346252c4cd8c8b038a40fc32584fb21bd05a636284990eea23fc5318a2b13d62a7c57587c1133626844cc89a3183a315c606894b161e33146d186170c321f8c387871102d25f5c164d08d0fe20b241698248afaf07ec337858b186605b46c841699456298c42481691bbd5f46be28b6e91ff23fc4e58a0b14862a5c54e87c1133626844cc9287172a30346d193e10e225fba47fc7c111fe1b120b4c91902d25f0e2ad864a91ff1dd44d1894b2fe2266c645910d250e26845ca97e90c9e5f7c65e89a31296126447f8ae90c2e186459b884916de24642ff855b2fa123fe4cd8c8b221a26845ca97e90c9e5f7c65e899916ae303460e849911fe5f0a4d5c663135523fe4d08b952fd2193cbef899b191632f460e86130c2e1864beb88ff10995fc604a809114a6297c2fc864aaf875f54be157ef8c2e186459b8b6f2fdb17fcbf5c3cb0fc55fa6112873f1ced265e4d288311336322c4cb57e78a0619c2bf2c093011e089c12757e3850a01aabf0c28520e62d9c4c753d3934a20c41e593d30fc54a1e645870f250e437abefc039006e1a1abeac64f1336322cbe28999181a26845ca93e1197a30743f6819d1cee1a0401b852b2fa95f768be8a46afab5f5441057cf89ce1462917c2f7245d4f1e1e793c691ff23fcbe743d787ae37ea6cbc5fd1b2d5f6e02e8b6f123a2cdc2ad92cd0c91385e21e8e1703415f66157805ea6274f2496d43d7a6262c646f883d70d89265e6a4899687af1f044cd8999181a2a841eb860f1622184c57d89a1172a2a84bec8aa10b8626645ab89a1172a089c343836d08c603d42dd57d98fda36f2beac61d166e5f545b757d78c3242babeac60324c61f8a1ebcc8b15da26845ca93e113322d5c8868c1d13de28bc53393c907ae5f0e63797c2af9f001c11084750d0d5f16226870f0ce15f0e11393930d0e0db42d4819b2f850f5e57689ef145e299c3f686812f8a46dc226860107ad4c4e9898a9f1bf637c43e097cf13355f4e82797d18386192abe7c6fb13d6298c645896b1bca360472a8d6b054a07ec2808171108a017445789150a4e2ebc36a873b076e09da293c52724f5408e3f789b112d626cc7688e551bca36046b58baf0a020a940b88525204649eabe6c99b134226646458b95181a37946c08e551ad636649f092eb054a14040b891b6af97322c6ff57c9a28a23e422757c78df6322c37f953b1bca39546b5850102e20ccc996908aaf8b1f0c4cc8c0d13422e544cd8c1d19221a048ae87f10a560674be1d0af10415f061028de4af7f183cbdec96b1caa5a245d757bb975a2ad2bdcc0f502410e0e1c18f68af6f2d1456057b596422c44812877eaf672d1456657b189b21b3a4b7c96f136931de63b896caf57174459757a98cb21a02bd3d1ab0a5626047018d9890af1bcc92c40098012215a25cc5c10972) (q (ReplayFast.packedGroup 6 0x64437d8e552d121b520c8c9a51062268c6448999181a266c5338a2f13de2c641f58a89250e31bc45a819b03213a961cd87c113363a9460e90cb1abe313c5338a2f2fba2c62865cb0f1622279c52f97cca0975a3c49f4ea595d62bb452989db2f9922365c48065064a0f44108950a9087020c279439b90863e0438a86f30736183c0b486bb111a5124ba985e902ea456c2ce488d82be1f044cd8c8b2692266460689a1172a60bc3f087df077e58244468b0f25022ba2446c6170c3217e42fe8aeb1436294cbba4843ae5200bc3078ea51119058e3db8571248a074c0ea8e770fda1cfc1c783871086058c8654ea5a8925d4c2f484e70ed61672446c7c107365ca4a4d860f02d21aec12089a113322e546069697209617d4b86946d133230344d08b9529d21994c128189111a185c8b885f90bfa2bac50d8a5313b62ab49f0884911fa3552446c99b161e2ba452f888d062a23f4bea8ea4a0971f8c3ef82a920955a5eb94839b0c1e05a4b4b983328db17b42f4814f28d960ce35d8331305e266ca4d8241111a31642fc8aeb1436294c4ed97dcb04b1994b289825002522366458b0f15b2279c5748a5f144e26143279287089607446a68bc50e220824922888d2d962112b4bc16907365ca4a4d860f0bea60cc3f1832907625a5c273806b04bb060c12e962aad2f0ca42f980b52d2d097612e835498ff07dc63f549b8036198ca4d5833873617d43f181690d761f7cc1783c10e1e0aa41d898330c2e1864c1b820d064e58ac193820d2a1560de4cc8c0d13422e5448b80310076007cbba583395b2279c5748a5f144e26142258d5503a24114619582f958e274c5098a4b2fba2b22c12c74f0d21379e33184ef0876379c7e457298c1e0e6cb94802f02d21aecc1285ed305e60cc05a859cb0673dfc183806530660f54c18582f8bd20c1c0349563042258cc38f86e50b3a53243e082c1069a01444d0899904ca2e54606982eb04b0e6cb94829502d217d4c1287c1134226645ca8c0d20971f8c3ef870f306a185c30c904b1ca60f0455a8a47139e283cbba504b93a6412ac1acac71ca62aca825caa91426292c8258ac8b04b17d41088d171c5617d41838065005e60d433184ef08763f24231871f180e60aab94c39b0c1e1f044cc8c0d23723dfc0b4830700d21aecb9485ed0bd20554276945330495ca6c1a970d29d25ca483958359a2e60c4c0d583380fe056c2f6583184160a0c160582f843a1fc473b9708b05b198c27789a8b0573164564582198b22b02c0fcc59157d5fd619497f4b0373164477439b8c1e0e6c38a86f30fbe17d4a3752818896437a6c5c4e71b1542be273818300d50e6e30796b302d21aec1cd9805302a42bc55a8d3f0bea2e242f685e9122e055c276981aa15f183cc028285303e183cc029815060e0a1403482952d6642bc0ac832d2d0205142f982bb09da20342b294a92762037411f96eaa15f26144908031003e00ec30b86190f82266c4d08999250e2e54606904b9ef25dd21cdc1690d761f044cd8c8b183a0e6c56d8aeb198a112c3f185830b160ec4060904b03ee0cdc90d8ab4873705a435d860f0f82266c6458c1d13422e54940839b215e51baa74c98d0bf22612857c7c113422e5432797df1336322c65e8999181a307430796b329d20a3414598210c1a139c2f98159124226344c289350076185c30c8dd727c223f40ff90aeb043060c0a885f50be613b490b93b1865a5a049d88010a9d31f044d08b950c9e5f7c4cd8c8b197a183cb5994e930421832a74c5f502be05440c2932f075a05141ee87bb06565944006807f29d10e6e0b486bb0c1e1f044cd8c8b183a26845ca92812d660e6ca375823a7de139c37756b38cc613bcb28800d16650e6e19281690d761f044d08b950c9e5f7c4cd8c8b197a183c60e92812d66096c1319823304e139c1a9839b0be5609e035937503060d6a9ffd3ff00d55ace0b486bb0f8226845ca864f2fbe266c6458cbd0c1e3074940982305160a3440681690d761f044d08b950c9e5f7c4cd8c8b197a183c60e9281304e139c28785f30f5a1d34b59582780d6609cc14c1510be5609e27686e5304b1594af658238c1e4fbcc10c4e71b161bb43a6874f0be65ace0ac815720aa00ecbee53ef864a4fbc0355281a37260547bf8b892d662b6c5758cc5156a112c2c187e32502162ab59c2851c66199419593d1a0e65acc38f93d09c6726147198920b03f1994105832b20e607d438f981d843a0fcac0dc665001a004ac0ccd3f155960561e88307050a0844160501da4b22b3a0b4c169154a60540b4901d0de62a9458e86c50e2a3e04c0c956123c22aeac0cc6f3302e2bc2bc2c32526ea5e12c0bcda31629191e3218b6f0a3e246c323501d82d22a9480e981580f2183c58e8b230e665ef44af8ebe80f32c74591873314de27dc81187ef1c0a01e2acdc6fb0c9e3afc4af8c8b253a3604be28e55088a180c97e54b79fb625dc33194b6a03b4074acd581382b20cb4b408c55075e18a414580109fb719941958fdaab3705a4acd5811865a5a02acdcaa515760814a93959ab01f0fb4989559b94de28dc4fb97631c5a54d645f910ea03b05a40178b1d154a1b1480e97ab151a2c54a9a8acf2b36565abe4c73d08e61a02acdc60f2a22170cb4d8ddd2c62166ca2480e308a21994141820f20e607d43a7823caa6b) (ReplayFast.packedGroup 6 0x10b44d98e031da2385c806833f302625dc9ef91f6867f05a41698dfb085a2c7432789b31c063b4470b900d1d4a0cfc3a6874f2cd206cc961433f87ba05a41698dfb085a2c7432789b31c063b4470b900d1d4a1aec989897702b22e249b293ad18aa53c42738565060a0cfcaf6923715753a962fa94490fc61c5418383b11d4910b66fd82d3032205a435d87ef0fe61c7c1ee91f702b20cb4c08981323c63454a2495cd085a06c468394b78bba16528fbcfdb296e25dc38a8f8109de51248fb55479262380c65b914b173216c2a61c7b328db2e6434353df92661e240ab9824a62719941468bb506563f2c37584ed00ca1bccc028bc30c5207dc6509588a01b13bc6f381510c1217c26fdc1911bf53a8e04a808f14ae11b4254460588da3f42216c1a122b647dc7c0433fa3e25124bf893ef00d60e84b5e978503410b4e364819102d21aec16989f7146e29bc58e8ae115e2193c75c833f157610b449789b10fde1fcc38f86051f4a2b3a302c3dd15e22b8458a8da31f361bcc57f9813296d10b6225864f19162f14be288fd278e07fc6aa8841121e411426e88e90632206c233842c867f2bc4a8286bb15c20cfc49789b10fde1fcc38f83dd2fe21c4ca5b8f9b30262bfa19fc6bb15c2193c75c844b191630745e297c50ce207dc153833f136e252c58a85f90fc619142c583b101820d6c0e2837115190cfe5378a3713ee1fbc3f9873f26250b4e364819102d21aec3ba833f05a6298c4f58adb15d62ad43e0899b134226646458c1d1a3e303447e93c70fde1fcc16b84471aaa25cc3a1852d0a4624e2223cdb70f66111a169c64f0d761dd43e0899b134226644d18c8519164a1c5ca8c0d129632f49f097df198e1fccb6a82d30c0a2ba45568f2111fa4b6a302cc0d0fe6331c645864f1bae18146a642d385a62b4a302c2a721190e2e9e381ff1aaa41144c583350b0d0cfe19f819107161f044cc852b981a5b121c5c33f0322193c2958eb90f82266c4d089991346322c9438b95181a252c65e93e12fbe1fccb6a838b15d22b042d2d16320190e2e3f98c8b0c9e0e2c6a6452b867e06440b486bb20222afa19fc16923e2064435d833f15b62bac22587c1133230343f787f30e3e0f747ed97f100ce539c3318917198a604cab6433f8322193c19f8eb90f82266c4d08999134632146459287181a252c3f98b950fde0b5cb6a8cbd2fbe14ac5748f2111e64b6a295c64f1d72375c3e08025133626844cc8c8b172a30346a693e12fbe1fcc1c5c71121190cfe0b481910d761f045698a4f142e193c3ba899b134226644d18c8b172a30344a593e1198e0b4eb0497f915b106460b486bb03222b8419f8b2305a62bc458e87330c0a26c4bb187f085a72c7459187330df629bc51b844b1b464cfcaa38d8125f614ac0ce895110422f1c169886e867f064458e864f0c1e05a419f838b157616945678ea328925d4c7bf85e909ce01ac0a5814f12ee6094940c6f324ad3a8e58e82951d462c52843c0dd29853a8e30b8abb159e0c545378a3713ee183cb1c85f50bfa17b480690cb028655e44d845a5957629bc51b89f70c1e1aecc028715060e00bcb598ea507620aec1899763221e571445f88cb10fe169419d934115fe030410e92b72dd50e2e19f860f02d21aec1c594491efe17a4b3e84e72fb50e2e0c881690c1e0cfc1c58acf163a0a5458a8d9722e2186430b8a6f146e27dc8658d5513662124701873f132f08b473b438ba3e2601219fc191163a05a435d8ae115e2265c1c58abb11fa2b3c18a83bd0896193c3f186011d4619d44a8895b131623142be833e9d4729bc9e389f71aaa229c4398315077a112c364864f146e3a8c0ff8923208a21fc46b96e9032e421c0a3438b8322265c5678af102d21aec5708b1d14de28dc4fb824106622c540b1d8090bf2368c38890cb0896193c4d989b11da23b6c70188d5178a160c922856f03a6075473b87ed0a5e0e2c0cb8162932f064457881690d762b8458e8a6f146e27dc4cb8abb162a185c30c98090bf2193c47e93c71aaa212439f8b6312be26c49ef4b638896322c60e8b629b23162c2c180d11b21265e0c88af1132e1bccc0b4997864a05a435d819115c22bc42258b1d0c9e2c54c0485f91b461c444cb89b31da23b6c5e2858b0fc607dcb8e51f18e2a6052865c6170c3245c48068d552c2a1fc2752c285028a60c44bb4ea38896193c9e381ff1aaa4114487898b06322da423391f110a1265e30796b3162a185c30c8ea309ce0e6ec0685f283233a941cd816903221f0245ac3d104220c941a941919be2183c35d88b50de61f7c2fa81910e36142c2f4419193361bcc3f08c8b0ce60a940fb877503221814940419180d2266c12090cb143203040748605032122d64cd8c8b1c2e1aec45a899b0d761814565899722c71c448b150cb852a266c3028997933230344d08b951336299c51789ef16322b2c94393e12196185c30c917116e122d64cc8c0d13422e544cd87750c0a299c51789ef16324a1c9f088b5289251b455b88fd132d51b6120859d018203a44798190916b266c3028775060e22d49404605991615e430786fb2f7a4d24399873914c628ac3028adaa5030a544cc8c0d13422e544cd8a67145e27bc58c8ab7250e4f844cbd0cb0c2e18644cb48b580d20a544cd896b0c1e09041e8821114320b0406080e904e2))))) (q (q (q (ReplayFast.packedGroup 6 0x57d435f86c106e230bc3e090bf133607dc6458c1d1c2e5eac57990950bf2161472f80c1291d30beb978c2eaebf50aca24572f8e0a2c7c3278c8b1c2e53246d18af2ae531f849e488e9079221040eb971d91160822b3dc3350ce954f6a248594a5b70d7458943d7851a07d20c9c0792bea1afc0c983d716362c3c96d87c10e0a266460688f30fbe1fbc92e87f30bfa17fc39883ef1bbd4b6e58789eb1456298c3e087051342260c47987df0c7a17f43bf87312fdd0f5e1ae8a6b13e628cc58983d715721f0c4cd89a113323214bee9287172a30348878cc711e63de49f092da87af1f041ae8a3313e629ac327849913365f7464583d71c2e5eac545419380f257d40c9908d96362bac6628cf2832722541ae8a6b13e628cc58987c113362664bee8c0d198e322c65e864f0fde1fcc394873f14d6064c846531587d6443a799cf332c61403662c8a7a912b0d74577438b86ba2bf20cac315077a2f2c19d81ff0532029cb7481952f1901e603c93150d762b8c58f864f16562c5c3e0899b191636dc70b89a51062268c4a589a1172a3214120838b0c1e27ec539953d0af222545688f21076e316492c85f50de63edc388884116de217445b900d157a0c54a5e88e91736029c06a500dac66167436e862901d659ea44ac0790716183c98a86bb15c62cac58b87c113362c7c3278c8b101a385c4cc8c7513422e546498c85147627ec539900d157a0f1c47e971d160222546a1914b259215d4b49571d878e35ac59286250c525294182874f051648dcaa1c7ad22061bb2806c60f0d762b8c59587c11336268c4a5864f191636dca9e900d2c6617d4a2491f12d0940363078ae316562c5c3e0899b1346252c3278c8b1b6e54f464489a1172a53245478deb038a17d4324859d0dba030409184a12a864034bb2553d983a2cac58b89fb14e62bcc2fc8ec1089634fc6f5920d108254f42c5885d1ec315c4069427b84f63d82af8c6250c5257c2b3dcde7304a253298ac6c5093201e4553838b0c1e2c7c3278b2b13f629cc3ba93150f86251c4cd89a11916324c5ca8e17221a2c5cb3d95a9151e5eac2e88abd078e08141a080c12d2f34fc2fa8596ab5337ac0e285fd0bfe56a4324567b8c1e193c4fd8a7315e65f142fc8ec10c8656a65b7891b0ab6148cbfe53058ba24e0a830c64f11d20c841918c8b2f8a180c6aa890f20c22da46c09304a66f1cdc99b547b8e26362a961c21503d20794c115061888a15ec474832306422da2668cd5516de212448d81bd2f851e46140820f28e50e2e03c8b2b163e1e441d88d6b164a3344aa0838b07aa1f8c3f085f50de63dfc2f4802f28f6558c2ce86dd0e3e1b943708351129a60740fa4cd1876235ac5929061300a1c54b598e5d19a1438e1959790a0c30ec45798e6120c21bccbaf87e8a0c30ec46b58b251efe33465c4894d258660923c8d31511c2235c03c8b1f0c9e2cac4fd8a7319a259ec56883b724b235ac3798fb70e1e1c441c585790bda050c58b91711aaa21045b788a710ba22dc3c88abd20c20c545cd94bd21c65ba23c8c5e909ce17b47bf802f2ac61e44372859d0dba1dacad4894c871701e498a8ad124b21c4438783b711ae2c7c3278b2b147627ec5398af327923554420887311165a5c3628ae30482112c6eb87c11336266460e96eb07160822b75c00506420754b78438d871a0f8c0a356978d76154c553567b80f22c7c3278cd12cf601e4b4293151f6e1f840b883c9164a0e044b68b1f0c9e2cac4fd8a730bd2136458b8baf0daa37242fe87372d13075499b567b97123dfc4a6828d06563ce41d681ab02a258567c0982499a32cac2fa968518b23344568531580f24c52668c5f519a21bcc7c081831a7e372455e81f724353346b599615304a57c44a684ed19a158560ab96152ea60a140a283ad06562532b0ac1570bea34fc55e832518da0eb40d7828d129a02fc2f981832cf557c6c1294a5129a57b61458144ab8b0cac1d6558985b21eb2abcc3130c9e081475f8ea512bd55b617183a8a9e30c544c553df805e14629e8c8d106d94c4e13e83a6a14325a4bd8504d802a4152811cf810e9e3f9a752cc8b192641344744dfb9be602626c9c8a705992d8e18a81ff16c6364c474442d866a34aa19fcc8b11d2428433a42d3958e0c54559419195aa184c56c4169812a02443254079832205a46fd807882d705ac409427993ae293c56e87330fde408caf841938e22372415287e082d306440b486bb05a637ec4fb8a3714de2c74570864f1d722c5419f8acf04f22bfc23685771f4a26cc4d88ed11262380c46a842d1c2e36dc8bb85b122c645c4b19873f16de2aec59b81932abd15de23685f528920a547d289b3136e24c4701894b22ee16c43f186450e7e06349ab42799bf60cfc5678b1502d21aec5708191163a193c75c8a6f146e27dc16985790d921684b978fa5136626c47688e0311aa10b470b8db722c645c44228825115e09e455d859d0dba03acb4f8de709ce01ac7c089770506199419393d084f321e418a955f2f1a21fc05781470aee01cc0038278885b322c6db85a4867f37ec58a81690d762b840c88b1d0c9e3ae45378a3713ee0b4c21689b31da224c47018e171b6e4034752833f15fe58cc8bb8d4322962aec39f85751ef223f44208d55103621240e8818912ee573468a8b88867f0b4c6fd8b1d0c9e) (ReplayFast.packedGroup 6 0x1aec87680df029e17b42f880bf0c5a189c3738011060a550c3fe82ed04a64ccc08a45db8bb643b48afc0df24dd176e03282150d8a01e407297d506b243b40bb87c10bda02fc4cd89a11332183c07a8b9516ae31d499a90710b5a2bac54b87b713c10ac612e825b005e01e4158806b09ce5f3c3d09404856301e415887c1134632244cc8c7516ae26845ca899b04ba096c3a5829520e6457c33185db169243b435d8211060e383c2ef964b24924b2c307862d002209fc17682c1043a57a41d88cd70fc65b3c830831b2b254926876829507ba154c00895bd07624c44574924914fd4c463e089a31912335c4cc8c7513422e544cd87e320c25b3a8afc74b20e6584a2edc6c50932013c03c874b20e60a543e0899b04ba096c01787750c9a1eec33185db07ba43b404f87c506fe457c4d08999134627244708c57172a2d5c63a80b50bda183c31395e9266a4c44b9f45db80f24b2c4018f311f721e842ed45538c5a4fa2158c25d04b601e42a982b1125601ac1ec87bb09ce5a7cae342b18e9641cc10893332ca21bac37496a90562574a999c3710cc6533406d90ec8aa709749998aeb1582154c54b533380f21d2c017825b0d8a5fdc0359073052a09749999613aca21bac37496a905620abcae9c4ef21da5fd4008862d0bd94cce03c86c50f82269441889a31296266463a8b5713422e5462b899b183a322c24c87750c9a198cbea90ed013e4cd462d856d26220f7483092cb107a60aca28860f17b65f144fed6d513f94c462b69179183a316c4a58c8b20c255f4c1593012f8a1114337980318b2499497e8a92a0c315b48bc8cc50bf25c3452f9060a60315b48bc8c5b305651445ed97c5300631649328cd126022a4a876c8ef29d2316212ec25b00f21d2c192825d00ce057c03281512fe24fbc95483dd0802584c14695cd09da13bc4c689170062007c01d803d008253a43e0864f17ee266c4d08999131e4ccc5ca8b5718ea15b42268445241a2f6c4208e131cf90976192825b00f23b5c8f883d12bca097407793109daf00bc3a5806b09ce5f3cb0987a11005097612d802f00f21d2c36297f700d64dd483982852bca5f5c03c86c50f82269441889a31296266463a89a1172a315c4cd8c1d19161264192825b0e961dd40349073050a0f44af297e329ca2d9ca7d8985122e00c400f803b00fe020448883dd0c9a5f54a7497c5266652548828dbd088a15b441e926518160c7c29786152065096e2fa807904b643b43628c591582574c12e85df1dad574e192806702f20614bfc97e325525944a2ac4011ba2515212ed1b90e9624ac12e86650cc63c344019713131a10040085455802a00444c6425d864a46e43a5892b0c1a199433184e7131a1bb4bed80db02b25a0405f828b259e18b4005425ba37201e43a590ed0d8a1f044cd8c1d04b6177ca2a949b2ba60614bfc86eb302a0c9c12e581795ee44045615815830a0a3c040832904b95fe60c287bb04b9574e8dc87c1133231d42fa874b0c1a139ca0192cb1e62183c62c95e8a8ab0c9476b818504b93b5e8dc85f50e9624ac30686650cc6139c376828b1dae1004a2a97db0be65c4c30793431bd6415276bc92b0cc6199496792cb0c1e18b49a180111dad096e8dc837104b6526cae98183030a05fc1ad820d04be050409b85d72fbb042c01e55d3a372526c1b8874b125618341ec87bb0cca139c1a995c70dda5fe46b1425b864a096c0c181852b8d096e1928371237217d43a5892b0c1a199433184e70a1e1bb412d881506a6030406d8393107a3cc44c7425b84b6097c3d697db25963cc4316920f0bae4e22876d1b900f21d2c35d90ed2ba65f740c18185302a1bac02f837f06b55f768dc80790c1a5f74c06c4e72809574e35d91b900f24b0cae997dd00ce0dfcc1357dd8f421aec02791b9005e01e43a5892b0c1a199433184e70dda5f6c9658f311f72176e2ed84cea1db1aec03c97dd2372526c3a5980d0306061450e98150dd6017c8768358b02b1eec33282152c5560368dc949b0e9624ac30683d90f76199427382150dda0d6414797f981b60202beec0790d7646e496197dd2ba70c94b1591b90e9618342b18f0d2ba55f7635d91b925860c942fa80790e9658ac495860d0cca139c37697db1a2e5c2a605cffd181644345ed89fcafb71ff4a2a85f2afab189c2e58451021612e2be6c3b7070d5f0e0738a58af632e544c1872d1cee0b1c3c057919ace2122bc2d69f0b395d9647392eaae5f1664b978594ae7344442cc572fa222535aaf2c2850289536e0ac8082a91f17442ca532d8f6e1612843c4ef01013e1e15d82b704c930be3278dc896bf05447c393ee93d3159c267499393d211c45c9836a927726a4c02433382b20cb484341938fc20ccc9964079832601e459487052e72064c58b807916521c1458f864f2bea1afc3608241185e2a3c0e287c1217e266c4d181f71916322470b925915a224ec580899315e64be406095e50b39264e3e0899b19161c145af899918ea2d5c4d08b951306193c51d89fb14e609042b685f927925f145ed8deb0c2a264a49dc7c11336322c0e2870516be268c4a58c891342260c32789fb14e612642d0893b15e6170c2cd8ddd018217d40918e5f11fe012c1e5914c92771c142fc93c92f8a37ac6aa8841235624ec41c86230096536a617c193162e2c7c32780791652)) (q (ReplayFast.packedGroup 6 0x105c16a8b6c86b7065402f80790f860d6c4cd944928de324ca6385070c5a60944908911078e43da454c5530c561592429c06700d2096a12fc3070aca1eb20cac0790e96097c45481950d76017c2a9862b0c5a6094b9985f50a0e43b400883050f5a550c2b2827f00ce096a2a9c74b1001097e45481950d76017c03c87c1133626844cc89a3190a30746498b9518ea252ca02825f2596183c31686272daa6094924914b2e5a03d401a88530aa6141c876809f2e665c341db87e10e2241845568ae9179652ec8b645078cc613bc2834553a49217d48dc85e30bc2526c51e90ed0f7602fc060883d3041097e02f807911521e84017874b0ffa346cbe78f7f04be4c44c12425f80f21ff402f81950d7622a43d18d1b1efe1e8401797cf07ba1f044cd89a5106226645ab8c9307aa154c5af90ed01120b8c24885ed24ce3d4c0a791b100d6072c5fb82c12492175c0fb825f027238ccb868bcb13d938ce5c2900c9a370f743e0899916ae1d2c2fa91b927d2528cc0d94032802139c2f286eb00d61eec0c180bf01ea499c1b448a9832a1aec02f80790e9622a43e0899918ea200c3a583ff080260948af48a98e9622a468d8fdb1c663b5c0a89613051651bc315862d298e55f2719c74b1fb617d47d08cd9051638cc315862d002a3b1e00892169c671d2c7ed96b33022485a68dc3ff08021ff4c1296b31a3657347194d1b8bea3e8490b832d13c31ef4495c1591d8e0512454c74b20e60a145b386eb0dda13b409e83ff080243fc0089560832b017c3e1899b192624ac4cc8b570d8a126403c874b0eea065412e880307ba5cccb868cfd076e3fa49808ed8832b01e402f86c512564ccc3e1899b231200bcbfb806b293623543a587750f46065487698250cca18b437592cb04e20f7493397332f9a5c320cac15f0f8626645ab89a1172a266c64987eb013e053c5a485f10bda18b431387fd002249240ca86e70f7a0c444f09732832b1f0c4cd92491a360b0c4d08b9519261b2437582ed0c9a0874b99970d19fa5f7c34186870a5a1d14238897510ea22a440b83212e1a235464983b70fc223a46ea8711032a2ab24f0d70d19fa193c6ea89e1152d4fa633286eb03e21ef2999c5f500be5ccc495c05f0f86266c649918900f21d2c4958ed702a24ccc31593e900f2574c99994c70c5a18ac3a595930ffa0ec4b09828b21fe43dc86456138dd61eec1d755d3b04a1004499559380f21d2c999862b0c5a531c3fe8cd9051655f600a90ff2ac353a469f492b80f21d2c7d0892b2e264fa65be8802925701e43a593e900ce139c6c5892b0dda1eecbed970aa7d301e4035815126661ff42f097e30f7628f2999c0792596314c5be518980f20d6c3a59073042e0f548c497131002200c31695bd002a0044876518980f246e41ad83d50e9641cc10b947304fe2d7c315862d2ad52d7e7bf92cb21da4fa47ce435b80f21d2c839828516ce1bac37684ed027a0f741ff84012ca504f675a92ca80bf01e43a5805f027a1e647c087150e2618243cd956116be4e748ad845b0de2006ca008802827b017c017813d06b61e6e03296bc86b71aec017807906b601a427386071dae5e121adc74b00d647c41ad96330c4e558a1adc30723e21d2c2fa8d17042241cc160827f047e0d6c1ac83291f8a13bcc0d435b81d2038c028981b04ca0d1451c413d80be1b144e5813d04a75584035413d80f2017c362802f0f82268c4a589a1172a272c3a5829520e604f43cd85f504a6200c40097132c7618b41ad479baf56272c24c874b0eea167436e95632d3e183c27796d5123e007c4c289170c9e56a2129c5f500f21d2c839802f04a64b3c965862d13aa0d6e2f086632d820044c0d42538bea1b14bd580790ffa528cc0d837f139904f683997ab064a5fc49ba82852bca5fec1ee83ff08022d9ca7d90c91bba1f1448b898f123e03fc113899916ae0db202fc0790e96094c3cc825d0f82266463a87130e2a3e043cd86f300be1aec2eb9189266650143f083b1027a006c193820d0cca124c7c78803100218b465096f8827b55f412e924910062004a00860f0c5a5cb407a813d039a061c2f3814f0de2198c876413d86e20d6c09e557d81be5a7c27790eca80b5824c0f53338e2a3e043cc874b2ff2200c40097130c5a1784378828928010d6e12f835aa3131aec3a5832502a25fc49f792a9051a457e200825d10025c4c3079659002252546a8898d1f3624d202fc2530de6017c14742b18c8a5142147c7df24b25c3212ec6271001017e38987151f020c941e993ef00be4dccbbe835884b76034035425384b601e43a5825d0562019c032949b04a61bac14786bb0f82266463a933321da037cb6b90ed065217b405f860f0c4e03d492490710b624624575428f80f21d2c12986eb04ba0ac4032949b00be0a3c8af8017064e0dfc78c515fa1da0ca48af428f8562019403c874b04a61bac12e949b00ce096c1479333b04a18b4988d67f0bd94c063e1899b2492346c4cc8c7513422e5446a89a326025c34830831b21b14c063e1899b2492269441889a31296266463a89a1172a315c60e8c8b2afa60ac3f4866f0c9e1c44980428f81ca019414796d7010217b4194860f0c4e02fc07a87c113322d5c63a924920e22bacb9e8ac0a4935b3c2edcc591585094e12e82b100ca526c12d80790e961eec3328b490bb6) (q (ReplayFast.packedGroup 6 0x1cdc5239688a4d72adc446c3c72f39065603c8b5f0f1e1e6401787a300be37c4362940124d60cc40ca87c1111a266c4d08c8b183a2e54a7c94bb2a933954b0496cf1b0235ac6f28db7004e112c0b882a515d6294c420846d11164f9c34343618d0e0d844c554bbac3652eaa7ccb8f1e6217b42f483ff07424bd426f93ee832b01e40ca9632a4d75004362807916be1e3c3d1838100be37c493594032c3606542f484d91b2506565c48b8f1e6217b42f483ff073e32fc0ca92f50f7a16e408894fb025a04ac0f481ef04c949ae03c8b5f28022e241c0805f1be217b42f4815709b232fc93594f91b271f0c4d08b95133625ac6458e55175a2ad45558a47139e2acc5578db71ad61bec2ff846d07921b546aa8d930d0d53e636282411be21dd43f58b19156e299c4f78b1115ba0f1c3e0899b134226946458d1f172a20c46db88fd28062bec2ff8e8308da35545b7868712e622dc16a88130e8a4acca0a526b832a49ac2dc540180f21e3c5af805f1be217d4a0087c12372266c6458c1d28063954a5dc3250662299c51789ef15da2b7490697c52792112c3f18d5510825c84619858b0762411442e8b8f0ae207440699417207639e449f81191ab65202a00c5f50d8a1e64017878f16be017ca24860728021f044d18c892806084445a8a1906e2030472a944fa2b22beaa01ce55182d500630394490bea1b1403c8b8f1e620f741ff94012992084450c858f2835500697a851b052a1f0c4cd8999134a322c5ab88311caa29b66f88b19156e299c51789ef16222b74a598db7268208b453653e984ba12e4b8992cb0eb25912980c71f0eb235440098011002a525474189349d2b006400d84391d294626ace80151b994156313825d2e264b2c3ac931125e93b1e18d838896bf017c86487c11d8e1aec24c8b5f0c1e01e482a936f0af2017c6f88775133626844d18c8b172a252c73a91890bea4c149804ec796be183c03c905526de15e402f8df10f82266c6458e75231217d470b963296bf01e482a936f00be2d7c3e086bb1be2266c4d089a3191625ac5ca8c891cea17d4763930526de17a426c85ed1c2e167406095bf0356201c38f951b175e45625afc7c11336235473a85f50bd2456cb198b5ea6df189c12e971325961d6498894f90b864bd2988c627035e06ac0ca85f2a0ab017c864857900f24154313860f00be1e640178df10eea39d42fa91892c66126435d97ab0f82266c4d089a319162e544a59301adaa4c047d691a1963227bc5888aa123422a22980c9d315922b1c5498a7b23434434ad451899be2462424c86bb0f86266c6498c8b2a76468492c83b70df619bc7778ab6a343322ca9d80271552292cbe38acaa31339d43e0899b1332268c6428853192631d44a587dd2daa522c37d871116322adc51789ef15962c4457d8d43179645b48a59310a0ab017c82a90c99cea5c347d6961aa0ab432482a80790f3200bc3cd85ed0dba056c0d592caa2b32c4454490ed838a4be2864c5f500be39d282ac05f0f82266c763c8d52cea2d7a719c3b3062a46825afc5ed028639d442992672a91065625c965c80bf01e40ca879916be3c343a586f300be38cc400862b0c5a3b1ca63801521fe004ca748e6e9d8f18b431585f50bc2200c5da83ff2cb23b1a719c1951f022d7c0a880790e961c54379805f0c1260145a485f10c5a531c27793bd1a370ffc7ed808096bf0654379805f10a522a692c8ac90c9e5f82429d2592e2d132e8ac825a86b7132c2ca425f8022502487f900b2191096e71985ec832b065402f80790e962d7c12e825b06b61aec12f85071002183c31694c7304a1f0449a803b1242261448b8031003e263c4cd899913460f1c189864f1916324c63a894b06722e6ca278db7229607fc8a490e516c1097e3a594490c0e22a418387ac84b701e402f819516be346c12f85070c5a6094315860f10a61d2c12e802f20aa1aecab59825042e0f54283808121da462412d50ed87aa1d2cade8802a0ab1b142b287c10f5a266c4cc89a3190a0c146498c7512965b5482a425f8c56214c3a5944921ee1aec12f4d1b80f2154c5afc195005e017c03c874b0f422d7c1ea90ed0d8a346c307862b0c5a189c3fe98250f82266c4cc89a3190a324c63a894b2daa4c0428397cf20aa457e040915f00d64cce070859ca2bf1e8c8af827f2f15415682a8011281243fc6a89495126a00c400f8bcb2296350c47e916d262307fc2ba8b68a60318b431585f528921784b6092ba9a372d7c3d08195005e01e43a58d1b1daf3dfc2f697cf1dad4aee0088015303543b603c805f16be0f540ca802f0d7643b4315862d304a085c87b85072ad6485e4e5808122be01ac8c4c14f01c2165c0c385d10399457e13f9472a1ef18b431594490bc25b04ab550ed832a272c5af802f00f21d2c68d8f7f20c317b476bd67f1c6756fc2ce4d1b80be5d645afc079032a017c3a5835b04821aec5af860f0c5a189c3fe98250f82266c4d08999134632146498b9518ea252cb6a8d1b298e141c49a8921130a245c018801f131e11b46a183c7062623f4327914b0d0e15d419c81d32d25346ea2485e3050a584a5afc74b0eea60149b796b3052a41cc14286eb0dda39b432684ed07ba100482a87c121fe354497a949500224aec4cd89a11332269461683c7126a00ec6458b9516ae20c46738db72682) (ReplayFast.packedGroup 6 0x1e6401780790f42017c1ad83ff080259a458e839b12720c441898abb0f361ef45af86670f22512403584df0bd11e461e8879096bf10e421b95a692730ffc20096690f320e6c59186fb0cfe2e242f685e929f605441ca83a109be01aca39879104162aeca938efb15490e6e27696b3073524662ba861517251b167c096508aa717d42f6435b80be2c5456783b72e46017c56783b71ad6017c567807916461d2c362855306b6200a40ac3b711aa49641c386f319c50d6e02f80791e0a18ac3a58b1d05ba0b8c1ad88c92e6e2a9435d88572a850d6e02f80791e0a0b8c16e862b0e962c743278c8b1c2e496462c86f30bea52a41ad95428d8b01e402f8b230e962c743278799005e24644af88150c5a189c3fe8f05304a24e436289cb16be1e6c1298de72d8202042f086dc96bf1e643169825005e0f5410b90f70a0e485a49ccaff0f461e6435d8ae108da32dc10e82ed04fe5124a4d8b5e902b01e402f8b231cda017c58a8b230f3201e448c8939119200bc3d0874b159e2c7476b88152e6e2a9240acb23294651248398977005e1aec6c982110652038c40a85dd0b35364e2fa96389273237c01780790e96017c5678f3107ba24e455d94c922022a3249cc8df1192448c18a8a8d0b8e453a48cc799005e1e843a58acf076e324c46a8c590bea141cbe78919127218b43fe8f05304a25dc5af8aa513b21b7455d4b5f8f421e6401797cf0d7658cc1ea915e9273141c017874b20c124663138f310bda558c1ee978884f70c6c47485730aea2e645c986151e4508965318ea3149d065628082a502e2422c2bd972880bf01e45af827b044a0c9402f8df10f82266c4d18c8b12d6252c0ca89190c1e5b54316862b1caa14a42fa83ff2cb23744ae694e8923306545af805f1be201e43e089a51062266c64595d28f1f2b946af8af6832b1e3c35d8499044a01e40ca87c114da017c3ba95928f1f017c03c819514da08943e089a11a3e266463a8939172a266c645827b066237c4aa44225844a01e40ca8b5f04f60c94536805f1be21e3c35d891898170af450c49198f82266c6458e172f560dfc6ff478f8f82266c6458e170cfe58ca112c079032a09ec5368b5f00be37c43ba8b1914ce28bc4f78b1115f61f044cd89a11346322c5ca8c891296385c3c784990d765eac55091a11512443430a8611038a24642fa85fd0bfe16745b780c1166e047411285a90d0d24660e2899b191644344d288311346252c47f864b0ab6246448d884916de0bc48e5478f95f61b14b1994490c0e084445a8a1906e203048ac427b80be09eca2c8079032a09ec3c7860f14da017c6c94b558bea500a3c7c78f0d7609ec02f940092732c645888aed15ba2bec4ab846d089624e431e93b48f1f1f0403c81950f1e29b631393e920a909ee02f8079032a29b435d936f0af21f0c4cd899918ea12645aa860f04f61f0c4d1894b133231d4a36899a96ab29b435d8b5f00be49aa536c079032a4dbc5af805f14da183c5aa862d0c561bec78693bc96ab53e43e04a6d80f206549b787c10f1f017c3c78b5f00be37c4bdd89a51062266c64580791caa360465e95a88f1f1f044d2883113322d5c4d08b951336322c58c8ab716222b7457d8e830e3e23f440383dd29f21844536419596be017c6f8877500f2065430786270ffa1e3c19290130f82266c4d18c8b12d6252cb6a8b5509321aec60585299caa36046b586fb1bca009c28083b102e20a941d38d5504e2243c36885290da9302e3e089a31296266463a89a1172a266c60e8c8b1be22c645888aed15422becb0d97c50ada302c41e4b558f8226845ca899b191637c45aa83312a91404e19280790ffa189c316862b0f3200bc3d087bd2b0210e400a953b2c66146435d825326ea09f4809553b8bc657823c7c079032a189c307805f0f1e364ca2cc6bb280351643e0899b19165002a2ccab72c3634fa6c9cb5528065824a2c86fb08962d04556478f80f206543fe86270c5a18ac30787990f461e3c3d08b5f00be15e43e0899b1332268c63a894b1b26126435d827b28db39546458df12f7654ec6b58cbd0a0205c46b58c8b1bca0a94a9d96d52f8e210455788f5301509ee6458df116322adc53389ef15422beca9d910d168208148a2870f04f5364e6f88d9329f13d3639a946c9b2700bc1c08e551b2617d426c85190be25a443628d6b0df60ec47a693bca9f3268c4a596d5133231d44d08b95190a37c458c8ab7145e27bc5888add15f611b447e914b1a861a1c2ba9694a9770064279419580f21e3c5af805f1be21dd40ca84990d7652eca7c87c12afa564c4d288311336322c03c95d39b02395401395a98a0239542fa8d6b1916379415281710df625ac1c097bd0bd2136436a81d505a209dc96588af07ba600c42255939346252c4cc8c7516ae26845ca899b183a322c6f88b1914ce27bc5888aed15422becb0d97c50ada20f4886822718161a1c2d4836d27920f9c8db557d971e3cc425c83ff00161204a108017171246e481d54f9864a1aec3c78799005e1f04bd5899b13460dfc6458c89139a53e4ab580c11bfe513aab5c59d13920d5c1079448a9f32e3c08884b8a977017c5af81950d7649aaa00c6fb1bca2d049778d5f156549ae93583811caa17d42f484d90f86266c4b58c8b1be254ecbdd8d6b0df63794bde8bad004e14040b886d5054a)))) (q (q (ReplayFast.packedGroup 6 0x5c343ef45a585fa23844c08d7312a63b8c72f920d0e5a0f2c89f452b8322193c9208aa322b2601a1ecc7eb071622541ae974515be548c6f741918d7e1adc35c80530b4a342c0c88ac9153e2c7c1ec8ccb2a4a01d40d196c507ea0c6c4d988cb26710f660c886bf0b4a342c1ec86bf163e1ae455a8a63145627ac56497092a6a33f21ecc1910b4a1afc35c86b707b22bac35f86b715b62c3c6858b1f0896549457c92d90a56248a0c8c5a50d7e342c35b86b900a606445718ad117f2332c580846d2ae22c0455381a31c920c6c1138a8f12ce03fc93b4bf98d7e169468581912a6d0f6650e87d107b106462d286bf1a161adc5fc8ccb0d721adc327819115862a4c55f8ac708da184c97e8cf88323014c03a81a32f164f5456c81912b2e29f2bc5caf715322a04883940b990e5cda9eac3f508da502c53b8a9d06364f52bc4c6132b2d068e07483750ba6068ab81ce0706d93896712895ea7a335c407f93d1126d380654c8aaf062a3802a05c46d0c9e2e5a63fc44b19820c444c5895112462f1463f85869983112c1aa8353018207dc660530f83c600fa5fcc6bf0d6e2fe4987864f0d725e2485e83b72e06502c2b68dfeaf13582462c5703876e0f9467b940b99fe2b9267bc46d19ed4c3e5618ac1157e2b1cb8697cea17b2a7457b8ae908da15b485e52fd9c0a36728c9d19315312fe635f85a51a161ae435b8a1d0fa20f6403a89c3ae1a5cca1ecccd5138632fc2f985e902f246e47c083d9042a2fe4a054a1daf1616f24e1ccd51ede1704b0089ab283a17b497684e7237218340c28a1c8b4b4c3c86489c30d7e37c435c86b70b4a2c947db8ccb16022c5c5688ae308da29cc51d89fb154e3924be3831b12be2e54224843f10fa322c2ba917125f94896673911baf7a257a665cbbf2f12470a2d2c6bf0d6e1ae44e190c91be2332c13c9703159627bc5178a6715f62c443098eb90aee01d43b48afb0c2611b45508a67145e27bc544911b244a11244a8910d0b4a45c46588d55136624c470185b12fd203f442457038d7e1adc35c90c91be2332c13c86fb0e664964b814279832209e2b81cac319ce2e544da97029997470c23197cd0df61ccc66597e7887a5f867339362afaf2c3c58c8d5f15d55f560fb8de4af9f184c6f757cd95962e5c55057c78df6360466589510e662f1c72457ad80320442bcec3f515815e2e2dc9789997e5072bbecb010e662beab9fd3eb15795cf656e873315c55cb6576873315e5270e35f880b100a20043c4802f13865ca6b3a805ea61f2b247d68b189a73232c701972893871afc405880114da1ae435b871f1a725b3c4e14d39a61e37c4b9687b706362b2c5608abf2e1a1bec69c530f9be22b249878b1893871c7c56a8ae52a36388422589c312bd5cb6b96856d1bfe54e2b96c87d0f722e54468972999ce53ba6ffcad31bfe2a5ab91c8012e462012987caeb15f22b6c37d844b261d42f618d90bd1b395c8ea038ea0a83b17a4a0e85f2ae2f223c104570baaae3cc2b7cc96912f91afe35f800d164e5b5e382901cad7b2f2c55b56958a7e13cab49cb1b2d235cdc551568996325cdc550568180ce13cab29cafb170a2a22b22cb11038a2a22b1dd26711d157867508804aba73a5c56655a995f21c8457e55a7958e2b0c8768a7aab27021c00c84e902b617caac0d0ff17965022abec4b92afa043c0054bcd882e1064162818b179955f6b4d803d0971552628097e6aa43193c55a54f987662ae2a54d54109e551b6a4c91dd9e2e4772a2cc087010a1db2a0fc2bf06b14cae5648acd157e2b0c9958acaa80f150ca0f5401ad36170c25c87bd0b362824b18800b021a02ec07653e9aeb217b29b7c6590cb6205c70590ef0b553ed632b8fb4a52b13b44d451f7a52a20128a7c47308e249aa894ca6313d62c6ca128ac8a0c313b44ee46bfa0c2003435f86c1048201e4402880107ba4a548a787c11336423464591f72ed232f42fc93b32e1a294c894514f80f20034830880510020bac9b7914f03564ef6bb685eca6df1d8429f85f30bd23714607529585d64c4425c8bab283e002a935c31b280d488e58d92411591485e9c481a5035e04fa8fbc99b1916193c65e91f7248245628fbd769159a2d0c3278c8b159a292c8da8c670fc2065486f51a1a81249648afc0110026488a8acd54f2d912dfe2738b7e9b9b181c30485c30972592c8d8847d1b99453e00a80110026007467985f5099543de8da87dea0c3003440850558bea017a809d0f915e13b5e32b8b969d8f195c6ff4e6dae6e2c726ffc46d172f5cdc5cb8d9c998b1004c08807e96bf2bac662982a8c432b241db8ec68737066c310435b8a1217ca0d0cac11db23fa209ed0ff077a502202fc5ed0b3a06acadf400d80be01e41ad839b1e0a003459183ff0c4e2bfc58e864f14de5e1c192852910d25eb45af81a10a2a1c6c9ba9312801b00343cc8f0c801b0a2c3ac83ff001a04f43764de79e0a1d641ff91f7298e338e196953a873701e41cd92ca96bf017c5918b1516be0c4c55d867f2c665eac2ce9327151914a6645896b0a512d7e02f8b23162a2c7433f97870b3a58ccbd580c10d762a3455281c501fe089c94a92f88737017c03c835b07fe1004b34839b2e2524ee27686c52a422d223c8c4ed12750e6e03c805f06b60ffc20096690f322c543c88af1073624e66af8b228f23) (ReplayFast.packedGroup 6 0x4212b17d54515e557fe5af8daf2bfe58ae08d87d90b925592802d0051f4957fe6d795ff2e1a5b3c2f6814320ad57fe3ba95a4a0af17e457983df0636340c1db9056a85b02d40ba80ee9b5f17d4a168daf28a150b62fa982a9f13173404d4daf8bea5cccb17811b1f121f642dc91b9285a4da450e8f3308fa34448fe850f0c1a060cb158daf26153e26b1791b92bfe50b42fa87cf0b923b845608e551b462b2c379973329363354477832906aa1ef4976965d1f112e4618887b717220d52ad2d82118b25692b17c7750bea608477095a497932ba454e8a850c9e2f22affc5f5023660ac2fa87750faa57fc3e985cd23725c445608ad1158e39546d18acb0de6526cb1783731a022aa2b17d1b915260de423c8cd50e3e085447787a70652143cb175711a8a25aac1b99732ad5743e4b48caf307be29fc0d08c87220d57fec158c5913a6292c5618ac115a2560c56355a593a6292cad28ac2ab6b2c5c54e9309162156965689583a60e340aabccac115ca193c6ff556995d22c5c5598a9d2af22c4285ecac715b2193c85e555195862b9457b9049150151d62b68eed88da155c77652f3a5e62c6a823caa3159a2c6c55c90472d21516e5578a99239e2beaa00cdc524494a063eb81370bb1489600c96950be5488e577943b2aa1415603a8a9320aa5daca155217957a2b8c5538be1151d465e8248a7ca0ab01d45644dcda32e160a6c6c6f51b1936c658b976b1539332e6b58b18933f4964564495d99e62c6a35fd7491ca5046e08d8191244515de55c8ab3155655644ae8ab68a575d642ca44b9933e4d02187d7110951046e08d81910d7e12e429585c5177e470c2bb830f0d7a51d49f6847d0b2a166c6e692ed23a2512433294012eb64a04b5445778d7e046c0c885770d7a55a22bbc6bf0972332c295c19102361afc29586bd0972173c2bb87052b0515de5668aa315724bc472985f50de600bc2ca452b8aee12e4295811b0e0a36c45619257155d36c63829241157e2aa4563855720aa1c7c6d85055878e202482a85f51cbd41569f884ca9b6338f47414577897214ac08d819115be2c4c55c8afd159a0f7c1de83150c9e15dc38f8e8312be259c64988d511d25ef44188f7911fa38b4aaf978d0aea07fc5e6457795721afc57e8acd07be0c543278a6b146627cc40088090f9a1f2c2bb88c911be24149e08d6d151606dc90b80431b6243c473e45779916385c82a96ac8a57046c0c88c1f097214ac382835d24ae2af2295cb291572548c29583bd1f4a17b44d8814328b514ae57e8b2913e628cc5358adf2a4615dc58944b98236064435f84b90a560c3c35e975b24824892187c30f0d7d49de5608aad25e22a5a912cacd27665aaa76bccfd24ee1c149208da3158d33f667e8ac089731afc25c86bd244a3b5aacdd2292bfe0d749d94c0f8c9e303a76bc1910d7e559476b557d8896459aab2c5ed0bd232fcb004ed79dae4ecc1ec95b4a8af50ac60f835d2e9d50ae0018b28a5e72bf457792f315bd49ce173823ea44b17d408d97329f131994a0e85c11c1e150ca2b4f5d8a2e1c7276bc3d91a7333cc5944c0f95de2a8c5458ab9179308140678bc88973064408d91db06ba000a13cce031a72546a11dcacd15fa2c84551951d1dad046e08d86bf032212e435e837304f249cc11d859500be1f2c402423b8322046c25c82790d7e1af41b99273047659c21cbc32714421ef40f78f8684771afc66a837304761af40c8879b072e303c03f80830102096c8af8e6684f31afc25c86bd023606447c48ccb1be23d74a15840b04f248941c5542b96522b8c580958524493e2635f83730d7a06447c49273a2b659f401785e908aa1c742c9942a9f131afc35e8ccb06e606443cd8c0f2afa0e5e36e832901c60e5ca244c0f9356564c24a44b982361afc0c886c30b9e12e411d92730e2e00bc3cd97ab0b2a166c02785f50c0e038c7c483b1181e27a4ad28ea19d422012607d5930ace133c6ae84350f7a17cc6078eaf28b22022939ccd52aca10f4017845708a61324379871d057e0af40d18e2b131e244448f88ef0c9e19c407f831b044e49cc4a855658b9e5db42ca49e98082020c4f444b982360644ab2957708160d7425c558588161c84592556583221b0cab2802f08ae114c38e82bf057a38acabeccd52edd55960c886bf0d86173c2cd80e319aa5dbc51c83452b3d52a657694a915a554d692c8ac6a9532ba4aad8ae4a6233c5c63fd60316211b868ee8aca89732c8455195852f65046e295811b04771afc0c8823b0d7a0c3e50e87cb100a5c8c40093111d620bac97a423b8d7e064436185c9097216e4799941d090211f472c87bd0f9a08ec33294a92b4908ee97689c882371afc11d83730d7a09040c88c1f0a5628742e6811b06ba570a0b1c44b15c5046e3278331165227cc5198a6b15de2b7c9d98b131516112c3ef83f5063660240b18cff0e221fcc1d883c1136626dc63f8d551db6232c4a590450b161914115811b06dd08ee2958191047655dc1ae8b21165227cc5198a6b15de566c551423b8d861afc2e485b908fa120479984b928ea33543de941d2afa08ec97686e10dce1014176830f27ab0ad415b83589d432004aab8ea0a5fb49645604c1faaca2b42295c1910d7e14ac35e92fd15822afc2258c1ea5fb490493bd3b32ed133f69208aee8a5706442958bf9a36a)) (q (ReplayFast.packedGroup 6 0x15b466997cea17b0b4c85e90fb0c1e55e4ab083751e8b1adc7a25561adca0c6cab05579af9e55e4b7250bd90160b4c316862b1bfe3c44405962b217a43243a5880308060b7417193af2a8558ae40586b721921d2c401840305ba415e42b87a89bff58ac5594cfd8d7e2ab467e83b715e60b4c3078ae51f4a26c446a89b313b62ba452988f30fc231648b88503108a35544578873076e232c57983e51436276c574905706365d3c25283871b6a07649c24cfd99fa2b944058f112f163b5c6ff57c39b961bf426d46bf8d7e5f0ac2ac6b92ff1614ea9689b2aac315b444288e9116626c47cd9560b0a31c1459455619f4a2b8a35fc6bf0c9e426e84d8aea9387004400a80132ac114463d785110f511afe4e186bf1591613e6f08a8eb08b004400a9844b07b202c3ac88029387270cc1e41a78baa013435e8fe10c7606c40d38f4ab09b15f419d584b8e4260727fdcffb152961260088015002624d2c23cd7d25656116009898ca01338b419d81ff2011380656a83b31c0155e62b68cd2a4ef0adc3d64ed78d6e175477449c39dae0cc44e1860f062a49dcabc96e50ada21fc85c89b31f4a2c5ab72d6cf18b155e618a860f15e6294c5728ae913b631647d2925907ca17d428185ff136626c443f88d50aea557c86c81431aaa17c4439853d028e062431d5277a19218ac316833124ee202c3a588032af215b4b725579862a262c85c88bb209a2d044ec82dd0de62a7435c87a8a4ef202c3a588032f16100c16e92770d721adcabc52778f521ebc37985111eae49dac21c57308e23bd2c20c8790949413e7f7983f16de413c0688584b07f1c241038bc2b07b0b4cbe1cb1515e242e4567574f87ea5d3a0c9c02503254dbe3d9936e93fb008c4fe55ff878e57fa2d2c7050b490e0e37b83828ff713a43fd56b1809a5ac2abfc7eb2afd5e3e196978ea5670244959405b8656016ab0cc6632c3156163ba95849f974d847e54cad8eb6097432e8c27195a20043188ca10d52353c17186f12af6142c9fd54eb86d2041408194eaa6af3ff49ab4b2d812a2cb2b3bd6770b293b7e00a8edeabe3189caf853b182b24ec23fdc4010ff54d36049934c9e4f4d2479345778cf615da4f4c02913d14e4630d939099df11cc6775245804a4912bc7c7bb2f1d39e61928e789cc7005473152b380424aca0f0c66103c1524e0059492a86f089ca1b405b851a016a8afc01522bd24ee315893aaeab164cbaa54d98cae5362a09c01b2825369e1898da6acb31824be1502380ca408a68dc7631a35561633d9584a98f531c5c45503862a540aa51d4a31efd51c60d99658a8c70c9ca314fcb857e51c2293c6651f9513de27b8526ab431504ad044eb811213aa93dc4f724f54fde19293f6a63b10c498e5361857e4d82c19cb6f1aaa2cdcc198b68a48f0f8c0de9246b077153c32158398122024c20f58378c2a06f432258338e5a08a434157258e562cda42ac8b310aa16ac30884dca7e70fb439f87f49837184c79d40a381465ba25b1c7290c9e4e7c38485570fe2306c5b189b5136e283c5238a791306252c0e287850c9619247cb82f5209e4fca5b1c7290c9e4e7c383870908961fc460d89b313623b444838bc521aa3dc45b15197ae4a2b648cb8aaab05f2bacc15cb0f16362c64c0e8adaa0a30f945a290512abd4d2e2de934b0b81609e5728dab14fd3bb65798b2916022c7c58b90951dda2b8ac10cab915162b7c5f08aa2b03b1bd49cf5569aad22c3a7cac7b11f2a1592aa8d551155d606e5748ae5155a29fc8918c8727813d267a48ae4a197432c5745815962e2a3c8f48aa7281644026d7c801100a5c4c3ac8dae89730f1c11382fd09716036b9b8a9cb017340458b580789222fda6dac5751b693b1e5448a7d1d8e29dabfdc1f71c595fe61bb87daae470f94b9157f7901e3d5abfad78b15815f3e87c8a84a24b29fc1f29125203e32c2ba3d3b30bf25d1abe6c4d509ae47d42a197c7aaae2022bd9c187034a0732bc5c3df15d22b9453f91012edb321c6d5576b86ea1f6244ac89515e55d3e465831b1e4a21fc1c384a503be08b49c25723876e0c54aff56918c9e232446688cb11d22e544d985730aea5f2465b8f1f17254b6ea05946485a70b4c96d96910bf20b4cbb456ab905a2a02b48c2d319f9597667a8ab8a8af340455a52db958e49045895233955a42165a18aee85a70b4c68590c89b5f172497a81ab035e59742f94cdf89b217ca60fcbaf15d90b4e1698cdf16be236460f8daf28ae0ddc911835d2c5d36be1b983752d55337e169880f02361f5246ccb0f25b62c5a169cdaf11b22d7c66f89e7144e297c5748ac7162e0f941db908515660b4c03a95ff06ee2a12842cb1706e62a74b9b92331191337e84288d91b5e5a44b158cdf15e55a461ba95650bda17246ad85bca1975a44560508591b236bc3ba8b5f210a279c5138a5f15d22b1c58b8af70c9e0f942b690cb15660b4cad2c87f221d432e1ba90caa10b5694842962b8bf25ccaad2c37306ea5694b8685f92d2123666d7962b11b157fe067887790ee443a46ccdaf2bfe2b1c58b8b0f0c9e0edc5748af70ada17b40a1831b11b23c92865ca85063623a4464909699bf2b044ed8a5314362ab418a83e50bda050c66f925711aa1c3c38889b121963e92b88cfa51ff226c2842d62f15822b945568315076e0f9465889b111aa) (q (ReplayFast.packedGroup 6 0x618c2fc8d3b0ada42145448a6715420f241e5892d237a169430886150e5a3b44be88b36a5e71c848de4cc19be233043f38f4b944a3d268de8a9c99831f9c58749299386330449493f128c533064e18373047a1efc35f8fa7064a2bac5748aef15da52a439086bd18e65f2c2ea886912be25fc53f8b6b0f02071410e82ef04da3d24c3049298ada270c1b9823d0f7e1afc7d38df1064a4fc4a95835503ee0844c468e7900ce055ca70942d03963d2c49493b325e524a61aa80c1198216144948b871a76319c58c4cc1998258229f8c23d2a25412e5c4904aa5870c7c40d4ed79f4e23646d187709c6f0d441d64db1961e36c4589423d8f7e1afc4e18325047a1dd47468e371a3661944058d0b147215b4b89860f0c5a00448268d5129d237bc49689351dae61e2746c3250cca0a3474694e50e9a004c0ab83ad28f64dd271bc9c3047a1efc35f8325312638dc9688d15047a1efc35f89c3064a624c71b93f102b24b0a9f8d2d1064a3e0c0d983b11d6a39749d652d182b224ac9ff85f2a5871024ae68e61075131f62b68c7c9f83056420480112b9a0ea49b096509ddb036c08480be9d1b1d3c14594e4912b25340408083112938de3ba8a392b4a2534040889580fe5d3a11ec7bf0d7e270c192823d1a3628e4c2b829330be00441ecd15f29d21f7a149cd1b00263744b09423d8f7e1afc4e18325047a198c33288d9101e5dbc3b88159052651ac1c985f907b222544958c6d1a2a3e0c204489582b20c949ba834d09ce02fc7de85f287b315b4a6693770182139c41e85f31246183c6068c7519f2613a1c9d7d9042a0aec0a242938ee223647aa85f91dda0f64746423d8f7e1afc4e1832505260a341c996dd03ea225411e82e705d21c6244ac7bf0d7e0c94a9583d107a64d845ba8e3728dd1dc644a8aea87271efc35f89c305260a34106820f25864fbc3798f5d0a162ed471b85ef02ae4aac6a38f3885271efc35f89c3064a0e4c149835306b20dd4a1683ad18da0a1414584091f82021c03f93f10ee2037c5bf806a85274dd41e884e71f825dbc0ac8ba30be64b4414943938f7e1afc1928393042a5f6415e82bb2c8e0e9a1c9c7bf0d7e0c941b982111f825dbc0ac8ba330460e4c968863b05263e0c9ffc4e726e92e8e38e8f5d17450e4e0ac832528de60442f9839309ce4ffa7e0c4ef1c761c747ae85151efe430c7e0863a9c7713bc71d96f5171a58fc7b758958c5a3312c49c7bf0d7e38e44e158918ada17e4496588f864a40ec0ac8fbd1cf20d3405f588da6ea01ac0a88e78b117340c5c889b0a9532baca548aeeb113321c1b658879742202cb8998752929621668d92cf2c265252c41c60f1c11620668d92cf2c263542bedcd1b1012200420090ff252a13b45da97db0de161fe8f18290b0fb0f9c17a841cb0f7155c9928784af5311c4bd44f5188da3d42c3cca8b1742202cb899875268561de55c8ba110165c4c87f98758c5a61ce2008804b0e30c4c69e586f8c2a1922c36c1e3047d61ae2ff85fd264961a63c08e93083d619e38585fd1cdd61965d0880b2e265154c22862d10095f4e4a389810f0a0bd420886190c2e2cdcbe99324882326cc4c08947082219223fac1bd0c9110463fa84110f0955fe1f5957eb0c7316c6128cbca33b45f4521504f991630748274ecf81fe3b3c8ce9070b0c3010c090562d9dc61dfc3908aa0a43f0bd43c05085807200d401b92029387270c3df86bf210a2ad45568ab315720d7455e921f1a36615c95490fea43f17e4b1650859386421490f52a98802584a68dcd1b065a0564954561382ae24ccc2f5085938642143df86bf1686584ac2fc0850c5a6174662585b8baa026e35e809aac272c4cba283c71abe1fa459086f330ae616cc2f915f0ec60a2c68d81592c25617e042862d02ae6044499801d30bb13bc599585b87fe10048af4d1b8ec60a2c68d866330b313bc37858578c564b3c2768761168e17cc8dc8f5d07421bb2bc8c64f0d025a2c239979111e151561ff9454ad17193c673868120c611c4227521f91b2487c680968aa43f23645798b290bf2487ac14d1b91eb95696276874d14722ed404149c393861dd4c2c89c32b4958ae1968f8323c63acc05f55a5ac56615cc148aeb0c9e0f1c5748a1b14a6276c69f83131a060facad28bbd0bfe26cc2b98575117e4022c2cca47139e2ad45578aad1566560c55e55fb919624c46b3934106d257ec2d55857ad9e34fac14d09b0ada193c68089e7144e297cad2580b8fe61fbc1ee871f1fb5569618983eb2b4958aec058af293871efc35f8ba110165c4cb15862d138643fa362c4ed30521b12be7d7bd13615d3e0088d51308a0054009904d292a007c01d9582ae8f02140ab85ed0be614247d091b90c1a0eb40c193b12dca13cc00d8290adcb13bc146807eac57202c5d088051a1637442008011002a24fcabcd4e91ca95586137826b05b608fa6c4c1c51b56362497c46bfaa0a1afc5af4dff8a3e27f235fc64f0d7d33f66fa8a888d7f2d7c35f8bf915862b045638a4b13a654e4169860f0eea5c344968a7b19fa2b449838cf899fb183c76b8def157d1afe35f8dff19f943ee7038cf89eab0dcc7aa50bd97322daa6facde11bea36aa6ffc2d3217a183c6ff4b91983a23a468b8b909bff37fc924856d06363bd423694049bff37fcba397689bff49246ff8c730baa) (ReplayFast.packedGroup 6 0x515c575413f974608f4a0185f52c365594399860f027e1fba821c23d0d723e245d190430c1e04fc67c5043847a55942fa8fa10fbe1bccb598d3f13c340149fb89e112414016195911c9f0f0864ab04ed9923a156a748ccbb0c1e33e45d1813f936e252c1f58e3b0bf204fa71dca7f155a36c61e38bbc997716e42de947b09025942659c5b90b7a32fc71d4ba395d2279c5138a5f150a2acc1f583132bfd0a8e17082e7074d04fe32281c51a7e29e2004cba3001204fc6d882a315a247a458f8b29154e4b6c54742a3801204fc5d182d30c1e5b1c4d989b9119620c4139835d054512f626a84d30a1a159a19fc80f0fa50a8e5879709153e5194543413f80122e8c11e85cd054604fc5689571163e2ca4553976129ea0dd4b9b82fd044e0ec466a87d9119223343278c8b18ae2e5470b868704925a6c23181f71c4e535209fc2a3047a17340048ba305a6183cb6389b3119641541ba87d9027e09ceb498acc827f0cc4b6389b9106226c44b589b31c06232c768813f0e523a4425e83f5197632cc3278039067e5a2437a8bb31b1a2f0c79a8273248a401219fccd5067d12f6bce8ed9196504feb848a9f15920bf480d841d01ea06dc2df84bd027d0cfe65d864f067d3a4623c8a92854700245d182a323b531961ba8c64854708f42e6877d17460024169860f2d8e26cc46594ef136e252ca15970f054617e470442a395d60686bce81a080132e8c169860f047a00242e48c7324ce0a8c911954b2d8e26cc4dc88bf1196380c4188e9124ce38b48248cbb08c616fc07a94329d232b1c5748a8515660ecc69e4e2daf3a29fc556912315812d8e554913d14f10a8e35e8f8880132e8cabb823d17460b4c307800900a2566c31286291cc61dc446c880f048233e44d98ed11db6380ca0282a319aa0dcc3eb87d50b664234225864f178a385c0fb89ab01020ca41a983572a820604060806b0b163e1c89d97448013203c12085a10232173467d88d92b361b2400495768547488c82482a3232e0f945b14e1b96262b648bf8b109b230fac4b18ab28823258c556433f88c616fc085803d1c2e26aa151c729157e112c2ab864f1c3610449cf89b7120e1c1c384894b2e9e12aa004c2a315d6276c50d979d15de2ab4560864f19661ca4b88822b20a23a4421480af00110a8e93382a32d8a5c2458d8adb156a26cc4db89b90896155c45f8907129620c432484ab2086611a151d26705462b341ef94f914d628cc4f98adf15723e94327844b1d7226cc4d889b9067e232c418934120de4b1c59b42a3a4ce1ca46c88fa5136626c44da89b7137222fc46589071c0623544c1894b106238b4555844b0aae410c25582a32e9f4acc3244e2d87ca1ca41d99051070e35b46d38e2d1e7a070c0548d7f1799364639489d31426292c55f8aa90c9e3642b96cabf1dba2a4ab7acc4129195b7655f8a9321fa29ea824d709150e2ad48248ac8a0bf2bac5768a9720be2ab2b35cb13162253045594ed785220eaa5d1cba31dad59466ad92358be648d42f6559b8ee237c4ae1959b081660aab23d7b90b8158fe6f8982eac1f2c44b2290250c913a267448aeeabe7134c2198e9aabdb2c445908add151243f45505583ac1e3662458cb1908f22a821b7c7810efe0bec28e84db122a22c41668bbb03ba0dba067c0cf252d51ee2dc85bd086a38ee6ad85f2974708f471d832519aa1ef451c976f302605649688c550c520044955828b028a4dd41e884e717461bb271dc771047a23642fc8e3b0cc61994bb7947b12563e845c4547b82b2315431493f18fc600441d895eca7b70af410d53af8b7232fc2f44e3b9c7629d404c976e9c7723649d78e3aa5e70afc1ed529f857e2e8a7fac6bd0fa536462258557273e1c1c38497d31da23b6c4838bc5095607fc02393db1b213d2e0318a969387184cbd143c387863cea122c1510c1908f63df86bf047a09144e18cc18f1e2bea4e1d8871a36615c44ac29330be5252122c23d15ee2b941228d5f15f5091611e8b0115ee2be45728a1f14ae277c4e187bf0d7e5b3c1c5864f1d1a091454c88f308f2089cc04873f125226cc465925527921edc44a884092535fbc67c424595f22b9457b8a1f14ae277c19291f1048a368a44acedb10fe160c18f831d253d0916327870f0e2209144d989b11db64a743f193c90762210498580c1112a162443f84451c25225646587b70ade206c1159254848b0fac3f88cf90e7e5fba11ec7bf0d7e08f44948245112a6194bb38af2912b24a411e87bf0d7e22545d0880b2e2661d40088013002a41346af893e912b09144948775047a5f5cada8da30df63edc4f78a672b0509164e18929047a37c43df86bf064a309444a8aeb13b6294c5748af32e5a2bb412286fb1caa26cc4d885fd0bfe3b44701896b1d061f844798c1f07622104a9588f503ee0a7433b4c2590163c4244ac23d2fae270c494823d0ada0dcc3ba8df10f7e1afc61289e7144e297c58b8b1107d61ccc37d87f11fea26c418f831d12d61f7c3f093c911e61b3c2fa86010762210426c93ad28c6206c2108894984b368c2b68df11f6e17e4c454929847a37c47d38929184a2bac5778aed25e62a5a612c929047a1efc35f89c32be651ec7d38df11e9651ec7d38df1064a30941ba93f12b6530962fc856d19820ec41a9835503ee03046338c250b0951ee9d9966aa7e3))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf615e82189dab2bb45d68aac9d9b2bec5d68aae9b5f021404482e51c6a0ebc1d3966f04d1320e15992f30759303e16e87ae97c32e24143827d2d1e02021c5c38b15f12f26543835d15151206966841885a708f40ab9811126601fa11ec085010e6172004c23d0012189c1698bc90b92592c2de848108fa39644058ebf00160ffc68d981101de0caca899416979308f400486271792202c5368daf0fa52f2611e80090c4e0b4c75f8ecd30ae37ec5f08bc9064a31943de811119062fdc9a580ef0a8617cc0f48f31072a50b41ac4bc9847a002431382d31d7e3b34ab291b901120c2cc2b8dfb17c23b547d385f51dfa53f42e6811117ee118c84d8c0f179234047a54be1847a002431382d31d9a615c6fd8fa71d7e55942fa8f372c9632cc5f08efd197e121c1ba8a210be60e54b9a4f378b9a1f2c088825d0a862fda77ec6272c9616f4231848701ea5cd41ee98191f5e53f477e933f1b46429277ec31315be50c456e4ed58112189c7c48cb300a204445fb934b2902150c2f980ef10023cc41cf87cf0f7a07bc1364ecd847a002431382d31d7e559497a83ff1a363cc47d38df10e3e0b94b1f932f0c1a142482a84630d02257c70189812f7a5ed275fc087171e1004b0994589c77021cba34e379f4205125f0c6272c9632cc2de84872fb922c655a937915790ac603380650e3906864f78a2f14ce2dc2077c041007a1702065c98d122224d44c2891f17c22482004c0cb05a6183c004823d01de22c471d86b700a654dc67c89b3119653bc5af8e370b9a0dd467c89b7129626cc4658edb1c5a06842fc82b1089606dca67858a9c7731945af8e3b1d2360545684e3b96be38de8658cf91366232c4db894b1c5a2e8e2fc8ba3201938b6c068ac69747071415848b1801203bc11e80cb05a618a4312860f0d72306423383730b9254dc8648cf9137220c44588ae914fe20b456048b180a23354ab081f716be193c82840ef847a032c169860f001203bc233957100ea4dec9e28a9288cf1ae47c440efaa962e8c67c89b910625ccc2fc8e2c8197002406586b7047a17243ec80ef064a4da41ba87bd2be6120423e81f3197637ec3338629002607a4bbd83252e86054422341f3864a1ef4802804102b24b443149439002202fc1a6844681df03bc0f995692b5604fcbb34447aada0eb20f9c23d0196172400486b70fb203bc1bc900503e6183c3128629088e3efc196815902161ef42df80bf0c9a118c0608467163e2a9c7668abc88cf604c1ee8e3727e217e43f98a97254e2ab2223c66309de56443a792ac83e73dbc2de969b2fb9032e22395ad0012111c23380ef019622c411e8dfb064a1ef4ab28cb32372320c33381e903e63c649f787cf0fa2145c2878ca58f621e9c16f8308990710e421b90549163183c67c89b3136e380c4a58c8311622bac5768ebf152d320eadd8b0e916317e471d8645038a591475f8a86888f119c11e80ef01960c943de864d0012401451c90430c1e1894314844715e62c5c4a68e912949111e2238ae914fe61144c681c507d633e414589b919060512223c8b1088e2c3c1f58a872e9232943f944479daa289c52f8a85286a2a744c28cf9008a112c04f89b31dfa3b4476d886b120e111c85992e11c193b562fc8e3b19f2089c4d989b71db6232c701894b24aa36743db8f0f0b053a466d1945305161bcc0a293ff0dd938ee76a8a7691632b64b048ed514f9119e11e80ef01960c943de864d001217341ba84672b5a5d9c4588bed961e357c58c48b1ab6a17e46d198090df61c444f78a2f14ce2a8445882270e7e24a44d989b111962fb45c849e195b65cf423c8a9488cf0c948028a392086272406d95288197552c07780cb08ce2e8c82f80ef07d6340455a8a912e7e2adc11387f11c0a21ba233c0cb01de417c065823d0b9a119c5878ab31622195c8244467819604fe2fc9402819703bc004813f08ce276c5298a1b14fe2b4c55692ef07d6032c8874467847a2e8c233860f2aca3e844f04be186262f824f0cd0113c2368c37996b2827f002480280ef027e183c71b8467152e4f145564e37953a4f1455944678bf20fac67c87df136626c44dc8ed11c0620c469f93c93006283c55a8a912a422aac387929d1b3a2f142338e0c827f08f42e695650b7216f48dc8cbf02160434a69803d0be6198c0a894e681df002411e80ef027e2bcc58b86b90b923064aa2413f827e08f400486b901de172460c8f891d2124ae37d8ab6827f08f400486b901de172460c8f89200a2e8c09f860f0c4a18a42da9813065a056400883dd05c60eb43f983b10fc617e471d45b59f7e044479b413fa8f611445c48fa10b7a51ec228810f30260cb44958fc105c60512077c0090d7208f40778af3162e56b46d186f3027e0c9460c837319aa3e248218a390b6a01444a695f12ac205641a880be827f552c077c0090d7208f409f832518320dcc7c48e371bf63c64108820d311a019c077977b06a94156b0085f29c6f014419287bd19aa28e4ab081f72086183c31286290b6a41544c68e373089415632690509c6f056405f828b1c6d414667c89b3136e3b444a59051178a2b62828c5f91b46190c32286f30a920714a3f9342a0870c9451c8cd50f7a4b44ad2808100fe4bd209fc0090d7208f48218f89027d412618983c707d630fc64988e9309a1f8a09fcba3027e) (ReplayFast.packedGroup 6 0x2403d86ab1c72086c174808502ae118496e813f086a430c8dc8fa10522492a09fc009043601ec174815703661aac71c845f0c1e1a7c7c8871f0be21364ad687ef136225ac60f813f15662eb458842e98d56117c9bd82e925ba004488f8cc885d31aac22f801905d1117e2a085450d3d069e28a845e80f70024bcc80091c7201ec10d81a719d236344ee815708c201fc27790c330521ba401786931355363697b875f05161bc42f384ef253e3eba674c009034e1acc71c94f315722af455b8a9107d63632174c63b296a488a0d3c07b0436002417481a70c76488c9bd98132969069e17480091c72086c0ab81b308c24b7427790c330523e8437483a90e3e002440787d30faa13bc86185f50c52183cc0c81a708c611fc2ec837719d215b42d5892f126230744d985830fde058a0d3c009034e504a230c1b1036658aa0d3c6290c1e13bc4d590c30bea144c23081a719e60fea174c07b0436002417493c5010a345488f937b199252d29e2c00900f6086cafe815703664f14bc793dbb0fe0eba9e2cfa7086a399c861539f8ebe0a2c3788cc909de01029bcc2df05b61a8288fc2e105ca1a8203dc21b00120224bcd85410a8a1a7c359807a9f3f5ef44d88d0c9d9b2c0455e93c1151d351688f8aee94eb055c91a4a49850a1c5437549dda1fe457c5a043d993ca13bc4ee421b8012086c330865d267e05645c4835b0be646e404484df1a890d6e0ac835b1711086e004821b0d5629241ec8d2f2a1a002410d86ab07b20cac53a8a489d1311bc5b44e739f4217b271dc0671f3d0f66004821b0d560f643a991db0d3e17cc24494da87b3086c52480090d564dec0d781571c760f7471c83d90be617b4188832d0bea01fc21a869f18761c7cc0c95ad0fe23b344d8856d24a538ee00486ab0d8a00249bc937a9b9f46e46a2c60d052206140a24a6186562e7c004421b9492543c10d4391889619446a2421b8012086c32e8a611d1205641adc35b1ce5086e0048e3b0d660e449cf832b0036002471c83d92f2a086c03491b91b9d4e7e0048e3b0d660e4419580091c720f64009979527b64bda71dca4907220cac0048a75a6f60f6671c974687232924aea8009149238ec1ec8f190be617b428484f3086a29d41c843d980121ac4524939f02ae05641d083d91efe60a45b3539f80121ac452485f30bda142427798290c1a55ec0c193b100fe0f6607783d89c772924004937b26f20ba40ab80091c7238ec2f984352f1d4de60ab9378a6f7488c6508bab0d414de60048e390bda17cc7d0850909de183496e8183065a111c9d84f1985d61dba61ac7230dea19444b7c6cf12de1fc253ac2e70d5129260048a490d56604453a913b18065e6461a4a759492604400486ab267e3c643a9869f091229d4041534b95ca340c574533f8cbe1984abc8d589e33604400486ab186a006c1958d2f0026055c8f183a9075e07940f586a5091e3c640c285ec9e330f6c78c837525df044c0e781b49e333d1478c4c35b02200243558c3525ba48547c88435166617cc3aa81510d42183416d85170a1e1eaa96ec03f00821a9290ac5e90bda055c9119195886a010261ad811242a1d247c089e502a230d27c8d1b900121aac352869f0eaa38d414881571c72598a59dc4891675298653080089d132e24004865f0cc219748ca92ad0d664b82524c00914923a24c0898291ede44ec96e8f9125dd4b760048a49302244ec7b78e8930524b74977ca752372596ca5a843b0a12183499793a305214b76c0882d325ee4a0600a801301dd3a265c485ed1d1244ee32f866101dd3a263de832b296a5802524c00914923a2432f86613022020a744ca4900123a24940981122761224020978f173d44ee00492810112021c89d95c91ede10ea940d8291f213a2652480091d1244ec7e6c089010e57242f44e8997121d747bf8fdb0105292600498111492298632f8661255a3dbc7e6804100524b72524c009149260a474486b114c24856c0882d325ee00540098041242d3a2652498290bea48a4c08800905a64bdc00a83d8949300249778a490d622986174847f22750ba6352869f05d21dba524ca611492123a530d2ef101e002499f968f0f7a17b40328311064a48540ab94e11ea600549a5805328263a245309280a6971acc11a86a4a67f44ec00452efb02200241698f7f07b21ac490b80411fb61d7c0095217a9625a1a1ecc48f2d0e1d7c00983d8a32b002432e86610cbe2e242f49607255a01047e39426a30b11fca09511f8e462bb2851d0a3162d08de350823703d64614a254e899d12308c88f8aef0e462bca88fd195223e2c5a8cad2170e466082744ce89184646545898af71566570454e51959846485cc10945b0ada340c8ca89b2a5c32e242f49607008200a47e384d0a5b71f6425d826ca55b198432f864d1ab2253400e8985131a24d4391981ca4471a9471a869ea3b714fc29d869ea32f1a842a186a4a2775e3c3de511d9df65ffa865c40107fe374400a80111aa25ffc00e864f0e0a46f225cc40107fe0f7487f8dd1002a00446a897ff09720072859d73d15b5429629d84cca1370cacb7d83a7075e0adcbcf4c0fa556303c204505f8566051282ac6570da141467688fa8a087138c28c4fc19a7e2ae27d7c447028a0cac0404f43956a3d0c58c4f4b810233261968cc89e6f0c2415682b7074d)) (q (ReplayFast.packedGroup 6 0x16c47b298431dea24c42ba894725362e4a711c369190e52ca030c0610f6e47fa6f9c131144237cc61292671c4620143169343209a5254a0483df1d2b2e1464391009c47100c3ff81ab0be63a5491a4df3826251a46f88df30c5a2014b0697289be735449a19849292a5024bff831b00c128865d488030c5a100a098c13128d23c343ac983d05ba144451085d319f65d64b3b4a21826251a4786875904ba60f416e85110d7237c40428a210f7a59d46f986f3240a3abc7fd80c11c4638d65438b0f15f236245644e239c4649645614e239c463b1c53d4e23862249645498061157d37ce28887ad005e15942ce85052d3d28866f9834f1c4659d42ca859d2d3e1f4421c808109e655045104e239be65d64287c59d2d3e03b421c9680869f4e7401741318262200440183ff069e174c91d8cfb1b5e4744baa8ecb0b290d3e1ff8717278a173c3e987d71b5e1af4b3b8379069a0d3cade944882630bac17288050c4e143c2e98daf01ce03743eb813119f61f4c91d8e230f7a1b0c38b802f0b2a181c2f18567099e3ee400d832f2a260eaa711cd5d0e2e1b0c017966d099e01a42b34daf8fa64a4c2cd450f85ca0bac8ee850f0f7a36bc2e787d30fae1c5c01794b9068a166a6d7c50f010a1c7c1758e3505be0b948ee88050c4e125402887bd062220143138daf278a0c94195857701021c5c711802f297210ec3e885e704ca510c1d54e239f4e37c4028826903ee0864a218065075603b42f1859d087a19dc4ad88c5254936be3078daf064a388a99ed33d075536bead1946d0475143e38f82eb05ca2014313850f1fea1c7c17582e523ba1c5c40286270f76143c0288569278a54ec1d383af0bce36bc6ca93df26e936be16f82eb1b5e4cf4017859ca78b3e9c30786271b4b4964ad1450f9aba013c38b82790b9e12f401784cf0a1e165213cc7bb0c9a183c13c83a7076236928eeccc91be61ef461080b7017a5d647fd4ff58b9e3fd27fdd6f30b3915de2bb8ab484f3568c11d83b704f108ee11d8b1a84f3477437b8279150e2a7c58782fd038a61a213cd1dd2e9a09e44c08f1b1ff54e7e3158caaa2f7322c2ab917aa6b311b45a58fd10e5a1cac498894722d644ca949c717005d314e3158c529c7b38f46734e23a52637c47d38e23153a2a7c5508a9514ca2a62711ce2326b22b6a711cdbd0aee257c6458e22a6b32c645878ab50aae3a048e6877e80c311b411380ff00c23672530c6ab14c14b6e3af9358a0c31d7483052ad891e488a7a9d1db086a488a0d3c009034e00ba7a5d48713913c6627791ba9daf1d7c3784e73808200fc04092dd0d4e19743b74e698be617a40bc959281e3002403d80f10c5a10047a0979918fb055c200862d010a4f6c19285ed1ce646e476b40f180f6002407886ab10162e84b898a618ea2512a078c07b0012298430786270c5631f435986b107f603c400c832d02b200441c9844707fe346ca3083b10f9a36341ab80db1b4b35acaf643fb8036004c24787671b4903c603d8a610c4e045c0048c7d0d621acc029862b0c1e39a41ff8d1b0102518432f87cb0f9a38e407883fb18463c645748a9715a643f453f4f199abe59aa734c015209a3104c2298492ffe007402085571b0a24fc6e7c6f522fe47347714c7d80f6298431586270c1e002411b8dcf00320cb40ac8011088e1d9c1ff8d1b076233248f182d905c236343538463091e39a4764988f18fa2bb47a597cb11bd3b261ba89ba98fb05641968115017e03046b58afb2c3631f2734c37325b508de330832b002637443b382369b9f01ec53086271b9e045c3158009255a1d9c1ff80811452200c32f84350d42447c71c823500a63c647648e689e33598c2f84ec982a23d4c764920f1e314ab600a929fa09a6114a259849003a4b7438f864d303a35626e7c07b14c218ac313860f0012373c7c8c767010211fc5144dcfa92a0054826984531224b74020802926861754af94a618012373c53097991f21461e4bf8ee29f2300243588dcf1f22197c6ac801d205353a469d4f919b9e002403d8d111f2200548268d4f308a612400e871f0eb624fc7d0c65130393e4600480831ede2cea6e7c00900f6344400b8159171200442f984ed09be373a688c3ff27e929865308d109e972ba48148aee9e331f3c09b4ec982a23d4c0e581389cd317647644d1180f600246e1864d0cbe19746ac801d130a010401f8029131a020c353871f303a24d49708d1109a2143e28785669b874b74230937b27ea0052230c76509121a7a10dd1cd22fd01ee004821b00f6197c330865d08c2055c0d982e893bb4d843d5446188c20024355807b0cba198432f87bb04364cfc0ac8c1f01121d5468a84471b1a370c3538ca113b9370e2db85b3017e0d343ec4d8d9c763e84b8a446180121184358807b255a056432e86610f76307c223800900f61974a894461843611842a0863b0b660cfa674c6f523891186004807b0cba198432f87bb04361184044808302b2307e20493da88c311846508f190d4d1186230944b0d4e02044eec2e1199111868c382e51e950ba6042807f065a4f6a09fcd2f002501ee10d800900f61aac22f813f00360cac697801302ae06cc7c189331c723e8471d8dc2827f002410d807b0d56117c71c813f0e923e4c52494e702a20ba423092dd09de430c73486e885d34dec9cf944a827f) (ReplayFast.packedGroup 6 0x10c21e83df15862b2453d80ff038a193c33895cf024136961ef9408990f1de40349459280246ecb5094b893db496493389ec8ef35d4ca24973883cf173c11d811b0262202c02781e72f9a3f1c2f486070ace12e6aab92ce872f04c440586e1072e2c3c57b8ac7150a2b642368dab01fe233446788cb172a22cc47092591e521de47ef43978262202c3708051047629b425c839710121c7c92c8ac315921b0c55f4a218032006c1978a38872f29b41cb926707ba49644f6cac314f62aa407f81c51c450e5e08d837313da02140d5948d2ea60e5c11f49edaaae100c6508e6a847704c440586270c5618b43fc89ed165e174c510823b01363c22510cb2f162627165a18ab2847708ec2e989c5190e46d45104c878ba627149208b2f0ba6411c55c83770fb2495c379915f005e3f9ca9e423b84763e9c5d58ac315922b2c5328abe965f174c9c180e906ea5d7c5974bab9f4e4962597c5d306ea2cbc01787d88477174c11d83770fb21c5c0179677165e17d469f857694431f7c2fa977093db04c4405860f0c4e18ac31687f914421b8453689ed24b250245d58b4315512eae2e78cd50fbe17d48ee4a6d8e0a1b824f6d53524b22b0c5648abf13da29ea25cc6e10972193c3828baa944304c4405860f0c4e28847d3885294433e9c0f38da5143b173c63946e195162c4c57e8acd04e75db441641e79f4e37c40f386e104e612e65438a9f15f22b24bb68a4c84e71c848de92591525079e5458b13159a09cc643882c8263079c25c8ea11fea288409898751a36401450e880510064b3cc40904d0c1e189c38f80112686612400a81c5292a00742ab918b128e192250ec131200a346cc3a84b91d423fd451083dd143a2004c02871f0ec237cc6a880112686612400a92f521fe263c07f93c1119a233c5ca88b31ef5287630786270c5651c46a8801126865254c24904d003a27b60e2846d0aae3f44462ce570c91079e510813114da079c40288010ec6100c0d58265ad8617b20f3ca1d09723a847fa81310c1e18ac31681e710061c7c3b194091aa24d0ca4a9849209a20b48c588e083cf12e475084b91fea04c43ff862d080628747de84b92aae328417182dd00a2079c5368a211eaa432c13286f3236a55ec5b386ed0f7602042f380bf01821c145458b131b122bf2132c05114da499c25c813123a21f5413281f704320af4b54802f0c9a1674060867312b62314418833d13d947460288a6d143a12e409887d104d207dc10c82bd00d25aa45b3845b0c9a167406092590ce6573cad350cb8bc627542c787bb0cc602fc0404f55938a1bb437981910b2a17d45384ea99d5227b20f3c6650d221ef44ea819128fa079c998859494db287425c8a21026233547aa83731b2a1f5c08d862b0c5a125453688030e3e1d8c6a88011002a5254c24904d22be0074361c64f169512e651081310d8661d468d9005219612e4967988100225ffc00a90ff00c6007225cd0cb02621b0c51091d110021d8425c51d18c5612e2865c1310d86401468d987514420c943de8a390c9a51ac8658803259e620438f80112ffe457c8de801ca197346cc3a90cb23a22002865c71f0ec2432a8e8c3dd0c4e18ac9a194951aa2004482697ff038a03fc00e82fd044e622420e46c38d862884784d1d123f627c48234ccf8ba60de2361ca21143a04c466a91ff199e1b0c9b48f09009d287681c8627100217148fb8a1ca3ff201440192cf0c5a1d8c6a880112ffe0054b6c9408999f04c466a8a212aae1b0c2e787d3023618b43ff840305c6333c8eec5950b3227e4aef4ccfa892181c2f089d50ace1bb43dd8d5d099e4d8415e8cce8d87555c24a8a2102621b0c3e98a6d1002528c3b1967d080646fc02f96250356163cb0c4a6d99aa18b43ff840305c629b47fd911ba2b606443764ffb93561b740404a6da89217844ea858f0dda1eec15e941e944304c4b89946914da1d2c68588030c5a0f745108c250d723ba428885d3060a4d0ca4a904d21fe3b1e0e280ff1c6b0c4c7114a2182621d2c40183dd1a1618b453694692e26014c5108ba1310e61246a897ff08da089c6d790ff268223345ca8cb69b5f5ffc19287bd0c9a068c0309342944304c4a34874b100629b4b898a2105c60b74aa186f30e2a51240c885950b3a03042e98e350c9e2eae92c8ac315262afc0308a7a94e34964bab4191a2b64e7437841318262021c044862b2e2620144008bab0e3e14e429f94df0bd217cc2fa944903220e7c1ca83a11f4e1ef45388df31b5e3a862e9923a9b5f44446d785cf1cde15da6f9c373116929c638b830d058207a410b866728d6013c53885cf146129c64ae8fa704bb37c4538876d19ce09744af97bd162129c6a8d911b15f509765a58a8b04ba2c823b6cadf237a2a5212eca6500c22a8a0c8c1310c565c4c7504131826206443b6880110060974307862d002a00440099495127e100c53885d3247633ec25c4a719aa200540088013003a1c849a180ff27fa24d42e787d30d7a432a0c8c1310eea29b46f985d3247633ec0c8987530ee37ec6a8801500265ffc18983c7127e1bec77d419194da37cc2e98ee919f604c40c896770c5a17d45384a6d94da40e26f9d4690eea04c46f99875310e61e46a880150022004c826984901fe24fc00f803b038a11b432b80612ffe3094c3b83131c460f741f488050c1e))) (q (q (ReplayFast.packedGroup 6 0x18cbcc979300ca28c4076883f2c81331632f8082941b018c68886b30faa202ca468233146200fc506865f08c2182490a4a3180320cb40ac8cc5022a2e242c780be941b00fc32f8dc313db10040ab92ee8fd31db40319135254216542fa87e91c72273432f8661244d1fa62ca85f51f4e52e419687bd1f8239bc5598aaf141e273c5238a7915562adc0e282790aed1db603185d3165e44d4b2185948b4b28849c44397a1fa0072199c1c514f5079e8fa84bc826318ac316801480c7079c098880b00c6189c2e28bbf23863afc1cb85a519764fb423e8b2f0666002c7d3845107fe0a1c19583a7076238ec27985e90bea1fa22d2c1e700c6189c5df813110163afc1cb85c519664ebc5979642872f346c8028ca300150dbe217967c84bb36d46aa406384ba173c0f381311016018c68d900513da0dbc6d783c719463544008915f002a321c1898041097a1af488e436f8262079c405825d00c640144f68d1b0b9e0c945978a1d0f7a28e4326876d1aa200448af904d292a4d0cbff8a0d006200ec00f80ff044e46f42d2836d0e5a0dac1f487b7063a0c7c71240638b9e3e9c1b78b2f01363d0c6f8839714622a840318ab694631c848de8b4115210e5e55c91e115450dbe6fd85cf07020e5c7a18fa7297210f451890df12b23224b35836f15122becb228ab725f239bc5ccc0c122a50dbe86f8c8b12fe25445ab8969178e1c84a608d6b1c5e2dac7da878120c62ecc8a08aaf139e1034238847317320dba518cb4115710e5e7d385cf064a28743de8397146227ac5158a87161e2c6454f81c505fa09e446f897f1d4e61f46b991cb0f0e0f2489f4a31809e37c42e78e3d0cce10dc2198a3109a616542a487cd0c0e58b49bb898103ee3b446334e3d809e07440f48e3d153a29dc54c8aa1038a03fc13c886912be25fc08e8e2f2c5a03042318549146a286271ec227237a2894396872113de28bc5338a8915f603fc2d2836b06da1edc18f83e91c4b382c90145a59192232c64585a50bea475a1cbcfa71be22c6c53589f315162bf45908aa301fe089c13c88c912be0dac1b694d90d0e0c7c1f4831d1c1509e6645867f23ad09760f38131101609742e982791a3640144f68a21072e0ddc9c48c87194718ac3b084ed0f2217cc33194da872f04c40f3825d165e202c13c90051b5e0f1c65185d3072e620454f870507ba47121cbc313078e40144f68d1b1016393438283971df62a521cbc46d0e0a0e5cbff8b490bea39ba6d7c9ed1a36314c87f86630c561d843c84ca38262174c0f3900513da288468d8b2f10162c6c57e951d15720e5c55183772712321c315876109da1e442f981591419321e0088015005128860e5817b288927b6043985e872f193c1898d9d040a389213ccb2f04f109760f381311016014412e83971a36401411f89ed190e28844e28d1b194629f456a8aab038a03fc1898e2307ba4b3cb0998489947346c6518a790e0a39bc2fa8b4930be4d0a651cd1b1946621455784010e0a39bca4a85f51691328e38280ff038a155c68d8daf078e0c4c7378ca31c4617d42ff85fd07ba0f9c1f48b49298e584c00a864f006200ec71e85770e56322c59b983f16dd36be0e285572a42283c4e78a471c7a15dc38f8c8b0ce210f4629866309de10ecbed85410929314e68d9895124243fc0ac8c52990f346c5458b1315fa2ae40e280ff0626388c1ee92cf2c26004400a801c93db0c946f983730f7a5124a4687cb069e16521cbc25d03ce04c44058fa7072e27ac5158a63150e2c6c5878b1915f22b6c0e285771e860c941b997ca8aef155c4a2897f2536192432589250c2a61aa1cbc13110163e9c1cb8b410aed1de66aa81ff1b690e5e098880b1be209740f3832506e60e5c3bc8af715b22c447d197cb12bd1de66f9944906e60c944058fa700a21de453e8ad515ba071407f87212f9621a44af897f023a2dac3c080c1043a0bbc2cc87cb04d91de61b9832510163e9c4f68a650ef22a224f6cafb1e365f2c4bf47799be65124405846d14ca2d2c38f87790c1e412cba98809072a518a3bcd60f1cae3f421cbca6b13e62a2c5898afd15be547459080ff2f9624bc4af85af0b6211948f98919196d09760f3813110160e5c12e877913da28865438b0f15f22ad4c4081c501fe0c4c1ee8e2293db04c440589ed300a01a42b58a211566018c54e4a2193da288453b8a99152a2a440e280ff0c9e1c141898e2316960f7479f4a21a00a0bf451087bd062236bc6438063155536be0318a78990f089c022824f1136228c5ab890b06ce3d441ee98849443346c3268663312a124c7c7949526860184c2449ed9a3618ac31694952686612411d97fe8ef304c412e880b04f353cc2bb425d80a2079c19287bd04ba346c8028a39312a1db413c8d508edb18ac968808284f352546d7984884bb04c440583971f4e09745438a9f161e2be456d81c505fa011407f89250d0a048212ecfa70c9a0e5c3b6872104ba09e47a4476d95122bec56e8061154109e67d3864d072e183c3fe95ed0e4209e43b682711e365be482a439796362a2c57e8adf154608ee327806083cf079c11d811b0ba61f641bb813110162cbc78441e7847604c440581e7177e356c9de41e78262202c53695350262202c11d811b072e173c53681e7143a1de403489ed07ba20246438a21259e125c2b384bd099a) (ReplayFast.packedGroup 6 0x512ca2497991cb1223672a888c9cb3020c0ac85f30a6614ec3538239060e1eac15f905e88c3197c2304dc3acd231dc5d74a6da3b61984a7d4a0d86de003c778876506b61c7c688881130ea08dc00a96690f8a24fcbde899a86df003c307862b0c5a08dc1b787511df6512c3fe8397081d27762b287aa881f58cc2ce85950182177406e80810cbe1ef435093791b660c4410e87cd0de61eac2a4840f0ff31bec59147cdaf061f144cd89a11332322c62b8b57081e54bc5008aab156e2a4425083671ad61034127440f8f86268c4a58a01156619244cc8b57156e0d9c2078d6a872f512430385e304fa0c0c2b289dd07550dbe007862d0c5620441b78efb064a58cc3ff953a86df18ac316823710223bec3b381310022026e87f83c71fa5018e58a8ab3249a2a72007c063001e026c3138ec48137003c2e780630d6251a404d836f0cba1d6c5bd869f0d4211fc24181ed007e02dc61080bb0b36166425985f513aa3d0465081a5027229b4538436f8136018c1cb8e6b001e018c2e786b128d23e9c04d89bd06de5d54b3a8598872f003c03185cf0d621f4ca348fa7013626f4315862d0ff2512c1b78453072e02043308b9f03da1a821cbc5cf0d6226f47d3836f2eaa16642f18a210b9e16642fa86b1137a0e5c3dd80bf1f7a3b24af74397a8961ef491186a1184202ec2598235263e0de21b7c5cf0b2a17d4303856709ae4da4538409b801e173c03186b128d226f4bcc836f072e34443e680870eca120ca268909145208e43dd92e10106026c12b8159022a134c2c980be8f9b0d6c3e684530052010425e47cd8b2a181c4f4856708fe13321cbc36f00c65e6400785cf0d621f4c315862d0ffa1fe4a258f91065a0564a9d8191a9ae1652007c063001e189c2e28bbf238612342458e59101606441cb865d0eb62dec7a083112c6202ec98c83dd080e32849bd869127f2132c37985f52bb239bc7858dc315522a442ab8815230d0e5ea0e84f3246a019c8d8419180c6189c8e1848b091a1714bcc836f06b63efa007c063001e19743ad836f0dc618ac31683971a9e563c9d181910dd51b8e3ad865d1e8239aca51848f1b0a1a7c0f082e72bad0e5e007836f00c62dec3ad865d0c5618b44ea83fb1a9e1674b4f80b7210d0dbe031832f96f61d6c32e90051a360cb465189e50262617210bc62b0c5a4ab2007c063001e283400786e3042e018c949839706de59f400c801b0cbe1ef4a098373065d0e5e10b86e32526003c8ad80630c5618b4ac7922311224e84a6b977100ce1f3cace87670f99003e0318397001e1b8c8ad806325263ca4688967d1667197c2308b329e531b8c949839700c65e648ad862b0c5a563c44893ad0fa6488c3fc865f007e1a9a448c60727421c5c0179222872f018cbcc86e322b6085c2e987cf0fa216349cf9875275a581c77d87670ea20e5c7d387e106e62242506c80b0d561d443e68ee88dc728342ca85f50dc639d278dc2350d4d2836371821700c6174c3e787d1273e1f343b38e750bea16740608a0d0c5a017c4024a0da92a41349a18d8928111f369cf8801100618b420182e7141a4dea371c0630dc6202cb8986ab0ea261d477d46e38dc61f34b3885949e1739bc5594f09838610626e1ce6f1555228672a8d588f9b018c6889799042e174c3e787d1273e61d4400835b1b860054a4a904d30924d0c7d3871f1142356400e803b00620714bde85768dc7018cbcc82171e1216542cd8fa70bea3c2c597837701ba1f3478d86e310065adc4904f1ba8e239bc49047cd8bc617d47d3862d0c56085c03187cd0ffa1fe4a9d944b0f76447c6cdcd9b07553c2e2ca85e32892166c03197991e161acc1b987d329721ff46714f0b86f20d1407183d1088e0e5a784c62d0c56018cbcc85d30f9e1f4477d87670ffe2edc00892230f760e5ca9d93db06e6455277dcf0b289538961928a1907a20abc1d64217842e018c726915b1e12174c2c690c31df617a43158e4d00a238943078fa70dc254d492c96dc9df7085c8ad80631c9a3c242c690c30ba60144bcc9607168e3894ac78efa9e134a4c3ec4efb80c65e648ad858d275a0e5c3b383ff01021b8c3e58a288edb20240d592350be61a1621a8a28842f018c72686850eda085c77d859d00be0304404871f1f4e54d47848afb159636245444f09af7a21a492c95a69df7085cb3a4ebf8efe254c8754ea7891e1a7a735c7652f8d395e32f848e9c9b202c8034685842e1a14b3a85948d0b018c3b680510c5618b471283fb042e1a143cd89cd1f660e5c04080630cbe1d9c72b87cb28c20b9c35484351c99395e32f8f531c9b59d42f84e3d838644fa342c60f0dc23e9caf692592e31085e03186850c5618b410b8ba114c1085e3b686851c7a018c028862b0c5a3894bcc82171c72273432f8081072d085e7de862d0c56085c1968159002202fc22383ff01c2479a10bc0632f32085c316839707fe518404087cb0cbe3d4c88f93791c9a445c2ce4e4d8e2e3e9c2fa94491b360b021cbc62d0c56183c0989343209a5ffc1cb98489c7b1f5c2ca87fd2a760cb419294b89c4b1acc95087d510161fe4b7a823527f22836353865f2b411a1603186850fd31d445d446858eda01443f48a0d00c65e647128e39139a0c9432f8d59285255ac4c2801d126a263c48f82fd0182155c02280ff0dea1e1c342811e9c4b)) (q (ReplayFast.packedGroup 6 0x165406085dd01ce04d40998b3300d60a5459985650f8a268c4a596d513422e544cd8c8b1be24c046a58b7d0f222234a9f85291ad61becbdd8de52a92009c18881710f9a5f7c4484d4b860e09bc15e87aa96671f144d1894b2daa26845ca899b191637c403484f51c761db47c38b7d111a54fc01387910a5235ac37d97bb1bca0c440b887cd2fbe0a94448c1d311d235541138db515311e4658c8afb15ba5b6c550476d8656004c1438dd1074d1a4e99587c51336268446a8b952dde5562333c3bd1569132e49f801d130a263c49a955b122d04fe5918b270dee04fa10bd671001e03bc6f88627042e132a2e3c62d0c5604c40098666899758cc7d3813f0f8226845ca977e842f10f47d38d4b027f2b8457f8b23162a2c9c5328b1c81df04fc10b85c70cba189c7a084cb29461d6cb3e86930bea1824a248f8120e603bc61097328d27017c7a045c7842e04fc31383d889971d6c32e86271a221e445c79492842f132cb3a8217099604fc3a88f310c4e17a48ad805e8997085c09f8751001e189c6888b8f292612342e085b90b8e3aac6ad9419022217b4ba980170bea181c72c8e250d5e2232197c1552469085eb38832f042e04fc31385e90bda456c12d9365035244ec61d85bd091601042e3969500d21ef41939792865f0cbc09f4217827e085c313800f1a222244197876506b644ec77d876516762edc90b432f8c4e3e8a10bd671027e189c2f485ed22b6085c19786932e0a132a197c6271a9d085e31385ed0bd2003c6888b8902ae572407780130eca3bc209fc32f0eb6197409f82171e822004a5183d91276123c6c2869f19420b9c357879903561bacba9828304710f663ad8fa2842f0cbc3ad865d027e003c315862d06de27541ec8db3081e2ccc10b440f8eb6197420784ef091e361465082e1184e1e64375440f8cba3b5c51e82e3184d0f66315862d07f60cbc32e875b13aa0dbc09f800f081e123c00c84ef225e0f62207d2c524450cbe20785f524563d24197813f0eda20247358fb30cbe4dea7d9c809080639ac173848f0d4d1db6043876c9f4720040078810881f003c197813f0bd213648ad963300be202438f8751081d0bce7aa82f300fd3d5632f866100fd3d26197813f1e921d4496588010f3200bcb944f49ace23d227a9c7671de13d26007832f027e17a426c915b1f4e353c38f8e5713364c6a72bc96b2b662ebc78b4d4f80be2022207cfa7081e1f0445ed6bb159d103e4cd89a112d6260cbda86510d9d0cbe09f9675065e18b43158751117a512c00787a307f6183c09f8b33091e1a9c16d840f08b64ca428687aa9667014c00c865f1ea628a4b4f85f1085e165c0ad94e12c660dec2ee8173026d22f609f9675065e1abc315862d027e003c45e8f0500222eb4b19825e917b2ccc45e9329005d22f6315862d07f62ccc040800f027e22f4b3b4b338c5a04fc00c8b33175b00bca6b920502b52cce007832f027e58cc357800f1cea214c3ee95b8865f59c419747a38ece08d435086979cae1a9a197c32f001e18ac31683fb0f46197c24786970ece1a9c650965492432b3c4f88aba8d2f18b4315904d3092512c008801d127e155c34b47a3865e18b4315813f042e488c7a9842f2f091e86b538ac6865f59c4007862b0c5a0fec09f832f281204c482698490022007449f85570d2e0dbc1a796330dea495c4904697801e2ccc782432f8c5618b41fd813f001e0cbc32f834f2cee22f4040432f827e003c31586c70e2e59cc017848f086a5e1209fc32f027d0dbe315862d1a9d04fe007813f06de1d4435786971a224b2c40084010f3200bc3d185f52892181c59d8bad0cc21e842f28843111a3cfe0718e24911b223472a8ab68f431a3c32687a10be6151c0ac8395074259a46ac94730df64f725d6c36f0ea21a5c09f92cb080234443578d4f175a14ec9484bad86de1a5c09f964925952cee32f8b3b00291e8e3cc802f0bd217b45c496332b9205441ca83a10f4619846ac8bad12411e8eae48d4f13ca14ec26f94af00d64c3ca394697827e0dbc315862d07f61e8c2fa94490bc21a5c67180111e53395449f4ce387fe338c04046978ea2197ca388131189a09f4181879905da00bc34b843a8f4718b431583fb027e0dbc3578751001e1e8c2478f291e0a00446208d4f2ffe24fcb0b834f0df64934b1989209e53003c78680810f320cb40ac93ad005e111c27996331c751e8e1b7813f0d5e1d440079471026231343d18799005e58cc32f87bd1e52179c21a86a905c25e941d54f298cbe10ec2f8869707460bb21b7c13f25263ca4b38800f06de34442f485ed171213640ab8ef10e3e1d941fd8dc3127d3ca61b78d11001e197c59d80151df72044c3a4b338e3e5e02506cdb522d90976790825c86df18ac09f800f0d8e0dbcaee802f069e4ca4b39813086df003c316862b07f6183c1b78f05026200448269849003a24fc01d801f0062155c74b8c9f0ca21bd43e085f5133626844cc89a32c66322c4c18b57129643fcaa487870efe44843248313040e3d7c39292de86df003c11bc3ff2d1904fe1b7915b112218ac3168237027e563c3a89223289628a49d0808102b25032448cd112cfa456c599423786de10f4007862b0c5a416411b958f2446197c44893ad010259e21b7c36f1a2228343a888090802512c2308efb1e1717a45c48a6c9df7) (q (ReplayFast.packedGroup 6 0x20c44d08d1f08da128c2a497330f561f7432090eb85de107a865c7c11342347c112899b1926279c57b8ac7156660d48a88bcb09fa0eec153908a8ccf27ac5158a6315b62be45878ab51592199c6a888530f8a1bcc4cd89991346321479098251926235463a894b01022f2c8a583b9013e0a9c6aa88732dd62da2843c50720bf1bcc4294a0d8c5a18ac313860f1a3604c45064779826618ac500874b01de003c00690470c4e1254316860f135658cc5068778a08f1824a2486070bc23e042b28e238dda0ab43d54779892a26ac3bc984910a61bcc5b2d82516c91de671187c11342347c11289a31296266463a899b192612544d588530de660945b2904d28120044a4a90ff2b0245c41dc801f0062350c47e877896cb2d940404f6785b21eaa711cab51c662b22506cd1b0526413400898491aa2525487f83130076007c018846d0f8a0f1c4cd89a1133232146498b9518ea0ce46a187b30fc21a1c15381d314192806007862701de18ac24a860f026628044fb8a6f15c23c1458a8b1d15fe2c9c68d876308da155c5678b550952128c21e89ab2da609047119633289217844ea8fe7042219949b08e2b12ed388e18d83df14de27dc55d8e530bfa17fc8b58b6f256620dc71180ff008d2d562368903178e31d48ba8d43229616c439594c29403183c5008b55208e3d9c2fa9451193e5caa7b3c627001e2804b198b551ecd3f4e07495ca9ecf04cc315862d001e204466a8f6702620044b6f4f6782661d8c4fc880305c6456c99486ec96ab003c313862d0c56183c09980ef1a360a4c098904d002261246a89495003a11b42ab87c1193e26842fa8d1f1ece58ca500c0ef0c1e04cc50090471fa62d542fa9451193e5ab27e9c62701de04cc5009129208e183c21e8fd296ab003c3138b55296d411e4eb8adf149e40f6a128abe96ab04cc07786270c5618b4500978509ce2d5424a89ab0b3a0374073885300d61bccb5a91a096ab1d8ca048e3321fd2806316862b0c4e183c68d82930262413400898491aa2525487f803b003e00c400e846d1e461f141898a010aae327c4d08999134602840b785fd172a31d48ba894b0b56452c39586490f6606f45aa4fd38f82268468f8225134a20c44cc8b571336324c93396e11f662bdc57e8ac3155e369c2ab906f07be0eccb764fb38f82266463a89a1172a347c2368f232296350c2519175015a04143d98523276d3dee57e8dab15153d3623680ff1ae211947bd87b30f6e15d43958687170a32fe1f48b9296ab4e9cc194135abee40f4775413396aa003c0998b23026a19fc07785e90bda4ebc65f96fc9e93100ca834b558266003c591867f0266003c09a85e922b658ccbc3413382663d221cbc463093e591a099c39716aa0c943de81330c0e4dd4a24813501de003c9d094c91966163c50c835504220dfa5aacb5502650e5e1cb8f49acea04ca3e6c307042209ba29fc15906b648942f985330f560ab415b8144872f003c0998607289217d40778397001a500c9ba83250f8a26845ca87cd1caa37c457d8add08da1e4429f8c048f9b395458c453f843a0c1cafc821104d20dc40284397ace204ce09a80ef0bd217b465f8f4902660e5c09a85e91df2132eaab9506872f003cb1981330b3a030493387c51336324c73a88530fba1f32099c1350bd2456c00784cb2c6604d42f483970bda055cae4815117120e04077800d09b23d3429f83dd073e026c26f94fb00d6074414a8fb3060e082c2ce85950f7a44440f7813304d13ece3e289a11a3e266c4b58c8b1be222341129549112232f4b2f8f879ad61bec5d786d502e24cda04dc01301353d3638f87572602004c4af97bd127d14fe09a8808899703bc09a85e9197e17b47a48397026a17a40078811099614fcb668693ac1a100a29fc0ef026a132c00785ed028658cc34944cb81de003c1cb81350bd217b45c481572b92132c009853f1de13d26b7e93ae872f0e5c09a85e901123be4042825b1d571d641ff880896670c0c4ee4397811204d4077800f102257844004217837a4c9209ac62b026a181c2b294490bea085c00780ef0c5a003459996690eb20c0c1cb87ab159e0edc9104b33842e03bc007800d026a512414a85f516660e5c73a4b338c5a18ac313860f02623544a4a80113092004c826846d127e007c018803b0f8226644d18c8522ea252c8b687350e6e60dc42443978c561d641ff8396826b04d40079599026a003c313860f01de2ccc21e8eab163227bc5178a6715f62b7456587c108da26844cc8d1f16ae31d48ba84a32296148c9354eab8df63aac77dd3d90f813aae7d68ac8966758cc6f8857924ce1f144cd89a310a6324c474894b2e665b84b6a85030fba1f34060816f014e165c2ee811901aa217c38888248f9b0cec49541358c5a18ac313860f01de003c09a966907fe2c8c3fc978715c22c7457f846d0cae29bc4fb83252c6614a421e892f12be4bec8a58f4d0b61171e3e08529133504d609a905929ae4eb410b80ef001e003431387cd064a1ef42e393a1273a1d641ff850d0f560c143e089a11a3e08945ca899b1be214a43c847cd82a210f410b80ef001e0034313862d0c561f144cd89a119162e5498087cd0aca01ac22d813106061eac37990df11235eec58c47cd887a115471d876d1b0224fa09ac627001e58cc10b80ef001a18b4315860f0b3a) (ReplayFast.packedGroup 6 0x4f9a077cb0f105243b457c409f801e0894099809f126a1d2c48280ef0236124c333846b1b25124e00782250266027c49a874b120a2b3c077811b092617d430494490c0e3e044ee888b2c6d27765999668892704cc04f8905092524d60078225164e2414b6b48079022201a482c2250266003c68d8b650acb4aa4b3444959492601213dcb1b156a27c45644225813e04cc077800f044a1d2c006849504f611ae04386670c1251243038f8120e615943d582ad056e0ad45b38e2b00fd09ee24a822504f604cc3a5809f09261824a248f8108d6222e839808909da39a404186ed1f8a038c3bccd632d39125609982250e96027c24a88088ccf3dfc2f485ed09ce052c7c0967e892b089413d8495013e24d224ac133044a09ec2359759169111ae112827b01de003c0068133013e1d2c24985f50c1251247c09073257604cc3a5809f08d62022249cf7f2cfa096a235d4a305ba59f402f86090c0e3e044ee427b81de003c0068133013e1d2cc028b6500d21c5452485650f561eec15b82b5060e2024a2f8b7c844b027c09980ef001e199c482822504f6021c50085f51de21c7c2358cf315bd11ae3e089a1130631643bc427b8266027c077800f25ea2044758422588d6003c04f890501de199c2498c9f03121f044d08d1f044a328c13d89d7207a2b7a220c0ff2366110213dc7c11342347c112899918ea2e544cd849515fa28cc4f98b13159a547465b864f063609ec113822b11d250548f98db525c512563e089a11a3e260c2bc849511163dc463d855722e61c143bf97b10e562122445d16b13ce2bdc236870519e64f943f083c1211512563e089a1172a347c4c1899b19160cc45638a13158612548da846d0c222494bd88bc3196e213414f888b27cd328e07789052251327ea4a98490022004c8268d51002a11b400e85570f82268468f84a3087a096c2fa915f0fbd24162358667013e04cc0779805064a01a41e897e32bca10044828b650526005400e92f50266027cc0283d100d20c94bf1840116ca6124af280150526007c07787c1133626844cc8c8b1a3e2e545ab8c75044a52547a6934301d20d640fb8c6696cb1d842768bb5194528067bf85ed092206a45fb4779958e2b342ab91b50efd15ae6da88e88927027c09980ef169213b47348607092615ac7c7446b8ef2027c09980ef001e2044500876116ca11ac40294a3035e124461d446b81de027c3bc813314021c7c36487c11336268464988d51306347c112846b13ae2b7c56c8aab157e607c8b9939707662f2c8b883150bea21cc45385ed2dd6050cb74446b81de1de450091290f82268468f8225172a2d940c4871f08d649647418e2088d71f044d08983158e274c5098ac3159a2aa423598670c223de4c3d4b658cce1de40998a010ec22836a0490ff22be495a500c779001e2044333809f100e100c49ac1ab27d11de6099866701de24143bc871f0ec20a4c9548daf0016005400883130062601cc24904d0f8226844cc8d1f172a2d5c63a8225292a30b48bb97a906c6184473e4905826603bc3bc8761255235423bcc09f1f451a5628084a28ccf04cc04f86218ec63e8a24acac715862b342368557193e128c2fa843d2c6511ae3e089a31296266463a89a1172a2b1c4e98a1315862b3455483b908da3c8c8ba8d43229644842ab872b0f6615d43249285031a60ca04fc00f026618ac500874b01de003404f8f051bce2b3c82386270c5a11acb1988570a0e456c22d86ed0a1a3d9a235cb1d15c22bfc2368acf162a1254310843d159e0edc570800d10ae141c33388e32c7211ac2518905191610f422d8de30a1a51fa333cb871a3e128c2a4947f1bc518864d5885716c911ae2a4864121d61eaa04fc0ef0c4e18ac3bc843d0c5a183c506809f0f8226842358d1f002261240099495044a199a235c62113322d5c09986270c5618b400780ef14021de421e846b141a1d2c00690470d2a2afc92c86f3304a24d419480e30b3217747e994ee8c43003c313860f1346252cb6a899916ae268468f81330c5618b40778a010ef210f4235809f141a1d2c00690470d2a1884379982501020ca407185990bba3f4c99a860f08da3c8c25180f50a9202fc3d585e72fe5188692c89d31f662b0a04fc7c1140203bc099800f0c4e18ac3a5800d208e1de421e8695159218b46a88b0f141a11ac30786c9133626644d28c8511aa2d5c4188f2124b21bccc128081013e0ca407185990bba3f4c54f8ac9076e0f7c18d8fe9043e188486c8bcd070d28360778133001e2804315874b001a411c3bc843d0d2a141c3798efb133d1a56316862b0c4e183c68d82932b9a04c4c248d51292a00ec333c01f1f6511ae3bc843d026618ac500874b01de003c00690470eea189c316860f0af22834843866708d64134a0480113092004ca4a90ff027a00ec00f803108da3c8c3e283150fc22e6c050899b134226644d189a5190a324c68f8c75129620c479092bb1796128c8a583b9054e1904868869488d71b24161846b13ae293c56a8ad915562afc3e283b3062a266c4cc8c8510a6491c7908c9311aa31d4c0f8bcb067617f415390e5108a209445788790532051ca81446b8e961f044d08d1f044a269441889a31296266c64988530586432c1dc90fd13be287c5618aaf22e22f2c153906f16de2cdc2a5846b094543f637987c1134a))))) (q (q (q (ReplayFast.packedGroup 6 0x32244cc8c7516ae027c0ddc5950b3a174406093431bc23f4497c85750852169c23981bb17250f46060819f833e0c3658a8acf15fe3624546419f8f82268c64495a71c66124a05ec00f017a067c18683d116462c9c23d843d0a7237c458e86f50e4233cc6c085f512a242842f4447b801e02f41e8819f16462c9c769847a8d1b03046c443d187a202f40cf830d0a7210f45994539801e027c7a984530a7218243468e6b1df11a362f9868d02aa3d5431b807e8d1b17cc735959c8a731a4ca8343d18a7259c4007819f017a096c02f83d08a73003c05e8f53033e0c343cd85390c0e3e8c3b291890e3e20443e28805133606ac66f8e568a73067c05e847b801e017ca48430d833e003ca5f9671061a10f459980bd0bd20c3477c853b2d421c5c017843d0d3e1934ac544778a7610d491a430d861a17d40cf95ee87a35164403430d817a098e131809e85cb019c271807f02b5098ea479156833f02f40078263164e067c721830c833f003c1318b23164e1bd458a8a6f146e27dc05e809f08ee2c7439097bd12be25fc3c0877f20c634ec2fa85ff0c7a19042f485ed1bba13640a18aff1f6a56ccbd48b6b12da25c415082c71da2210489f8f3510360404206819e84c70b941928427017a027c13184571f4e0c342c993dd14310c3604f845708a6003c5bc85e884c70b94192809f2f561c5c48b94490c0e0d2c131847b02b23cfa131c32507a228c4140820f00260b049bb8a19061a4e942c782631aa511ee1728325122e51241e88a310696181c2fa800f1f4e02f4346809f2f562ee49f6847b010610dc3e08ef11336268c29c8c890d82084450c80c10b1e09e4a274bb9802a489a518c3ff2625245e00780bd05ca1a3419285e90bda055c3e0899b12d6245c03483d1146257245bcd6951de128c65f09218922f17b42f484d90b3a1b747d3800f0ed6137c48b8dd12921245eb47904b122e3ed400e468d864a027c00787bd0cc2197c77887650d1a0d6c9708e43003927a600a89e88a33027c2e185d1002e28c223bc00f164e344477887652cd2055c76985ec869710040ab91e285cb59c405e85ed02a217a45c4809f001e4c84b508ef085b74134a4a8b7926850a76664834a817b003c05e8b271c860a7482c809f08a6003c05e8b23164e1bd416d901c853b003c05e8b230cfe0a7404f97ab017a003c546862715fe2c5436e859d01820b9423b800f159e189c6c48afe88ef003c5918b27163a1c8436e879b0dea19447828a6f07fe0c9438b852912fe1dfc2a48477075e0e9c2f3851926e911de13e828700d6410c4bb42e5818251043de83251b122b3a14ec00f017a2c9c721800f017a2c8c14e809f08a6416416d8b15001e2b3cbaa94d702862aec04f8a59151a0ecc1ef813485b718b431593ad12ee36a43b6429d801e02f4591867f001e02f4a5f800f017a2c8c782809f07fe0a7416d82e506950b6e00789051e090a7619681591b520ea205ec62d0c56027c24c800f0af202f438f82db026241340088013003a24fcbc08dc32cf2153c14e8bb924f50b6e04f80bd0c5a18ac3b382db08ee114c22b90591a3a59c42f84d1d9b8a020419387bd03d256dc500d3750ed911de7d38e6708ed1ffe192953a88ef0b6c313860f013e02f43b387c11346252cb6a899b2f561ffc38f859d018211dcb4f84d91cad11de1928a0085b702f43b382e5013e1ffc38f847705b5328e2f19449279a338a23bcfa7093215e465185e30bea366a16dc0bd05ca1d9c04f87ff0e3e12642bc82db1992328a16dc0bd0ece37c416d80bd0ece027c38f84990af211dc651cdf124521f04ac5899b134214045ca827b0d02108c22788f1121e328c292927a994725ac7d386cf2d0511de05e82e5013e1ffc1a5c5950b3a1744888933c817b59c405e4253926a34720c9c935077d02f6316862b0c4e183c04f84990af2064c05e8131209a004400994952812007449f801f00621bd432887c1133626644d18c8b12d631d44a58671087a451463d844f11e223ec2ce969f09b21b543678fb504ea1c946da84770b5502f605e825306521b7421382db887a562a129c1931f4e027c05e862d04a6114cbaa94d701024c5c1938359084e4f72129cfa70e2e189c04f80bd260a064c2ca859d01825a7c26c82530f82266c4d1896b19121b848948fb5289d094e04f800f0a1e24d43de89f5064e0d241a582db05c200fc7c882c109c6094a64fc4351f7131ee28084fb0c85143e35a82351f22198435043bf88fe10ea05ec1930a1e0efc21e94d7017a562c213c64d0f790efe04f80190c56183c2ce969f016e13cc27a84990f7a19342bc92671f4e1f04ac5899b1346009c474894b084e5b5422788f52bde56cc3d085ff10820efc1e68aa88a1f064c04f850f087a114cbaa80810b3212bc0f08b339be2562a287c62b013e20a40c985950b3a1744b4f850f1dfe13ca360c6c1009e1342414c06708ae4c820c9c62d0c56189c04f8829026241340088013292a007449f86f51d2e1f044cd89a3191632247d5843d03264c142ce93272685064e645862d0c56004c0088131127e194401d809f093243fc37f819294031f044d18c89133637c4294944e93bb1ef449ac65f0cc202022cbc0dd0ba2165a482c3ff2ca920a61ff800f2ca9124e5598aaf21da29e2235c6b504cd0896120945e82671c845b58781053e) (ReplayFast.packedGroup 6 0x332a087c267132a0bb205ed19d148d02de3158627013e003c2ca9321105216742e880c102ea17c42798435033e17c426c859d0182027c2ca85d100be1d6400783ff053a09c417096172f0e1f144cd89a312d63224a2786fb0da9017e05e809f00be115c05b81ed07b2082c19480e303ea046c141842908a2021c0aa84b10bda3bb405f85f50b1a043c0f3895d009d11460088f9d0ec2222ca244429817a07b4310428384f61c72105c09f00be02dc22980bd2c46017c05b81ed0506003c05e820b07b210f4b348bff1dbd0a0e05e809f08a6115c10580851a361d8c0408691064e1c7415f82bd2b6e0d642c985ec84cb0d54106837e83db02dc04f805f08ae02f4313862b0c5a07b419480e300221d8c1328b731f7a02fc2f3814f00d63f9c13dc2bf057a38aa132d4490bc211047f341ed8c5a18ac04f805f08a610f405e800f024a07b4b5c8f0483db02f404f805f08a6115c05b862d0c56003c3b180810d220c9c38e82bf057a4dcc2d3945c816f09ec05b80bd03da07d41418761002205541324283816e3e8a13dc00f016e0fcc05e41f59a36201a05bc05f087a02f431581ed0c5a004468d800f0c4e09ec05b89210dc21c1424b40b78c5618b40088763013e19745bd89d5016e07d42cc427b801e027c05e862b03da18b400887631a362dcc2f189d50f76341c49080f524ce204440187c307ba363a0fac4af098a1a7a0f6c0bd03ea07b4105cb65135107b6007809f00be07d41ec845708a602f40f692a900fe12c4032892104f603b410585c30b723bc4231871f12d909ee05e809f00be114c0f6807f255207d41ec800f0ba23b9c228420b88ae12c408d8189087a1f044cd89a11332322c6498b9516ae31d413d82830e3e39dc10e96af085217d410584c70b3110a601b9267286a5d6cb7082271532290c53b84291545082e105853986fa09aa258d6e72ea5114608d8457087a1744b2c81e700d6013449087c3133626846458b9504f60a0c38f8451018229642fa864f2eba19d41028cf3154511463e189a1172a266c64592670c9e5d7433a8b9b077a578a141d0730de6437a0f6c1f5013e0a0c0f685c3022216f20f6c283001e027c02f81f507b2114c21e80bd03da5ddc332801305121d8c37586f3092e22f2141c1f5013e017c22980bd001e1744141845107e6004a141c09f00be115cb2c806b0ba2003c0fa83d908a610f405e81ed0236079c014866500262484b5487c30de60a0a0f6cd1b052635440f69668892f1f044cd899919162d5c86f8af9150e2ad456480ff1b4d0f661ec80bc86df18b4315866500261d8c4ea41f5801e02f402f843d013e114c09281f50c5a18ac29c876301021a4437988bd0f820a0e4cd8c8b21be09ea0fac62d0c56346c1498f051aa207b600e87051df50496316862b0cba1d6cb43836f13ca12c4129405f817a027c00781ed00be17d4a24860707b20494bd581f500320ca4071859b0b860a0c220895d092e1d8444544978ace125c360495d8422245e68b8e2a88834d84a1f42839a362d949d841f5824a07b405e809f03ea170cb4d8cd508a107d604f81252f5602f40f6805f07b2181ca2485f5001e110408d89a90ace245c4b889f50e3e0a0c266858f03e90a0e231960b0f8226845ca895c83eb26ac26886c100fe0844332832705060d5c12b81f492bb32e44ae49f5a8921824c16807f092e1994193820f050613345ba8d68922f021478c84970b4e1b02220c607017a003c68d8b6505264aa448b8d51002a59a42c7864f003a42fc0fb8a18824b07b402f8125088217d405e96af100f2d949548010824b0494a5c809f0b86201a4f4c7c12c71201e02f85f5100e5aba4b8c0131771201e00780bd03da017c2209449052a17d45b2829325524d0c6d79669209a0054a4a87c50626007c018801d01fe26644d18b5712963de45c291b307ba4304403913f0e3e497a092c1ed00be110405e83d90c0e512404f800f0ba2245c4d4856712e23b9c09249a9810e13b48dd49718236159c2668463092e357427789a90e3e25b4490c921164d25b63e089a1172a32e413d4917817a027c5b28293255227a2220c62101790fce3b18ef082b70df413341258236027c2e8859b099a135c06e81251e3216f424b405f83da02f404f800f16923dfc2f485ed09ce3f1c22093050f361b746ee859d00d603040ad869304b6017c03f8f410cca0c9c10782830236125ca8c81f509a2087412b93732ac61c7c18683f322511a4e007815705b70b6cb34415b810a346c0ad444183da098a214c44122e507b605e809f0c5618b421481ed2892181c2b389172f5625b40988c41002600440208d850d2525b604f97ab017a1784a24862b0c4e1d8cb6089d526c20af432e86631aba38ac349491783da1784a2485f5085202f429c96c10de629c229cc62d0c5628320f6c4290c4e02f404f81ed0a724c143cd86dd0b3a5a7c27784e71f8e327c03586938c5a18ac05e809f001e1b048d085a7810209fc3328327198514e631384290b3a030404f85950ba2003c0cf44939926322423d41ed817a19743ad836f085207b223dd267092640c4ad341ed817a1d6c32e809f001e16542ce8b7b2d3e02dc27780810a1e07b44fa44298c5a18ac313860f017a003c68d82931e0a04c46208011292a4134020801d0076007c6c28e43017a346c6a887c11346)) (q (ReplayFast.packedGroup 6 0x4d64e5879d0606609403580812cb2073407740b7813e026c229843d0c5a18ac313860f001e017c143803f0e961b246f38d1b0526201c629944b209a52546a8801f006200ec3e2864f06260f1c4cc89a31df62e6c61b8c7512961c3c388914921ca07fc6aa890f16d236d42388854813718b4315800f013e017c143803f0e96026c05b860928920dbc2f08f8120461bb47828c41190e358c156826904bd043e1be83d50f82266c4d18c93191211ec06081870bce1bc45c682e10de6043c45440ef829e442205bc0b70136189c00783d10b3902dea47809e813718b4315860f001e027c02f8287007e379c68d8293100e04c48268c8700821f1426884d3134615242e8894b1ac24d0a01fc03f01361824a248607013e02dc22985932cea00f604f800f064a4dd450c8e2506960d54108820f02b2072c1bf8029007a4c7a05bc0b72cea026a05bc09f007e5eac04d8607289217d405b800f00be0a1c1929375069628c413d80ef0eae0c949ba8a310bea03bc2b081351432110415a87aa826b17d42c784d7009e0c1c77240ef94020054794409b816e17a404d8ef9010e02247a4800f007e027c98280b70bd2026c77c93ed0a76017c2b096a108ae17b40e484d906620a1c24c857907020c94b03979726ea3c2c21381d1041e0a541ac835328be03042c88241060e13543d582570de6438c0778b23162a2bfc54690ed04f221a204dc03f013e4c1405b85ed001e017c2ce8ddd0182026c3ac87570d2607d204dc0b71a9e02dc01f832507021674060809f1bba1e6c36e85ed260a07242f484d90662003c02f8287093215e4213809b0ac23f3426f8f0b0a76020c268806b26ea07441078281009e0a5418382c104821bcc07789f714de2c8c58a8aff151a2c74876886912d639542fe8f8681df1f144cd89a3191625ac644944f01de5ef436a873704ee3794b8e88aa813717b40ab859d0182027c6ee9305001e20241ff82da807f026cb3a803e822f04d458a403f816e00fc2f48ef90996026e04f803f08a602dc02f81172d421d643ab85f306b6055c04d4117813e00fc22b8453087a003c02f80b7050e079c2fa86092892164c2288117033e098c40483dd07fe07b4159964e83db017c04f89092896198472c411780be027c0f683ff00164fb4a708117065a320c29f41edb0223cc408b41e7816e027c01f843d001e017c14385e90bda2e2477c853b14da15849f681ed2222079c1ee82b3162a2aec57f8ec715190ace6f887c5133626644d18c8b16ae32246c08c01156e513c19a965283cf5e5cb0382810656017c04f83a7057e0adc0f341ed8ba21354026964d2f0d06ee23b85f2807f06ec2fa803f1ce904d6a938135151900fe0f680b7001e027c02f828707b206ec304826304f600fc3ab89ed07b500fe007809f00be0a1c05b81bb04f60f640f68451007d09ee02f809f0a3209ea01fc37d289218242fa828707b62234a5c8561060e352c3d584bb25e60af4159854704ce1794ae495c5007d0f6605b800f013e017c14385d104f60f640ab840108a217cc40284770f26133213dc35b02b209ec2f943d9816e017c04f800f050e07b42e883d90bea10a2228c401101110a62e883db0ac2135c026888c87b7005404d43d98bd217b45c481572b9209ec00984f30082321c2b18a3484f7158485241ed837617d40f6973284c7027c2e18cba833f072c2e8819e841717448d741ed80be02dc75541bb84c602de04f805f016e18ac316801103da1d6482c81bb0416115ca6b93ad2ee2053c035830304f612fa129c2b30f5506ee0dd80b7002e18ac316825300210c3611a829d809a09a2143c6ad00190a0e55d8acf163a4bc455241bb80be18ac31680b70022027c0f6845729ae053c0358303037641643ac977120be12fa0f6c0b70c4e027c0f683290dba038cbd585e304cb3ef405f41ed8c5618b405b801103da005c129c01919c659d20f6c62b016e18b400881bb001e189c04f80b70b2e167406081f4837700640ac93ad065a0ffc1d48e3b09e502de316862b001e06ec21e961f013e06ec22b8453016e18b43158081140259d4315862d013e115c229808114025d54193800f29ae4c1498b82652b6d06ee316862b00be027c0f68131209a31040098041127e007c01d82310c5618b46a8809f0c4e52540078f050c1e1f044cc89a316ae31d46448e550bea06ea118c7510d5a1a9a0f6c0b703da082e2fa8e7507fe1ffa0f6c0b70b3a030404f97ab0c4e003c30781ed03eb0c343e289a31912513c7d695a683db03041ff8325084e27740f68a6f16462c5457f8a8d21da14a443441ed8f8a266c4d18c891296513c0c9d6d50a5102de316862b001e02dc21e961f013e02dc2298081032617d4a2485e31cea0ffc9e64193816e535c0a1809f08a6020402f8759087a003c316819303da2eb4129959924ce1f144cd8c8b11aa224473a8efb1b021f747eb41eda9ae444402f8759013e18b4315876d02a24bcc1ed830303cf12fc2cc4193816e535c04f8453010241642e89771013e174402f87590c5a18ac313800f07fe1db40a8828725e60f6c907909b005e0c0c11887ab06f6130c9c440b78c5a18ac05b8131013502de05b81932ce9067eb58837b0275064e02f80b728920c0c2f085e30eb2027c00783ff04fa54ec65183ab05da1eec0c9843b0762087423197a1180a) (q (ReplayFast.packedGroup 6 0x4912080c237022e1f0430789a312965b54080413f8aae11a449282170c9104e678a8ac682031f044cc8c7520e244dc231856d22f2266c60e8c5b1346252c4d0898319161d9c09f8ec102021f0409c899a82030b0cae986f522fe207437e8abf088a04945498e0d1dc6080c080913e827f2b1c09cc6512d91045e0079499158102ee05d8a2c81370e7404d811716422ae458d87c513360c4c3138657001e553c4744117801e189c04d860f0f8226844cc89a3172a31d44a596d5022e2ab455b89cf20ce2ad455797a922ea5554239927e822f003c30786270f82268c4a596d5133231d45ab899b01360b0ca608aed13de28bc5888afb163244dc83881170f6a19f41b38d6702064dba08bc62715f6003c576831325ad03be2b6881d088a1bf45878a2517b65f0cbc08b4f0ab1026e04d800f0c4e183c11b80ef16462c9c55d8acf15e20c5457f856d0ece19448c18ef5154a118c09240ef846e026c00786270f822664077954f16422ae4566865129e103be30787c11346252cb6a899b0ece045c0778139156e4d6c328963a82731f044d28831133231d44cd8c93183a0b0c09c89ef145e2bec56596bd0ada44b489b83b3062a07fc1038fef1aaa2dbc8378b9b166e032474441398f82266463a899b191604e435a82350d421a9c3268463226e2b0c18a94f1076653dc2bf8b9a8273266c64589990ca23a5c74091df232653c208bc7c1134a20c44d1894b1336322c16189db14362ba45768aad1582045c37f906f0c8a38f432141258d6a3c6a077c99918ea266c6458af701de15b435a82350b56118c35341178f82266463a899b19161d9c24c89db14362b945768aad0ca24c8c74095491d2e07fc8a28a97089e143c99d88f0821f111470640ef96222acc7408a9c816f5404577409f95c22c8c5938b1515e23824ac6917e8137026c00794fd297e5b44af78b410fba580a04dc6270c1e003c482876729fa52a409f83130f8a53fc4cd89990ada31d47a1906d12ad017e219845c807f2c3c5748ad91f362bda01ece1b15d1003e077944900be00fc3a586091f0241ccc16809b013e272c087800f00fe59fc19480e3017e06bc404400f807a027c02f803f0e96003c14380ef289218247c081170bea02dc62c9408807b043c04f805f007e1d2c007828701de51243048f81022e41ccc1680b713964aa4403803d190e01042c9858f09a5043e077805f007e17d405b809b001e027c143810f2e6504260848d06822f15842768e22821f512402f874b0c123e04839800f16ca1254954828528961eec6208c870dda20242f28b7d075a0c1c5ce826881df00fc04d805f0e96199c05b8b49013e043c98293431f3a004c7bf800f2cd2002c0208bf7292a00ec018801f209a0a1c07781c50f8a2694418811728124aec92c9171220217f48548b6f07c243ba08bc09f021e4c1401f809b00be1d2c33380b71f3a2d240098f7f001601045fb85ed139660140a88693018200f2087c03f169202dc04d805f0e96199c87f800f2cd217b40a187c51336235408794091b4a557a087c03f1692003c05b809b00be1d2c333966921fe0f1c7ce8f7f00260c4c00587c51336324c19d80c1067207dc0148c41013e0a1ca2585ed02a2067c404853916f902de04d800f013e017c143803f13961d2c0428d1b016e17d430494491f020494c1690230606609432687bb0bca1eac040880907ba045c08780e3017e0454bd5843d2b2a1f0c4cd8c8b0cea07dc48b41178b8616e42de84ad2d31043e0878d0701ea27a49338d8e821f58e408a87c5017e266c4d180c1092502de04d805f007e1d2c68d8085013e272c7bf85ed2b7e02dc12d8599021e053c66a8080816f02dc04d85ed028600fc7bf805f1a36021404f800f159e0f7c0c38116816f027c05b800f00be026c2f6803f1efe1d2c14381351a3610f404295bf139616643e2810f1336053c6458081304a1bcc86f899e826b02140448f410cba4dea05bc03f1a36021412d809b8c5a18ac313860f001e027c02f8287007e1d2c04d80b71e0a04c4a25800b209a004c6438fb901de4d0c07485d1144204e2077c013190e512c6a88deb038a1f144cd89a3134a322c4a588310c921524268937f087a437c37987dd21d612fa05bc03f00be03bc04d809f260a003c313803f00be0a1c4e5874b19aa02dc22980810652038c2cc810f029e0992087cf8100d60c0c25f40b799aa346c313809f0b3a1b747fd969f1f22327a04dc03f00be026c05b80efa8921784811409b813e026c229843d001e017c316862b0c4e183c143803f0e963c1487f944b0022413400994951aa20c4c00f803100761f143278efb1802266c642870f0e2207fc12e88e8816f017c04f800f050e00fc4e5874b021e04d4b2c805f007e1d2c04f89cb001e0a1c0878135016e0f5404d84530c5a0734077808120be609209acf8100d60c0c3d441259f025b8a087c7fd00be02dc1ea809f0136114c316862b0c4e00fc3a5800f026a061c0e6810f162a2b3c57f81c901de25dc0929825051254cc37982828393027c02f8453030e003c546874b1f0212fc3468598821f18b404f805f007e026c2298187039a02dc1ea81350ffa189c00782870e96072407781250102199408741c9813e017c01f809b016e0f5421e89cb1f0201ac13f96a9058219340fb8c00830f2dccb2c96150101) (ReplayFast.packedGroup 6 0x183c01f89df143e2bdc56a96cf0f82268c4a587e30c8a0f240de9356807f018c007809b0c4e017c3ba860f0f8a266c4cc89a3183a31d44a58957007e44dc2fc92d90fbe190c41e8c7b1e1e1c0c6ff4063801e189c02f860f15e2276c5298ae515da55345758ad308da1f144d08999172a2d5c63a91750d0e350c8a58735013d017e007809b00c6017c1438d2f1f2205cc864417d933231d489b924882e71d641ff8159199231b416c93750ac61eac9b0850b2759017e007805f219102ee6b58aec80bf003c307862700c618ac04d818707fe02ec02f8add2c36112c9da405f8c4e003c3c7800f0c1e189c031862b0136061c1ff80bb0c5a0fec3ac817d00be05cca98405fab1e017c911417d801e183c31380630c56026c0c383ff01763c3431683fb0eb21e640178173162a2b843fc844b0bf230ac7d441738ada0c9430787c1133231d4838913701ea118c0b98159017e31b406083b11a56112ca454173926a0204354843b05c2179c1d740bb95e2276c5298a1b15d22b945768ad3152e1f1432886fb133626644d18c850fc237246458c751e420ec415281fb1b6e452c636916d1c1a050c6da90e502060c7c4234063813618ac313860f001e018c1438d2f1f2205cc0be80bb0eb2499c0cf81c904922c8c55b900b1541072657f8aaf20162a620cfd26701762b3c5658ac30ca237520becd2f060a08d40be830d06fa11aa0bec759132a086417682bd0ffa1ea20b9c019001e05641968d8d088d018e0078627013618b4315818700c6003c05d817d0c4e183c933837b02e6308c328819f1c022aba0cfc56d1baa334c546417380a6189c00785d70c5a18ac9c481cb02e605ec033817f290617c4a5d8a2c82fb2b3c5658abf2bc619446eb40bb95e22b04556900b152d018e1ff8ed506f602ec61186510df6368c03140bb80a6175c9c481cb02e605ec0be948301760ea20c3c6af0f45026e04d800f01e20024313860f030e2bbcaa78afd16422b34328819f03923b246698a8a83931ac4590865115fa1d9c3078ab9062a08da0cfcadf08960c6cba28dcc830f067c007809b01e20024313860f03922c4457d8acb0ada061c0e68ec919f9073656589f1156d061e3138afb001e03c45658a67145e27bc00482c30c56183c56e818715420bf41ef831b04ba3e9c49241c98136003c00486270c5603c40cf81ed0c1e072476481cd03ce1e3c3b382c30dea19442b683df063637d410b887d14ee271c5038a8511c2260415582fd1ae649a40fa41e7958e2b0cc488a7a839b189c04d800f00123b24358876701e2183c63983730a1e08d409284bb04d60ca40fb8fa7084e19cc4a88c7524b257a20e4c2c3030e07340f38af715aa072454c425fa39a249212ec9811312232c498883106d20d9c8a591371ae6040c10f84691671085e2b688cb126221fc1b391370c9a348a0f3c6f50ca215b418d81e70f7221fc43e89d7142e2b6454a8831128e260415582fd1ae63b040fad13f1dc507360e68abe83db1d9c30781ed0d6207d410b926707be09245578a99076633a2124c56d0ca208de1ef8ef50f72118c4688d270d4d085e3078767046a4fe4c2d92670c9a049423183df28f255420fac6b10ece183c5638ac31552194437a81f523be2a4c33982fd12a2256c63a88a50492087489c86a683eb2b0c3078ecf30b629ea0f6c18703da2abc561907d1c0107b62b6926703da2aac8c18a9483db194493381e78ada1bd4abe41cd958e2a4c0e4c5571b9d067e007809b01e2002431586270c1e2bb4560819f0ca21bd457481c915a63b24bc541c986362b9450d8a530932155c0c38a971dc626044c389311296452c8908ed110fe19cc338857518f638320cfcaad0ca21bd40cf8ad3155a0ecc1ef91c53036616c54b419f893234d454b81878d661e8a04dc00f0136545208bd6cf1a75027e2ba87b7197e53aa04dc627013e003c3078df10f82266c4d089a31916260c5ca894b2daa026c57c89df15ca2bdc57d8afd2b5253dcc258ec11c5e5e0483186f5088a153c3c0847505f652b204dc00f0c1e027c3e089a312965b544cc8c7513422e544cd8c1d1be2026c19882c3020215b462d913720e245e408b8b2116222c647608bdb1fde053e2388105020660cc705870903fa372208bc09f001e026c1988101022e357c589413fa2b22b3208bc09f001e1f044cc8c750c1e026c198810120e2266c60e8c5b0ada268c4a596d513422e546458df1103a111409f96c9022e2b2209fc09f1be2026c1ff83250a51045e5ed90bc82031f044d08b951306266c6458ae915da2bbc57586f51d2e20743908b6b2d16254c3c08f3511f20becb8b409f801e04043138237159e2c8c59386f50ca22bc457f8b150ece183c04f8ae10ada29bc51b831b110a262c77a91671166252c4a8846318f611148388ec10ce604940818e0d1549027e5918b270dea2bc457f856d162a29bc51b89f7093245fc04f895112b2322c2fb85fb18ea252c4bf813f0b55040611b860f0f82268c4a581012daa27bc5909423159504060078627046e1f044cc8c7516ae266c3b3860f02022bbc57e8acd226e118c1ef91590636344c1b34101813608dc313860f0f82268c4a596d5022e040457b8ac31d82287c3e089a5106226645ab899b19160cc483e94f70dea3a5c37e844519160c6c1ef929d11d20d9c6bf8e0d1e6a)))) (q (q (ReplayFast.packedGroup 6 0x55ea132c03f07e607d2131c99b11aa0c6c12ec3b7210509264ed8a5315822bb41db87c50636266c4cc93d30fc223545ab87010e0643341c441f5801e07e486441e7810a3c6404041cb87be2b1a04fc03f001e16840e5809f0d7e346c1ff81f52a29053e252814e827f5094563409f839607e42d0800f0586079c09f877521921b2404f8b5f046f15b43e0899b046e1f044cd8c1d25b21114226844b0bf220f42b6899918ea45e430a861118b6268c4a58b5713422e5462c920d14963344413884d018e24540cfce13033e264a09fc1e70ada072c0fc800f0f82266c84682370f82266c2d0864f19ea04fa11bcac70c9e5b220f3c1cb03f216840078ae91582079c86483df076e4d4c04f41e7801e072c574803f07e6079a0fcc03f07fe07d40fc42318f82266c60e8c5b24c6355415482a51b9107e601f81f8842f2c3c58d93a9163107e61ff949081df03bc58941f58eb220220f6c61524e9079e5768aeb14a6276c57787c10dee1c844cd89a112d6260c5ca8d3b2c063ed43c0877f2f5217f42ff82a10a3a37620b9c173064a3b520e5c00f0b4200fc7a98d11039643220e6c93915e1072e9fa82e7010a022432e813517d2103a0e4cac1076e1f1418d80bb1336197440a419f8c2a193c2b685a902061a1c0cf8b9281df1f044cc8c7513422e544cd896b191637c4588917f01dd067e2228854813715b43e0899918ea45e44cd8c1d18b62d5c4d08b95161e297c563809b0c9e16aca3b8bdb0735061e7e394c482032bac5768aef0e422bc45748a1b14a61f0408086f51342266477d8983172a2d5cbc8414f876a105c14b83848263006432f86a9086a46ea01fc00f0c5618b401f8131188200440098041029e00245308d85003a40a449f414f8c5a18ac01f8013026200448268627292a003c3078f05030e53a400798451aa2004c00880410076007c01880290f8a266c4cc89a3183a31d44a592d920e23e6c89b8ec10c8610f4c24854909a2003400e810308e611c40828b930f8226845ca899b183a15b43278fef029e1cb473b4187807e3c14007862b0c5a61140098131002201046208d8529d2061c00e82313092112cb0e41878022004cb9d40638ada37ac69f87c51a82266c4cc89a3190a307463a894b1e424b643f190e50c86034c27d83c92005017e35a84d0807f003c30786270c5618b4161803f1a36017c004865d00c660f40cf818703925d1462c41c9801e00240be865d0ec643e454e831b07be064c5264187958e284c5258acd15865c340e48463226e24bc4988c1d128e60ec0c341c9959a488c8da86b1157e112c9b38e08833f003c02f8009007e018cc1e8aef02fa2a5c68d8ac1076e19743b183df063626bc0c9c81511bd05f632e86b325b5018e00780090cba1d8c316862b0c4e0b9c171937b1b0a1bc435892fe80bf003c3078627007e346c02f86bf00c6027e364818d24921dd4161817d16be027c01c847308e21f044cd8999134630745ab894b18b65b54935417d958e284c5258ac92e1a1f144cd89a302fa30744a5847308da4b64c1b8643104e31ec76c418d95ca2b041db83df0f8a0c6c9e9899b1332269446a8b5718ea20c486c838707123fa40ec90cf1799018e161912900c61f044cd8999134605f460e8b57129600e4924847308e2316cb6a926b030f316c5638acd2e1a3b0496c98370c8631ec89f818722d1018e572806315dd026e01c914f161d018e5608a1b14a6276c1ef831b0f9226645ab8c751fd20da41158103020a382c8ba85ab0e5615cc935405f801e00fc68d80632a0a00fc04d84631a36189c307800f00be027e0be87c0813719743b1862d0c56189c7c98fc3081d017e32e87631a3618ac313800f15820edc3e287e113321bcc5ab96a90dd6017ca4d82e117d2123a031c03f0cba003c3138d1b0c1e204461382e72af636143798463263605f497e405f918e361201fc62b001e026c3ac803f001260f440586ab05ce0b7464e86a70a2212d4687403f8c4e003c01f924900be189c007803f0d7e183c03187c1133626644d1817d18ea252c5af90712daa027c58890f91595027e2388473183a316c01c856d0586195c47480ab013e17e496c87e318f6061e2fc8ec1306e4e3a04fcac728a2496419093c90c0258d2031c9db14a6286c5748aed2a9a2bac56087c5076e266c4cc8c8511aa31d479092590e061c046aa806311d216ac1918321013d018e43987b70aea36d413a96f0807f003cbd7800f07fe017c313803f15f2295c57d96cf0cae34fc55783250b8d00fe007809b007e126402f87750c1e018c3e083ff064a05cc2b68df10586266c4cc89a31916307463a894b18b644dc8bc96d503262c44b0d8ec12f8a4834323417394a62bb4aa685c680c71f14007860f01361dd402f80630ada00fc24c82c3133626644d18c1d18ea252c62d913720e245e4b6a81730bf24b64321864518f6147c2ad818d169905ce2b68b0f16222acc2388b4120da4f1c381870106320c5c5b0406393b6294c50d8ae915da55345758aad078e1f143f0899b1332269464287030e02324c63a88311e4220944228d5510be22e4031898b0b560c6418b809f88e22da2031c7b70aea36d419c833b03f203540e28812807f017c31382c30c1e018c01f89f7146e2c5457f8b1d15c217e47cd8931128e1f8cc1b83c926ad00fe00786270586) (ReplayFast.packedGroup 6 0x17c08092a9001e3d043ad865d07ba528c0d781a503563bc485685bd0be617b42ef84e70c1a060cb12819f2a3e087495a41cb821a49820e4cc07159105ce7168b0e8137017c01f809f0202026c0b98c3b035259d42f64173801e00fc02f809f020205cc79881c901361c7c2318b5f1be230220e4c05f007e027c0808173257900f601e818d9626357c590403d9f4e1f044cd89a11916260c01e93a92f6905ce0d781ab03762fda08bc1cb06d1040600892808137017c04f803f001e0d6c080928080bf00fc007805f022e026c35f875b100205cc0c6881082e7017c08b803f001e026c35f8f4129460f743ad88010cba2b3c04f831b102220540b988c91a510636276865d17624a5451e8d6f0d41026e04d805f022e12e204dc00f022e017c364809f0fd6072404d414f8e5a265a04dd24916be063404d818d039a15b43e2899b1332269460e88d516ae31d44188c5b050609ec0f6831b07be3c4cc01926506d208b41158b37020621d40a7909c839b2b1c4e98a1314965c34a0487c50312193c4cc89a3277231d44a5844d241a09ec68081cd07ce2cdc4248b6f04623b0472f8236831b2ba40c68ac107be60020e4c00f022e017c04f803f1e821d6c32e880107ba528c40881c9249205cc350821d033e0cc45ac81cc83d71f1418d8815133507362b68ac713a6284c525970d0f8a266c4cc89a51a8230745ab8831032a4b620cfd26716b505ce32e875b0d5a1abc3cc848f0dd6361409fc1eb047104ce5748aad224629fa04dc7c113322d5c5878ac70396026c18d822d06cd045e02f809f007e003c08b85650ec213b45da8b470be646e40a8815900d604cc4bb411780be027c01f800f022e22543b084ed176a2d1c2f991b902a20564035898f0267198c5bf411780be00fc08b876109da3bc449d85f30f760564ad24117822e1004007809f00220054009904d29d2100400794550f8a266c60e92d907ba2694418926513322d5c2b68d410022004c00a803b0062007c680813e822f00fc02f80ef90124ae440240c79082355440d827f020646ca05dc0bb1629017e007805f2f5d02ee00781cc80c719844e4405f801e432402f800f01de018c006809f0fd602ec4ef8a57143e2b9457b96cf15f62be43e28657133626644d189a51a7e4a745ab894b10622abc3f193c90fbe0c941d883c90de61c04420805d1aaa21944a080c7292a146c3ab81171092188c1f3822d1bd6041c1b64117837a35cc974864a818f055c20083a8817703bc02f80bb17da37c43e2899918ea0a0c3e2899b183a316c4d288311346252c4cc8c7516ae26845ca856d17b6043c2fc92d91a82357c5338d3f1fde483422589fd032a1f144cd8c1d25b211142fc920d0ada3fbc5338d41133231d40f68b5713422e544d183e721de068442688eb018e067a087c10f1621040663e8157003648d205dc00f007e2ba400787c5133231d44cd896b19162bb40b980bb1caa51540b8810080c72bbc5358a3313e62c4c57e8b2116365d1432b87c100c637544cd89a11332184430a831f063a30745ca8b572c064f243ef83c9213a1c04420822d07ce1cdc144405f801e43240078cc1001e017c08b803f0ea220241ee87c104ea266c4cc89a5183a2d5c4188c5b0266299c588961b2e4220f469f8195a4ca04fe60e856d1fde483422288251082217c7098369170a040c0694133822e1f044cd8c1d18b6357c087cc8b14be4f2437d8e551ad6379432886fd1f522d040ca929d021d045e01f875110120f740078ae928aa1f149e9899b1332322c4b58c750203146c0078aed1436294c4ed80bb0df639543288fa9079217d42fe8b8929f62dbc02e8d5503a224546da927b03da2ebc8cf86d481df003c077811715f503be007813f0f82268c4a5899918ea26845ca899b19161dd47d38df101de040410b82750ada2f6c099961b18fe60dc1e583c92f8a5ec40d0410182022bb209fc7751022003c01f8801100a1c7c1ee805f04921dd498892490f82266c60e8c5b1342260c8a093a9027d017e408803f10021c7c655800f013e61d4008805f02610a4e157829085131a2c1b384711c2509ee239827a82671f044d089830e4245042b68657133231d45ca8bdb16d6266c60e8c5b03da08b459b88890dea3a5c827813282031dd457581010e42265a077c0ef15d10a0e01c803525aa287a13fc84916d2040c981427b8c2244da13ac039006a51dc50f426584ee1b52098c0110261017e3b2871f2cd22edc00a8013190e24fc00e86f526463db48ec843d2ffe152402f41f988962b820f3caf115da5404bc04135967a2ba2098d845209a00540099849127e3e8400e409f807e003c04f800901e24fd43b382e31752200409881e70cba04d4abd86f10f9660a4285871d0b7a17b403291b083eb03c48644131807e0214007809f00121d9c07893f505ce04c404481e7026a48b46c241e7801e027c0048767007e03c45d48fa7051d027e04f800f15e22c542fc803f03ce0ffcaca41e7900a20243ac8810813f1f044cc8b57007e07e400781f50ec6099404f92491e620f74400827502360b7404481e724b21bccb0887ab220636fc49e41e79346252c01f87631e62200413a800f02365c347288ac705ba021404498252c221eac0f391030a9224f4325810b0665098e0078ac104c61f1213cc8d504b909d632e81350f32)) (q (ReplayFast.packedGroup 6 0xe2c1e884631f260e443098cb1136624c4af48fd50ca20e521e8d7f5071617e47e783b58c2632c45ec9136874342540068230873b35c4541439b875a0e9c0d592aa872b0e2c18d87b910fe23444d98385043a3b0c3534391825a42545928ad11f6e0c6ca6e438b87d647a21c2cfe92c520db21b7c0c106de0df637d8b0686f7285457a436f84622b9c583839115ad0d2e92c8ad0846308c45734333950235e457b42a386661f641ba8a8515ee03fc7748b1707d6306454e82a30cbe28a41b486a108c610bc23f821d15b2166c02293d101821edc94b43338fb20dd45428af71dd22c5c1f58c19153a297c51389e70e3e1d243f88b11136626e4465883127262e14917831f05460cd472a8d6b084205c42f542a38fb20dd45428af71dd22c5c1f58c19153a297c51389e705461c7c3a483350fe22c444d986fb0ca2232c3ef896f27262e144798d6b02e21404212831f16c10a8e3e987d918322a74774936906ea0da41a58661130a038c2cc859b0a26116c19982a286d32a1457b80ff162e0fac52f8a2713ce2ba401688e1136648bc67c8c6f1e3e3fac0788ac728a20edc30081be866712b422b834b0cba198419980410de61c6c0718c0b2a690d2e61087bd064e261219ac71f0e921fc458889b30df64142199c7bb0cba198434c8b1100821eac37d80e327aa54d410a8a1885473e4c74d84d509a62c4422b87930df61a7c35395350f76198411c937505450c8e35c8c1886430abc22c808728310b6e18982da8607478c75983a885cf33e41f596fe8583499c181860f177e03d4b9985f51e0e030417282c118860b9a181c5c506060304bac85988167171405985990b36144c22d8019085e3f9408881b10b7102ce2e283210c1e470c5df80b3297203b4217806708b50c8619188c3129622ec606832119f227ec51d8a73162e2b8c5478abd078e071477583b90c9219141f483e70a9617fc42488f31aa90c8e0608321061a479450789cf148e2aac53c8ab3038a0fac67c8419136626dc1e483cb1da221ac4a58123023a19243229113094203dc3ee8d55247a19c2190c0c111c222fc1868df711b90c368f28abc8607499c1728cf9136622fc173d2671d510b9646e8c0d11c2232c67c904128650b76156941885b70ecc83a8d6c8583499ca1942b3a03e448a157c5c5234a2efa156c087036211648e142ab8b3652e40598019177e5c7c2df42a18e0e220a14ac00916190a26701893111963d32141c5790ba647b45e9427f878e21da13ac6b30fa906fe20b841905e206fa131c1b1048909263dd843a848b18d4006863a80f3003403c4237846240dc2c242318ada2bd210bc38b160107e6052816d16c107be1398ad0828303ac1ba85d3288e0502030c7b300c107ae0f592a1001107ae1b9954a83cf1edc18f831d0b5e07b470541cd81e22c320e5cb0d00f6038c71c97990cbe25320e4c22f1126225c40b80770ae6184423785aa838f3b3454788cb11c23baa0c7c1f10f762844375850b0de1062e0048ac4830f0034562418387d6425c0bfc8cb221d058e2e2936322b65dc20b0c18f225504c602184aa825b058c579412b83f22bc2094c71514061ea205dc18b02c2071a04fc0150022004c49f405f8e1649f201fcb2d1dc5003e3b38800801b003401f800f0012017c3ad88010cba3d043f480f1013e48448df80bb0bda16f409487cb0d4102ee007800d01e2027c01f800900be3d043ad87e92422197405d86b10d4217b4094d1b9305235bc37540bb801e003401f800900be03c4371405f80be00fc05d88050356154c007800d007e02ec004922b1001044e3598d94821f044c97781b502fe17b205dc00d1016003c07880bb17565c3205dc00d101648a202fc05f001a003c078809f0805026e00892352376004417284f280bf003400780f10012027c01f88051012202c38f8765176e04c40088013190e1ac40c391ba807b2bdc5888a85063636ac32891f8801b003401e8acf162a003c809403d801a017c04f800f013615943b084ed18aa4b3cc2b8bb502a205641d0803d12ed026e05d800d807e017c04d81c90136017c007800d0ec213b462a92cf30ae2ed40a881590742020c01ecf8116cd003602f803f0396073404d8087001e37eca10800d0e3e1d5c01e8182801b017c01f81cb0b722fdc04d8087039a37ec0888129025a04ac0078f311de2200400681e706561ef40f481ef04d60d5c6f88ed517da1f144cd89a1172a5f7c08785f91119079e007808329f613a43fd85f30abe09120e5c1cd001e026c02f809f007e150c29d84870a6a3cc477885e90be600342fa91b902a205641cf83950396183428b87ab06121ef40f4950b2805043e4f3810e839b003c02f803f1ede026c043809f091a1d9459d81e10397027c01f800f01062e248dc8291207638da0e4d4072e15067e192835483072bb45758aef0e42079a04dc19f013600fc04f805f02024aa400780ef035e2fdc2318b5f0f8a26845ca81830e3e32e20c1c00f00be00fc04f8101013603bc0d585ed0be6139c306815f2552528c0cf81af17ee12440e583dd04c61f145af84990bea118c7788775030607340e4418380be00fc04f8101013603bc0d7800f035617b42f984e70c1a060cb0c83dd03d507364d18c8919ae40344a58ac71426292c5d188ff180a483429782d519a1067e04d803f013e) (q (ReplayFast.packedGroup 6 0x5a3c5c4898e868b17d415d833583962c34bcb859c8547065c35580b1184a03641c58c2505462c040f78a8e85470a8c5408a7b1a060c6c4d8827915050a8e15182d195860aee30980f781ee340a151c31b2f12605c46f827915e9065e7de86ab016230941b980d9032e2c0454785f915e628740289347054607ba0cbc60f19f2309468a86330d560dcc2fa81970bf229fc50e8051268e0a8c53d83b724b235ac3798a89056b141c0ca42a38c660c943de865f19ca2e920cbc9b9106226cc49888cb07d6183c2fa81c504461064c0b83b1064a518c7c187bd048a573466240d98bea2c5c5428af701b2065c3078cf91c0e088a0cbca8515ee2c5c58183eb0bea065c46488cb11aa26cc3f8871f027254d456386f30fba1bec18d8387162209c48404139864a04e20cbcb17160636ac84b8ac7062204e65c48df32d1e2e7c4c240d981fe0fac49b893111a226cc6d5836d0fe233e4563821d16061c7c3078b890d421a9c32f8661008102c6355813901620034726880b1dd21d441ba9039160600343df85ff0bfa3bdc51189e314b62a0c54d8af5008a071407f812110da219c68f8b5718ea43c44798d55175247243078f588163036489a8375032e02c47f58b0d15ea2a0c1f587f301ef26cc4658931044502c62fa813901b203dc2ff85fd032e02c489a85990b2a038c1a28453032a2e7caf3952900fe581cae840b181ee44d41ba86ab0af20cc405885990b2a5a8c07181e3032a54a4b03975483c7197c16840b1961a02c457a41978bea04e406c86ab13224d3c78380e3173e3efa07bd13506ea1aac58b82a307d62644783936301c610f47df93551a5e4ca422d80690a1a0c2419a87aa81b31aac09c85d30b8a065c0f18e2b01b22c5c5428af707d603dc3dd8311064a0c9c84b9535158e490c96e88c90fba1bec21a88d5070e2c441388bb081ef38ac3de8b9f0cbe261206cc5cf0ba615e406c8aa717a62a3c5718283038a0114090886716ae36ac56881cb2435036633d85fd0bfe173c2e285d30af20cc41f580b114ae287c4ef8a9921b62b5402280d90c7a185c07b88e1245e458417897ee81ef01140e2886b1196241c09093930952419480080f708463fca06cc1c50fe6565c4d98ac310d60c94b8d812281630fac6818613136626dc4dc886b119624c44a5883119ae3ff41118a77140e29f49c9922f229621046aa885d103636d406c831f0206433c05842239eb2425a0f1c1390b8a173c35585f503c6006c32f9243085e29420b4cfeb02d1078e2fa81e30cba198410a806908b616740718ba5108649b20f1d0171a5a078c15a82bd1e3a490a0cbc1390b9e171435581970f9e088c1a88347057627240318d2d0036405a111c139032e1f3c4e683b1044635ac6ac42238d5617d409c81970f9e273411183490f790d0e5478d8915a105a658683eb02d1088e1ab94cd064e1674921842f25b9065e09c85cf0d561f541a683430446065c994939d00360b462179242832f065c03493d51f29088e41f8138832f32942868f9527424de418441699dee2c3457a8a83153628540228c5d038a3cba09cc03d001a40da08bc00d160500f601e811702722c343558c6515061aac6329037009e2b9c1f581c502d233e43f88a2313c6296c54d81970c96253c41887df241a107438782cb1251065e3078a5b13c6288c0e285491c222b5c022844b0aa2065c472920d2fde0bc420e41979912242c1cb84a682d326cc4db89b91db6252c4188c4f27921f7c322864b02d2107427f90a90c2e18646aa8a23110e2a6a09cc6ab007a264407881391cea06563558f930cba3354610804082731aac078838b022e00f4632970d02720c6c46f83b72a1219743a48814827317e44168a7e822f1aac01e8c650eea279c5138a5f162e2a745428ae907d62c0c0788ac706360edc0ca8601022e235c47089b3071248bc67c8c6f032e06fa08bcac706362a1452f8a271196241c09c81172506088c07a8bcf15b204d402284a70956157428f8b4c832b51443ef8e550de62c4432e874925ee1a8409f86ea807b00f40788feb206e0b440ca8af7162e2a145748ec919f204d49df89b2832b0b4401e80f1206e08c47f5819515ca2a045808ec919f22b5449389b2832b00f40788feb05a240dc11881950d562bcc5478ec9025a4b64b42892318d63e4a0cad03704620cc468183eb136626c44dc8edb119620c41b78a07147e271c53f8de9032a16121b7c9b7129626cc498903704621aac1ba8ec900a616b42d5864501ea118c0db8f9306de04da1b4ce5515d90b4601e80f1206e08c47f582d1038a19144a18c0d125a33e458042d1807a02ee0788b02807b0b4405d8ec92fea00f41ca90f914f500f635582d101763b2454e8ac7007a1d241b44395afea0e2c924839515a217e4416831b24a6237a1cac613213d0b461c5919305a20e4657b856d15d10b46a9c83a10f6e0b44572934b076e15d430989b3136226e492c8c592aba232c46a88310df61c442ff9393179a0e22168c56d249102ee3558391023254dc924838b072a289c52f8a9d15b22ba409a8ac7076e0c6c1e888d711c226cc1c38389083258f463782d101750f46563831b14be289c4f38edb119624c443f858702724e4c80d92a30ca60284111881b020a21321cac38b0c2632c44d989310b56118c7c990c887231aac2ec82a32492) (ReplayFast.packedGroup 6 0x39ca014c01300220054005801d003e5254476800d294a184c98690270fdd007e0098011002a002c00e804118824c644c6801f0b921734c249343209a155c01d803100521acc06597ff08960dbc7a59065013e0c944818d85020223bc606905b294900c6009801500224c64018403b803e004c008801526321f44018c3db003e17240088013002a4c64005929e8053004c00a801126320f6a00fc0150022004c7df400b802a004c008800b26320652005c013002a0044020802900f6612482686b7292a091404d85cf28d2134ca52840908ae23b4510800b003e5812005c01500260044014800b0b264c7c15d9342803f005400980110076007c01885ed0b320304adf97f107f5026ea4a8013002a004403d9849209a263420785d501364d0a207c013002a0044020802900f6612435b8e9a832b01ecc2486b700260054008804100162f3c2e480090b763ba431c409b8136060e1f094a4813703fc9ca90a680f70044009801500f64c64a4a809b26860f84a5282bb209904f6189818281370f84a52807b002a004c00880290ba63efca4a904d1a06026c1bb85a481370044009801500f6174c7df83e1294a00a4bff81a3254e43fa03dc07b0d560f6a03dc013002a004404d880b29d223b4004807b032a04f43f1409b881e29740098015002226340208c41001a002403d94a50d4e3e4c4778da51e221c7c18d90ff0faa026c1d983770c1e4d0c62587f6881f00540098011131a0104bff88ed001a002403d803d248623bc87f92670c9a3ab2201c6ab1f250fee87f83f387d60c4c13f43e1801a29721edc00914b90f461e887d687b30dcc05d43d199d61f621cbc5b90b7e18a43128d5b001634c422343958b36144c783426f8ba601347ab83770b4a021c042937f0f4a391cc36826e872717e457943918b6e06c491143858df245ba1b7c44b0aae32348bf43698b8a0dd40a080e9247d0d4681b8cf2869350443524347a12642b4086949e868b2b0c1c288cb136632c21a1ca5b001a29ca199c5c526c616641578321283218a42dc41cb8e5204e430987b31cfd04e66538ce681ef04e407b8117162d03de09c80bb06ea0dcc07b860f0fd20ccc2d08feb05460c940e58e39173e197432f894d072640ec0348a1885472b4418d82a286670d1407b860f027202ec1b980b10d5600f45538b01038a26442e28ec50b722efc571846301ea0114090886d1a3e316472a84a715a22c9421e865d23a6166a07bc139016203dc62c8e5515a2338459240f7866602c4006880b15ea32b407b4333827202ec1ba833306850d1605d837502720d0e5478335801a2a0a199c13901621aac0e28645128e24c47e884630fbe3e4c15acfb703df00341be419780ca182a09cc0b101760dcc3f5803d032a04e41928e39173e1f8c1d888a1072638aa0cac0b10d561f7c73a86f31f2619743a4937d03290366465810e817702c406c80bb1cea1aac0cb40bb9c9a02ec05880d928a207bc3098fce83df02c42ed80d981b202c4078813999c203de1be87de8177036405880bb18b20da46708ac0817702c407b945101b202ea07bc6ab0162036407b8139183a25143ef81ef249231945d141ef81b203c4670837c82d33e4c3a493fb0dd104e605880d901ee04e42ed832501e208dc0608d1706a904e635580b1226a03642e481390b1603043f183b106aa0c9419383291cea52d47c94139827203c42258ad68273112ca0240f78d5602c406c80f71d9204e473a8f9308c631640b4419f94d224ba0b4c5a1157e2b04a9c8b8082731aac05880d90fc60ec407b87df064a03c41aa80e501b64cfc1be8f930e92149c8ca8fc881ef036472680b1027203dc547989115e503de95f80f70fbe340c76d8a7f13624b642b68669172104e62d08b17150a0e447a38cf881b31aac89a8e4d016243744de85c500a203643e68169162e2a1457b83eb01fe04e43ef8cf90df626cc5888749005904e63078feb289204e4a284169a1ba26f402886ab01b24d1c3e691350b8a393405881690c1e3faca24819f18b20d1c561419f8c1e184c547833503dd05a689a85c521ba39340588169056a2a3c0e28645128e21ac46590ed1b561f8c0608ad10762067a15ac6ab016243744de805101b24d1c70a86450fc60ec462c81c514f60c9472a83552c8a038c51c891e82d32c0470a833281b31efc89a8e4d21ba171406c816884730714541416982d22c0a087ca851b562b1a06cd1350d5602c406c810f0e9208e432f87bd064a39d2151c38b162e2c045478e9515a108e64e688a1139a0a8a087c9cd0472043c151d6a325b908e62e2801b0cbe28a4350842f09121e6c11c82450f7a0c94b104239810a08e206cc9cd226a17144de86ab01b21a1408791db1d4d043e3308f55126a020ca2540d9937a456c3cd84d9139a44d42e290dd1c9a1c7c3a987550e920a8c20280d9018216742f286070bc2043c8c442a3937a456c26c89cd064a0a8cab540d98b8a036458b834316010a8e0e58e3907d619346ac86fb12dd03662e2963d136226e44b58831175e5c9a058c6ab0162306406c85c5206e03c486481979f26122c0ca40d981621aac60c80d90ba640dc078970d0bea0edc3f086f3056a432206cc6ab0162309406c819705460d140789036868b0dcc50e8df300a24d1c1a483450bea2a0cb478b89123d0d262fa8af5068f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4943e9800d101e1e4c1d2846b26d606cc0d681910bea5cccbcc82e8824b07d4950936b0d661f4c2b2800d08be0494176815508e61a8434f821d0466095423f807f001a1f4c407835b095a1eac379920525e63df40a2838b0f4249641a28ad086b701fc9eb859a85db120c353825709aa1584407415582aa004a092c45f03ea1acc3e9936b0aca00340448235024a52149fc87bb0a9a203c68a830506b6101424482ed096611ba22fc6b303ea123c22f8089046a1a5c9fc448fa6d6159400680b288bf07d4359936b0aca003422f87bb0cbe15340aa84090912456c22d8607275a5dc2244c5950b3617d488883032e6505562a686610f764dac0aa832f036614149ed97550a55117e350869f0466117c043848f06c7563c1b1445f801a004ca71845f23b6122403f98112eb257422b2c5d306ee4a82179c087065e153478082f288e711cc654432f8032021c197455f87b215763598559901e3652194c32706510b9e59482e71571154e58b9015154d02de5778af3016e35145eb454d8cbe198403f4547891628a229fcae314ca2c7a007c8051956003c29cc4010025097e17e86f504be3a0229acbc9151d14ce31793e28a531d843b180128a37006c00c85c908fa16e42df81b10b6914660048ae68a2b08cc5ea4329865252d41a4451180ea2a4a287c46d2402350a159c38b15862bdc5408aaf056633e2286cb63156502fe05f807e8a0b44647aa44f3802609143ac8ba888e717243588485167e151423944f1801a2a6a274c6fb1541076e32d88e903b61a1a1a4c3490d3d137e4178e9e84032abc5588613001a2af2072c0e50401010602085b889a30c9c194807e81bf037c03f44cd8a8a0912265c6b31f11131e7d7844703e20cb6196807e898b006c3309016897f1f643eb86b7101d12ee09081230142035a221c74d0e9e004a175c72b2ffa1dfa15ec81708862dba0f9c325075905d61bb826900a212ec263824882bf1d747cc40cb864a057c5bd80ca82bf0c94044828b088e0e9c1758d5b02be0d641aa90050f7a05d410a82bd0cc617140348fe701e213c20bac089064a40143de85bf042a0af433181f300d213c47f3415f864a111c14583a71ab60ffc05a942d0b8a28e45df90052a51032e19280cb06a60d54bec83a7075a06ac0ba801281970c9426297d9051a0d643de866300fe4bb405a83a9097e004c0d980cb02bd12fe04384bf081113161d383ad092a06ac6ad8013097f18bc75887cf0b7912f629d86f082eb02d40ba942d02ba1714312941a897320044018f0d0366004a25acc67195e48e2258d375069a1664289859a895f33d458444a595be0d7456d449786a22c2224ac3ad074e06ac204449388020ffc00944918c120022070c0e100fd121e7bf8b8900fd11ee58f8aa72e6e2b4223bc28d2b890e9623f845309990a06034828126ea0e92239c5bf072216e21e9ca8f0e462a2215ec2bd04290d2e22f922282b7197428593fb02b5064e35091970edd05a62e085bd090a177a0afc1b31e0502063918b2680ff01fc040408398ea0e72040c0830102004a0adc6d90d3d042608486f3069604247c087130de61d2432e8241161a05440ad815f0de20a2c3f083c7157a5fc40c9840882bf1bcc58b865d0e9255bc586899916ae3e040af877514e627ec36f94e5157a0c4c73788fd1ebe17f45b6415b82123e04379865d0e9255bc4cd8b0d02a226944188c930e26203435783d30f5e11cc36f939b02d213bca7282351f5e2af40ad83b12ff511ce58b8b0d0de20a2c3f083c7157a5fc42048477010e14421e9c1091f021bcc58681510e26203435783050f3e05a43f083c7157a5fc46078193836617ca0b4c65d0e9255bc4d288311f021bcc36f8b0d09da13bc0a894e500262af41e38e6f082e17d41ee85ed1fb633243148ba48213203435787490cba1e9c3d482ef02d211cc084416995a20e2c18d81931fbd04263a486af101a1ea4183806b16560c1417787a7162e197437586e90a664e6c00981490f8a2694418847702d20ea41d883d30302061420f8abd038a34045478af30ba204242cf96e5263905a632e87490dd21bac19696e502d111de1ee81af034a105c20e83c7038a2af4547837101ca3d3a239c5050dd1052e0a585f082d319740b4446f932a09a2235c7550ea6004a22ecfa7140911662418fc288a32cdc4138b6f12f61c3c94387430fbe113627e8ee2888319748d4443b960210ce0068af488532b246d58a86884b19747e4440f801a2c2214ec00d1615056e14e815a87f7456c2f490c3048a4b4c28a906087c35a7ca7685f087b70c6c561436f86361dfc3c0854d1ebe0fc45fd8b3686c70064a5c41cba8924c120ccc6310c5e004a0cac035006e236a0c1c7ef05ae1fca080c9d91535032e2de85c91c1d027e28a8594813716542cc85150ed501ee2e284850d623b14020cfe1097900ee58f800d160900c630080298e021f7a00fc227182900763db87b31b7a1fb4882401593322d5c11389a1172a1a0c3da836b06ce066432c868922ba31d462b836301fe040c7058b6921d243ca009c183209a002cb3487c11bf2183c30981012929004635786a2801741341f0801100260054005801d3092007c3588e72803f002c731401d803e52540098011002a002c00e80291aa20f840e594a48053004c0088015001600a448886b307c2) (ReplayFast.packedGroup 6 0x3b8c8e5946680831724639804f0d6212140204031a79200c46aa980f251e1fc22b4d2872ee9159e30c92cd0c89156630c8e4e8a9b1ecc3db8ea48a7f5f7cc1942b38fd60aca11bc579046d14ae3f589e08a1b0d7498342eb8c9e0baa0fcc02303f1142e3098a548a0b193c8de44e385762c320f1c01b03c507ae00681ea85d3054c174428186560a02212c749084900f61ec803c82bb399419640e38eb637f203fc0e300fd05360a6807e82a7054c03f40dd81ba01fa06dc0db00fd05660ac807e816b02d403f40198032057200bc01702b9044600b8110899709cc56244c580062a2a259cfe30b71002e0cc9873001512b66108a3900fd0e4e1c98b16894b4e8c76b4491901e41e2247d2db0749103e2b68c60865b0cac19643a580261d7448443458f661f7c2bd867082ff103ca9140159342266400a8b9516ae31d4a1b8d9d020a1ecc3da920b21763ddc426400380060d140018b1b14d628cc4f983a51572123c584800d165250ec0bf864f1c2e3b44887417f8ba6000c58d83a515722c24006943b165229ac51989f3101e05fc3ed822706ee2a8a073c0e70c121662247c5d30b2a17d41d28fc08347014c1b481a28907456c2414489805e27e4994448393f24ca437444738626193c81a446f844e2d4a0bfc17f26810d8e189836288bf103c59443a5965e2c22173c0c107e5000e001840f101d000e207800306ee0dd44f98a3314d62ca4a1d83a51571000e00182e715de117c56f844b081e2ca457e8b1316ee340a1d2c3130749117e2ea86b10fb50b9e2e987d68007103c001410b8d62424c239809982165222001c0030b9a1df2001c45f0b9a2ca426587d900065e642378099296a16e42df860f01ea0b9a237c54d0d1e042c2df445f93e628cc5358b2915720c4ca1d8377074b2a8c1b1c20506b7443c1e38f84868b00245844333a89216542cc94d708ae1daa197c0e92461095e0068ae3164a2c7c32b80090af2095c09c832317a60a0c1978ce719b65efc4af4257801a2b8c58f8009165e2a3c5928657154e08ec580833309220cbc12b91ea865f003458b8ae300122cbc54781c50af22c7c592826d154e3a4411d832517a62c04be58cb3066625146c1430b8b9e12fa136c67b001a002409c86b9061617142e985cf2efa01441368a8f065e0dcc3e68373038a003459287350e6e3edc51d89fb068603fc72a8d6b24b217f42ff83b107922b445b794631cf20c9459b81432f9618541f4884e865f19ec004800d0616173c2e2977d04da0bca185c00d0cf60024185837706e60bcc33d973f0e6628bc53389ef15120fcc15d80c115f63c1c2fa8c16861704e4180c6b90fb10b7e5878881162d0ade0458733161e022c37d8733027207d415b8af904222d049f542b781161ccc0fa86fb16822ad459782bb150d09b6006808b2166184c6f887330e7a11b453389ef04da4fac1f5831330865a44a75426d8e6607d4597826b85762a2212bc96b0df65f2c72a86cf064a17d426c9740842317141914139811607d438b82110d7a00bc00688d91f4e04e4bf0821682733e9c6f8826b0816129409c8e4116350846045800d04220dcca7988b0842307d40458211001a22c412c826d0b9e095a136c00d042e23647d387bf04d6184c4e184a50fbe26cc4db85f5119624c44a595b3079a09b42e98595087a54b2136c3130a6a03fc869819523663f447fe951d08d244ca135cb250a7e2ca2108c00d011607d412c951328c609ac3ed85d30b9e0842135c00d101d084602887172ac20844a24826b0dba16743cd807f00d6138c8218fbb0ad25a3cba585ee84d7003429a88d9087a16448ad83550bd20c9430795a3001a085c7d38df104d6614c4e1426b801a0d0c4fd8a3b16522c7c9ac8ae284b3203c81c4257901e1f6a0c8c5c507a1022e00686b3011604961ec855881db1eec75d854c811707d42b281250b9e01442e286b3001a095c26281910f9e022c07682f3011601441348305098a0c1c1489449001a09ac379826d1c7609643dd849524ce0adc8ad97930b3a183c0608cf92e6626cc4dc87dd117e20c419d850c856f197c2f490c32b4209d623586a684db5124136426b80a209a4183944904d609b6035826d0d42405c352846b086a430a136c54d27424cca135c05104d20c1ca24830504d6142ca1e9111281909ae71d800d04da096635090170f2e115482140ed84b23bf410c80691f29022e00684c500a23e9c0458269132a510c10c806900ca03b43dd827504d503b67d390170d4a006421780ed1cce167213ac00d1a2a4e840c9ce6722ad022e045830b01120b7c34b93788117022c7d3800d06020adc0c9826d8f7609ae24a885283231acc13a8191101d095e09281f50aca08742e2800d04ae051455e4257801a095c46583c705e61f841f586fb17cd095e18988db24aa0a0a0c8c26d04d61314183821882ab0fac55e414594f22abc15d8ab2824b07d4359800d0fa604940a2880f0eaa1d4c0aa4145824a07d435987d326d61594006880f0ea611ac0a2848f03221a941b190168323095c0d694030bea0642179cabd05db3edc5a042578466095c19785f32bce52e212bc15705e5051609286b30fa60034950880f0f26051412b869d09a9051635981f5024a1f4c006880f0f260e943ca846b0aca4dac35281450f7a0cbc03f94b9096651f20a2c6b303ea)) (q (ReplayFast.packedGroup 6 0x69e32e87bd09a20ca4277848b034e092233ec7490dd5037e06f80be8cd31c8c6e5465ba2220c0a051c0d5000a028a32cd7f11d1a139c38986070be2141c0ac46479002200c1ff81988c7701d407881868c6b1fac0aa8c108c6749640c345dba8325eb422d859a8bb340bc2e3c467136116ee62c81868b6f338458345b596862af22d7c65d2cc1160692081868a731cb4b9244e98eae14e4402446799165f9c33842b596822aaa0f7c26d03b71fe40f78fb7056a16bc37d8a67145e076c2db8d2107d6119c495836330b613a2233c26d0ff20ad42d781db0b6e17547d386b72ed50ad613687f903b616dc15a85bb0bb204640e284670b020df430785cf197516060ed85b704da1fe47d385d928d23edc70a86450fba0fac4738cf888cf09b43fc8fa7056a16ec2ec81db0b6e51a47db82bb0b8d0ad613687f9037616d2136c26d056910fe1b8832e84db176424687c1133230349c5870f14823dd4bf685da83b707bc7db826d0ff21f044cc8c0d03b60fbc3f986190bb1076e24681ef1f6e2664606938b037637c44d08b950b025f7c0ed85a10e1e176c02a83cb0fc617fc4108cf883b707bc7db8467037609b43fc848d1be2348438785c70f8211b4842899b1342266459a8cef1a3e2e546068c751d46076c2fb8d991e3e39ec59b80ab11d6205c26e843f10a118be28993a088cf119c15a45f78d0e0b54340448187de1202233c26d0ff206ec3e289a5106226645ab8c0d13422e543db848d1be21c3c1f585811aea4a3477993d31a920682136c26d06f9002e4058ba10a66002a136c5d9001a3edc24684671a421c3c1f5826d25d61fc44708a2f14ce1cfc6a4892888cf26cc136c1bb0012003413685c709323e9c059800d1f6e0fac70188cb091a09b42e381bb001217146f884e9044e3674614836c8167084423380b284db12340dd8df108da0df42fb89b31c06367427485d904da3a0a2fbc00d1f6e340c2ec45eb801a2c1a105c47d08a6082a246c5f7037718bc24687f906fa022c2748fa703761d447db85eb254e24aa317cfa703761d447618fb68bd73e9c24680f70ff106ee1be8fa7091a1fe435585eb0bb207bc7db81bb0b5e0aec2e385c50fb2022c316c0f706f118ae0ac80be837712343fc85eb1f4e17640f78fb707d61aac2b2859109d20dd44958075254e061c68187f30b8e0df4307854723865e640ac81ba8bd712342f587f88c4f174c64e462586f2401a311c80b001e14dc25c448d8bb21c3c3e28999181a2d5c311862503de3edc1f58d031eea33e49e987f118de171c30785db05860b54009836d091a3ada311c7c51332303431182b48c4b189c2e386250b5e043404387c5133230347d3862b1f6e33e41be860f1876122c53a46258c4e171c0c487c5134a20c44d1894b133230343878fa7105a0714312862b1f6e0fac64b93d3083a1fc416585da8c571d445c746278f8a26646068d030569188e312831b07ea176433d87c513322d5c7798c6f0fe61c3c7d387750c32176c02a86fb0c45189637d8aca8c4728bc69b453b8a8214ec2f4462188d63284353461b8c52189400945f78df62c622f7ce071a4917ae0fa837c8bcb01d40c340998b7e16e408680990695176e37d87110341176637d8b108baf18749e545c78df62bea2ddc6fb15d916de37d8adc8b6b15e4004837c8b5f1bec54441a98d5a15843d34019803206a400b4019817206a400c42a19aaa0a8410386788b5b331c39e92b08b470c4c94645818e7a2fd20c5c66d0b01061e2d18187031603dcb9945a78aca169676481a28b47061c87b42e799aa01fa0c3c5a51582062c0c38acd01622b1400682e70b8a168a173c187159a2b140068ad10b4a2b040c580b1155217d44e98a4b14260b9c2cc45a395862b4455489d31496284c2e9813d14f50b462e993aa830f2b1c0c38ad10bfe17f416845978b9e3ffa168c7eb0eea1694560818b05a22afc35885cf067d0b4656385a51582155c2d385af05a2168c4e98a4b1426165a168c4990316169456082d10aca2a4c17e894f106216b2168c5af0b4a2b042d38ac70fd61dd40c58a7b0b6a1acc12c82d08b6b155c4e98a4b14262a4c77185b5129e168c2cb45b585fa20c43ee88188b5f169456085a7158e155c2fa89d31496284c4c089871312241c4a588310b464c942d78a7b038a1924307861315864d8c8e1843d216116be24c85ad8316169456085650fd60e2c0d18d051551169e24c8ac70e5e169cb96897d0e5e185c41945a7958e185c2ab87eb0eea062c359856504b229ec56181c5272239122d2c5f9158d168e30c87f48b2f155c992987b0f0e1cc442482a08b1f13443de426f8c36317a0c5c187158e163cab38ad10316169455f826f1526168c564822715862b4430989d31496232c70197e90b2e4e4c08281031c1632da0f3c1e706d509be35b8ac304de0aec53d45a58b1e2b0c56886131592193c4e98a4b08da3ae4aa385a395a2163c95f8ac28b1f163c56242c18b8a119c16045979592089c568838b0b45163e0c5956715a22b242c78a93044e17141c58597196e118c8e185bf0c1e03d42d1d70319f1165e4b38b9511a226d42c9c36d208233e22c7c5c515a2163c160c323058116462e987d88b1f0ddc00680090ba60f422c6cb2f001115360ff854d0b4515fe297857e8b0b155c5ae8787235615fe16588488af7) (ReplayFast.packedGroup 6 0x47e029811f039a2bcc1b4957106ca014c08f81cd15e60da455e83c70b9a56bc35589911ad616bc592436580a6047c0e68af306d22af455385cd15c62c7c102864f06c907362bc81cd0af20e4c2dd411f823e2a9c1cb845f962e2bccaa2843b807a0a521cbca8f15c62ca417e8b1707261c1426f41c1962e3374594411f8b8a047c0e091c30b7e06c4a0c83948383047c5538a8f15c601140e093630c0e2c320e0c463162e2b8c547843d0a26129c783890d018221c40e0411f8556047c2fa918f26c50aae2e291c30b7e06c42ed411f954e2a3c2e28ae3008a2c5c23182ab1652155c2548903121a347c5e3887112923924245845b0b36030408f80f5310616f2155c39706f2171489a8c4923220aaa1cbc0f7163e3a449ba80cb2d090d961e3847323de22744af846f093a39220d5c0dd0b3101865808061160203fc23682271ae2480c49b87b511a211720c6c1ab002d045e1928665096201fc1ac40fd864a12b41468b7508ed03b65948b5d162d00be07e8a8f164a2ca401786f7162e2bcc53989fb005a395458685f50bfe17f409c8aa701da2b8c2e78595087a3ea44a88c8b12d225fc5d78bb322864e643bf84d9108a01742a788af122a136c0038bbb07025dc207ec02f15e62c9472a85f50ed20bca07cc0fd01f22ce2076cedd00f717ac4c3402f8af20734b83402d80f600ec21d80ed08be00ec017802d072e045c40785971b2a58ba08bc02d022e0dcc0c6800d0d11045e22f80ed001a06344de90370cfd00b601d84f106ca0034016818d01da117c7648b43156100b61b2800d00f6117c0c6803b005e3e9c08b868d0e3e2c1c39387250059045e08b8364805b0bf42ff85fd0686278c511837b0fc20f246aa884907d235cc01688e08d1b063433fc00d1a762c1a1b2c0ed00f6117c01d802f101e165c3e985d5039a0a8a0cfc19f226d03b603d8365001a2bd40c6845f06ca0034076868d0cfd03b60c68365001a19fc0c6845f06ca003456b8b0301da2c1a317c0ff1082355442e8849239206e418f80d725f103b6541862f09962a6ca608f6915620ec41b980ed1c711a362b281a30d130be455846839dee374c541467f960e40dc69d462f831a155c2f589871f4e3b8a2f5c045038a155c644890b1296048c8328e9f018236821b2c03b15c617ac5538365005e18bc54785d3067d18be0c682fd214601ec01d8b01038a011407f812110da260caf589248bd700ec09c8b0c89e313c4553445d90462c02031c7bb0cc2197c03f8062872f045c851425f88c60e5a085c32d0f7901ee017807b1892097c006810a86cb00ecae1407b84be003403d810ba06e48a203dc25f001a042c22f802f0e3e151c81c83650f76198403d86a7090a0e1405a92ed00fe2efc3fe830308b90e162e28f070c5e166a03dc6610b8a1a6c2dc8e2703323c1c2cd82350a26013c03d845a86cb00bc12f810b08be1c7c2a386a106ca2efc0cc87bd046a13441bc43658b8a097c22f802f0e3e151cb3081870d420874006818d01ea0e14976823315360bf41ef831b06ca232c4708fde870b171422f802f0e3e151cb308187070a063478385f50dee1f9212fc385005e063401d880f20720e4c69d410b86ea00ecad88375031a27141c2818d0dee00341ba837708be042c12f438580760e1222fc18d00761a240068b05031a00ec344800d0cfd0be6a608b06831b117c01dc2f91a8a00ec0c6440baf822a8a17cc7eb005e0be419f43d3856a1ef217cc7eb007613142e285eb15f900ee01d82f91a8a174c5a187eb005e5dac85a42f98fd633d4851403b8e4600ec58842b58cbe198403f403b8fd600ec1e9424385f21c34492403b8e46102c3f5802f101e00ec55087d307d60aeca328afb11ca41fc058894b204a3a7201dc7eb101e1c8c205802f022642d46808d4520720aec57d402f856a090c01d87230d062bf415a8717005e3e9c3ef85f526c64eca341c03b0e46131415a800d0bd70aec851403b80762c42197c0f10c6500ee15a800d164a17ac359803b0e2e00bc7d387df0bea586c9b18afb0b2a184c2e995ec856b2c1c2f58fa70d6600ec584832f138a097e54d82b504be2ac2197c5eb00761acc5818a9b1f4e0cc4029832f206e17fc2fe85f90282296c4f18ad71506155c77181c5008a260443588f3200612ea197c2fd065e2a0c26f8ad6865f014c70c814186ea174c0a0832e8bd7102c2f58689001a1a0a344d585163d1a0e582867f8e422c1a2f5c40b08bd00ee358840b08be1ac4205803b070b17ac592403b8d62102c390803a848719fc0068b292b0a2c7c3588ae3164a1c9c392865102722a9c53989fb14761c5c0178fa70d0616742ca90a301820a0c2e98557151e011408f886910da219c4358c8b1306347c5ab89471b6e19cc3f087df124a0e14254913302e2090c8db836c8cff003433f8b248d0700340789575030d0dbe32c8e8d07ba311424340b79456298c4f583eb06c502c62e285c90b9a02c49d986892c361bdc1c987230d0640dc07881870726582405b8b450bf2180c30089b3136a2a1452f89e7144e232c4c1836f22d62dba344c5c50d0640dc07881870012069c03a40b18b8a40dc00480b10c761a0e81b80090bea1a0c04586858d6619740be87491806186c33380128d074ecc81b80f10b0102de81b80f1030e002403a803d15de069cb0d86f7016d))) (q (q (ReplayFast.packedGroup 6 0x11b407f8b5718ea236c6b884650c0a025c48c4073832a342401281df11aa0ef418a92570fc60a9c28188250cd621e447480af00e600140ea838c832b324c1de83bb0fc502be68488d52f1a0754039cd0924ae0a9c1de87e30a06077c0128845115e209443c88d5062a35acb7480af00e5051e6068f7280e7051c03983e305325e32051c00d02ca077c46a8c93077a0c5458589e3160627647bc92570fc623f46b585030bf22dbc4228841116e22bc42e833b01461f0c64094bc82cb065492b81ef02ca23540a186f3077a1f8c2fa914703d7202ca348d0b0e96200c1ee81b32f1a09c4376911b0a7a4d8c279419582ca04045864143828605960808c93077a0034021821302ca07ac5798195001a010c045817d0d6602cc3a48f930a7661c4a528a8f2186199c2ea84ef2b410596080800d0166324c1de831502c9084e080800d0166324c1de831500120596863810102c906564f88b2882cb174c5478b170af209cc5e94143a06e394a080c8d516820f94379978d04e2084c0f7829504fa146464989d90fd60cc41c0851107ca23545a081ef02020c5412e860f2abe050c69f85f524261bccbc68271042609f40b2850321b2077c6498c8b077a0cc41c082c11f4a26e441890c70ba60914aa981890c9e32f44748d55015e2f72080c195192604020cac21307020b043f58feb15ea3e944d988cb1a7e23541f2955f02ca2d04281978d062a43640ef8c93077a2f945e59345032a35540ea856a852b15e485c8b03001209f632e867c84270c5464983bd04262d0c5778d3d0989084e5a08d3f0a0623541f2955f02ca0c5486c81df077a324cbc6833b0046355406085f51e0e2f2c0ea866b0e0a28cc2b58afc83bf0d0c0ef8a53042629bc0498091077a0f9469f841b0bea2374606827d01820b6a13ecf0714ae32c452f421399260ef418a8f5b03be294c1de83430fc617d42cc859d087a297c3e289a11346347c4a590d51ffa170c3098a5683bf394c1a1925700de01b402a88d519260ef418a83f506765e34aaf80c90afa051c4748879115a077a0e6c00d144502ce00680b31c862ca2059c00d0bea02cc004803d039902ce00680430bea02cc10483730425097ea24953b23c6356c5df425388a64eac2cd4209801a010c2e7830083cf1ae459780510f9902ce006804301662c0458b94490bea08241bb8373151e2af413980ff038a38d456883dd05da1c54802828516ce0cb40f34209801a010c35c859100a21f34109420382b20eb20f3c15923c50736006821283974bdc009419bac0e41642f840798b96133c26b848500f104467628be3036204420c2c7c117fa1e1a0a5d0ed151d03b659480ed30a22cac0a58cf30f82268c644899918ea26844c18b17072616d42fe85ff0bf217d421e8ae314e627ecbd58a8f1bba16740e28b01018223cc0918841107223d4025844f1dc618f48a2414b96561f044cd9259162e2b446458a7313f616d4338867906620c9432a81f70fc233cc1d88171054a0e4c2fe8225293903b658b8b2b16521f0424c85571342260c38280ed1ed6249417a82fb029604b4224843d1346252c6448a7313f628ec5a087e119e62af40b884130bea35540e096330b3a1614a6480c103360474547414b8e0a1f044d08d1f1336322c40e84a30ce2437c33c852d0caa1d1c5a08209111e25ea061c1850302052c27780be80f703742cd4061afd21cfc1f689608087018403d8abd01860d942e781cb0d6e0f1c58f864f154e081459891ef118210f462b8b9508de3924021846309a5072e03083650b9e030c58f8aa700f62af459482fd0399030e03d82f300c21ac40618f9308fe197403d810b2ae1030e03086b100f600bc32e87bd00ea061c802832d08fe0d2203dc07b018603dc01740c380c21ac45bd918509a101ee0308aa7163e193c03d832508f6089c4668c57172a1a1c6de852d01860a8c2ea8375097d030e23184d1084212642d085c91e6616fc23a81b1120234c441d811906ea01247a28ddb165101ee58f806101863a4414a8061163e193c553822700f6030c2e484bf023e07bcb4284670bea2c344af8f070d0e0d3412f411f8962032a03dc06100f6030e58683750012072c0748ced240d01ee5808aa7163e089c0308b1714e627ec51d804f151e071407f8b0d0012173c151807b1652030c2a485630ac24dd408f83dd06da233c644894b21da2e64325411fafc60e9c1d4833304fa055c00940c38d6e00242e791fd26fe135422b80892a1e14ec2a193751e6e1254129944880f703fc11382fd0e0a01ec25a850512fa2374101872d0af501ee5e38b5718ea053c0f3406181862af41cb8a8f0806018407b8b290e0a01ea030c11f154e0e5c547806115c5100e1c9843b1a71030e061824d83de2d02061cae3154e0e5c547811f1602030c0308aa7040a0e5c5478ae3008a047c32e86ab0f7a1104188821d049a226c5ab845c8487118c2368403163d030e0228b1714e627ec51d8b290aae27c458681870186242c7a884ab09522c7c21e84630cba26ac08540c38e0a08144ac898711864b9c339905d04863de43da86550892210419e80c3103501ee5718b17154e01ec2a9445f8bd6228a030c061163d0e5e1b285d303462af4ab883c71ad62c943f086f31a7e17d458685070b32165406e8d8b08b50d9622f95c2839b089c10284732131) (ReplayFast.packedGroup 6 0x1f8a036c3c73072326c8f2405580aa290c1218a6f00da0dcc523831306ee28fc1e3818511c222fc19d8d3d0182294c7658f0680db090c5378055148601b42e2821307a101b602c824302ce29ba02cc3430fd60154521824314de1acc02c8125148d01661a1805914ae090c5378055148602441f594b31c6a237c07f8101147e292c2b2825680b3297c02a8a43048629bc35980591832291c1898185078e23843f188bf0bea17e48638a5280b30d0c3f5824314de015452185c514a6071c6808a4680af0534035405580aa090c5374055817a29ac036806f00ae01c402a8059011e377c049809501ae26043c28729068506161e3983882cf002452d40bd817a291c0b3983930060ec41db83dd14960c941f58a730016202c40288031f0613320b3c8e101af227c036806f00ae01c402a8059011e5f946ef40bd84820cc41e3983911c2227c05e408f811e291c02b807100b201bc02a806d02ce09640d0408f8436059c1928a4b011e035c5378375017629ac016809301220f7c8a08e930839035e10d83251496024c04883df18f21072047c05700e20164037805500da059c0d08093012a023c07b8a6b005a1bdc141408f947e015c038805900de01540368167034229bc047818514d5029e2298594811f29bc10d84d10842059c198831100ae01c402c806f00aa01b40d0824113fe024c04789bf04121f0c4cd89a11346322c62b8c89049e074c0ef86ad149e194459a824b014e1bec6a6881f01ad077e3dd808f01220ca40ef8a5685071e0c10d832514960f7c51f89891062519452f421b82ce086c0fb805700e20164037805500da0684848889d1916379210dc05700e20164037805500da059c0d0821b148e096610297c1195e42420c2c093012a1bdc0c2425781e2296a10dc167048629bc10d8359076260e4471898304ad086e1218a6f02ce086c12bc25701ee29aa12bc775005a450210dc21b147e03040478091130221ac091421b82ce090c537805700e20164037805500da0684049809506ea26ec07480bb149e294c535802d04361e12125cc99011e024409142438f8a2694418980307d60d0a110c1ef0fbd077e07f812082cf077c5378093012a1f0c4d0898302ce466c53541678126077c537808f02ce1f0c4d08c570496093a0efc1df0cba03dc53592411c72292a109c7eb0685077e049809503be29ac3828787148e260444f917c83bf077c0b3865d0482110488f813e83bf1d2452381670cba090c10981df0442092e10e844083bf0ec40498091113a315c0ef88e314964eec38c424382ce3e4c2208bb1086a08741968221149601cc44e42138e92291c32e8213043a088444e81df14960eb43758f8102a2296a110c2050126023c125421382ce1102104c7c317e242420e0c6eb0f5204a416c830882cf059c53786ab14d609040e080bd113e08220e0c16714de1aac5358093011e02540e0821d049e227c4c0919a8383059c53786b1149e1aac535865d011e02540e088a3113e242c4c084a908c61aa438f91408383059c537909116f61ac43558a6b0382241c104c981012602548cd41c1864a292c527865d011e025486a84a90cde118c3548d85005e1c7c5eb41678f86268462b87bf0482024c04780bd049e424410e81f702ce1f1c4d089991a3e30345ab82090d8e084c1ac83b10381084e32e832509a2292c23f8d8518d229ca104c65d011e02543a486ad20ee1aa20e0c7c3190260e20cac4530b35059e8488241017a2dec26880c1011e02443e3899b1346322c60e8c89024628fc0748a5302ce1bcc337858b0bea141c52d4167812602544e88a4f0d5a0614535414ba2ba088465b852d08e902ce32e925080a335dc322404392a219cc3f081f7076254aa017c04300a2059c01786b3067d00be586816716521c1458f864f005e2c041b28051162e010c0598595087a19c44ac8c8912163a1c57197f706ca01442cc80c11602052c58b402f963e0d940b3802f1652014458b804304b21af457187050c9e2c3405985950912385c38f917a82cf0d940218051032a059c0218051162e2a3c0e0936b06e608445868b0104ae09cc19988b515a107060288167161a02ccb974167961a010c0288b1701661664060816715a25dc427384ef03822a3c0e282db157a03ac03583730412079a0e0cb2f01ce03741ea8f8100d60c1cc18416780a2010c0b38a8f032b0ddc1e84167816601442cc804300a2046406080b3162e0c8c8028abd2222121c1e385f1061a13bc649810b11be059c75a4051962e010c1b285790ba6173c5e98a8f15c601443598195157a070413984e315a202cc0459799090e1104121860f043a3d920e0cb1706ca174c54780510b9e15e45e985c5005e197458680b30f7a09cc1fd8ad10b3a042c27783e0832b010c2af805186ca174c02881951579014658b83650ba62a3c0e28b1f0b9e2b8c2bc8bd3008627ec5398b0d01660144594802f04e60a2456889471be651bc30781c080a3010c35c83650b9e174c02883730f9a2c5c2bc8bd3151e2c3405985c504ae09cc568946f0cb2345463841c7807a15720cacb1f151e2c5c4fd8a730af217142e7828317a62b8c057894311ba22ec4338903166211b45478b170662010c12089fb147629cc0e290ed06be23dc94d8337038e107c1f383e900ee2cdc45c8b6f05fe154434a8e9e815f)) (q (ReplayFast.packedGroup 6 0x22404282448723100c0c242e9a15a3b145f186ad0ea60e4216eca7d15aa09cc56c42cf85ba0aba156c2ad055d0b1e1138b8324aa0f74415802e85373d140d14291a49618e20cbc069032d071e03f859880fb02243de807d232d05f60be8aae81ff2a1457b80ff1b2106c612280132c4e20120cec65f077d066e0d88d308003000432b87292f4e1fbc4d989b11c0625ac34085251f6900065f78dc718ee066c609819d038e245410487291f6a41543f087df02e20a6c27c81950002136a0cdc6570e52066c4da916523020b3c237939883371ca44c18b950f020b1c43740c382b2066a040c02d0101021e0b8825880e302140ab807100361234043832527b606cc2f984390f79021e24680710036055c04382e903361652043c48d0912030c2e9808705d2430a043c48d00e2021c2f08ef90b3a0a4403293aa8913055c2468488891f33e401740c381861236038823d09de198c8619449050a595c15f924a818700340ab80c30c1e12262f682e98bea0882061c1ef2ef25e1a038c157018617b4ba9800d065a0ba41428e6100e1030e174832d036606c4a9d80c321850ba6196808714ea06cc0ab83af0ee60ba2040c0811645030e0ab83a923c6139c49980c300d50a4600d808528920a442ce8eb324951086210807e88f71cb490f447582b217c2239ce8d26ea0a140ac81f2853b0a74a88446fa4e225fa232c1c3037a2f740c2446191e64f240c2445f89c62c0a22ecb051a862b5a087c10f15ed10a62148af882b7056c56a43c5878a3c22057c2130309024e0e68184806700cc049405580aa02ba228c03300aa4c52224c055238d03e6019805501f10a8602a82a088770154019862e883700cc02a853888070154019857e87f70154019856886c70154019836286b70154019835a806300cc02a8030857b015401982bc87e700cc02a845083f300cc02a81f887e301540198e3087c700cc02a921c839300cc02a81c887ab00cc02a83f284ff00cc02a827e837f00cc02a81be827b0154019813c8513015414443bb80aa5272063c03300aa031a1d0c05516a90e5e02a80330aed0e3e0198db4871b0154afd436f806640221b2c0550a7d0d36019805512510d1e019805526490d0e01980552e450cfe02a803310410cde0198055301d0cd602a80332fdd0ca602a803307e10c36019923c861300cc02a928e860f0154a12430180aa143217ac03326990bce01980551c190b6e02a803320650b660198dac854701548b9429980aa382a14ac03300aa44ca141c0332089096602a908a84af00cc89f424f806601547fb424b8066015487742438066205a10dc0331035084e0198b68841300cc02a8b3683bf00cc02a884c839b01540198848838f00cc02a882680ef00cc02a80768377015441241a180aa211202ec05500b9067e02a8840832b01545b7418580aa355209ac8d9026a085a0bec2bb14f1059e7028e8282b70aec53e41499c063a0a09ac2bb0a6902de55a80b7153d04960dd87de802b0154019846d002a1f1a080c31b159d035eb628b1e819f1ad432e848e817b197c33093ce803300642df40ad81b65f7409d40998b960d1c24289910b7e1984bee409580aa00cc46a831b168a3e941fa901b1de64a342978ff700ee02b405488af11d23c941c7829b0d9900de26885d1006d00e6268803781d20652019c0bd0066035c51b40358d6a12142e58098806702f40198a1f144e00d401c8613272a16c2019c095145600cc01a8039020241fc50b8125140e00dc50d844b094e24344388d65144d00de0928a07019e282c04a8a2b020241fc50b80370066171464e8a331bb6117c51340cf824a281c04a8a2b020200dc019803502261acc507903914360c4c0674125812a28ac0808037006600d42e68e1d141e0c4c09a8125141504d635997f8824b081461e4101944e04042e28a1b012a28ac67a8a3301ee34045074101812a28ac0928a3301ee283c51181011416022c76586848203202c51d8095145603dc50786ab006e00cc5a98b41113a123408087490cba061c2a39660824b1dd40e6880e81af00dc01a8c391095025604a80d7039a28ec01b80392e0232da06bc1cd147600dc01c8a0f01ae28cc0928733145e32dc51d8037006a259c5ca88d1136a04d49c28a12826b0c9433d90050f7a198c511800906de056403f86071c4a5122092c64f0cf600dc01c868b12be2e544da8b450fe21fbc0c383dd0c1e288c00497bd0cb228ba06bc1cd06ba28ea05ec1cd1475025651b803700723012049c31d258502461008ab2811f0a341428153029213940354071810a1252037c06f0d6619743ad86a1046605f4038406f811e0464359875b06ee3934262817d0cba1a84119806f0aca26ec006903715ea003457387eb074219743ad869f08c60034048860f1e8210040098461021502462d5819f126204d44a38e0915ad023e19a86b30eb6197434f84630d4208740be823300de00345818af506f609cc0c3808f1c722ac2047c1c51eca38d430783dd1e8101c632e875b0d421a7c00687bd1f8a056c9fd86eb00d235ba037c65d0eb61a7c00685470332525c7a084072c4a40dc036cd3f1561012e3008fec80430154010914d0095016602a802100662dc202ac34300b2015452b82bb14bd016602c824314de28fc0b38059048629bc52d858d148e174c1e3806d1732) (q (ReplayFast.packedGroup 6 0xc4c59886ab11762c145ab82c6812f27647298b41117617d483486f311a607aa036c0c5030e025c35b8ad701ee2c14327804710162c0c0158a9b00da2e5c541846d1c3a2bd2062c0970d6e2b5c07b8b050c9e011c405802b15360e04786848d0c1e066457a823b08de33ec541409781ee2c14327804710162c0c0158a9b0f7e32d43e98a8300da061c246800b0c1e2bd42379891087101b6a05882c808f2c0c0158097030e01d40368b09008e2b9c01580c515060dd414d40c5805e01b458480f7160a025c0c3802b1536278cacb88f300c2316430b86190bfa17fc0494097805e025c0628ab0819b0df45a040c580562a6c4f183eb06c5025e017804715ce01b458480f7160a0314583802b012e173c1858375023e03345414097805e011c573806d161203dc58280c5160e00ac04b81a31505031601593091535025e192802f008e2b9c51c810b19aa01fc15d838515e901b60238ae7005e1dd41ae8b05101e2d0c2cb8ab115ae025c670806c812f2b5c2ab802b00a600bc382804715ce2a6c4f18187012e2bd47f58e4107ee1cbc8b181a315060a541518943028e073204bc5570e0a00ac54d89e30b8a0da454180450fbe45ac8b885f50bfa06541fb8595087a12ac4818907181a26047b98b5d00df1cbc104406d8e0a1dd458384032cce19444bf846715e9011e2578579206e01b40238af51fd615e401789e3007a2c141808cf8808f00bc2bc903700562a6c4f183eb1a7e2ac4257803d160a193c93c806108f2602439987e3160e0d341d883b7079626cc4d88187033e3b6c465929d019621745c1939307c6046406987b70b1100ae0159037018900ae581802b150603cc35c8b090aca2c143278377042203142fa8705008e2d2c5ae8af5130225549b1404780562a0c07986b916121c1406285ff0bfa0ddc10885570aca2c14c2d85d30bea09044f1871f005a1cb4395806f01f22bd423680970c2a07341a38835124a011c18740f9a6c63c1c157848313f2528204bc55708da19241d084a9037a011c41c81de80df1c14327894700ab3b448ea402b8f7e278c08c8b03012e3fd456b802b160a01541b98f11188e1f5c5848af50aae11b414c802f0e0a01bc38f872d0e5620043078113196e1a0c0e28947077e3b4449885731e6a03e42d8411392be25947018c8b129626045e18295053e2492037c6c31611015655880971fea2b5c0158b051606046406285f500de2c241448af5038a155c327811913c6285402a895112862374433983f2a924a6c324987d06be048430a805880df00ac58280971fea2b5c5818119018a278c35c90390bfa17fc57a837b038a015471a894310ce0f9c1f488f325360164090402b812e3fd456b8b030232031408986b3156240e457a837b038a0aec017806f027a00ac71a413d960e194418981c5161200b437a8b5d1302261c768886b1196252c37f954906be04846b391b32536016204bc0971562287408c80c50bea04f41148af505134d8c1678f068453025c5588373042204f45828b03018a278c2fe85ff09c6309458481c50512155c382894713024a6c492986f068d04f608c809715620dcc1088b030d66312457a837b07b22c24359837313c61c1409e806f160e07142658397064a5f2a09ec02f1c821c7c016865d1c721a7c2318186812f08a457a80971016117a04bc097160a08a457a8b0316120aec017806f05f1025e5818229018a04f458485fd0bfe0f1c0e28af50232278c1bd8e3507ce0fa404b88e11302107c17d834704ae1cac8cc40979da221ac498983f0242025c02c429985762c0a09ec22915ea278c405813d005d08a606285f513c63c1c0608b431612202c1ea802e818b031403642118f7e2b5c77b8f2a829f17149b18a090c1503160628ae7029e084424e414f829e0314573837315ea127435c880b0b222c0c2718a82829f3c4424e40c5818a2a0c58182291eae2b5c14c8ab102263c4470e8b05029e2c2214cc0c5150608a414c85cd30aa127214cc3c7053200bc0628a8304523d5c56b844b0af22bd411894d1124631d472f8e6f1ca62c241be848d00de183c22e4299818a2a0c1148f5715ae112c5818579092e61542e68af529a226b4491422984522c2414c8b0507b201b214cc2291612202c35c80c515060a6456b8d3f1562319457a8feb1bdd0a661148b09018a2a0c1bb8f44845315e41a8414fa8ea2bd2066c2bb15e9031669f8ab10af208a456b8c730b922c0c57a8231066e30945848461160a624438281c513c6185406289471302192c23d8e5f241a0f2c12b40c58c22185432787050232278c7688edb1262380c86f8bc32f8a20f422280c5019a0d941ce81fd029e0a62230c33700de088219bcd3f15620cdc58283d909390cde69f8ab104522b5c63985c91fd615e41188b0306e6193c5c889451af108a669f8ab113c633cc5848c2507b200bc5828b030c9e1f7cc0487110452251c4a18e03181a16b423083371eea1fc439f81cc84531f7c3889809038a112c2ac8d791f2e128c2c58583018a03342b78185042607341f6873f04524e343f844a39246303419a8337270d12766798b0887ef403c71f83f688c70fd4231850a891b061c5d084e91001122681b8d3e88df2bd4113823b0a1e2a0c2e9823088733bdc5734403960e2c0c584802d0dee2d721dfc8c51a850926124832c810b) (ReplayFast.packedGroup 6 0x2c0c1108deb0c1e03ba116c02b1616278c15283cb033e1f144cc899b183a0f1c55883b7158a0c941d881f7045a161cb8d8ab0845b11143368033131508a62c396cb01a5085e24285c0842340b43f940838f8a020c4cc420389a212b20fac5f505ce16620f5c3e103d503ce35c80f283d713bc32e8f7f0b3a36ec21784a5002507a611683e706cd05864d2883113322d5c1f48161083100764cc8c0d07d631bc67c89a1172a4e2c0f39105003a077c3da831f10ca0d842d4810683cf089c75e41cf8e1611320d8c7770a461f840e683c903090286189899b19260cec4d2883113322d5c6be89631dd6067c05090d6831b0fac5f7935119f105ee3b1819882f33a3424341659346252c4cc8c0d0acd05764cc8b57181a266c60a821f0129053e6a48d7f185d051e0788519028e053c0078ecb0511053e0788519091e26cc45f8d3f0bea166406091e4828f00bc0a7800f028e061c76583310b3216540608453065a196c1ee87f3136622fc8f2414f8d7a1f4c407802f078e0cc416081210173146c19686bd0fa6203c802814f24e6543c203801308860c1414580b90d7a510c7e582690f5612dc2618e270b3502e61018447052202e42de414f8cb616642cd825f0a26182c0bc8b8a805317f40144147805e05944d88cf8828706e41f79764827f086c489413d8dd64dc43d640f986264a62078c0f9027a17e401585790fc600240789731007a5da209ec9e70af204f45598143150a03e4017802b01e204fa0a1c0f9005e050c2e6813d1566279c1f5831320920d6c3358b40828704f45598579001e00ac078818702863fc209fc343030d04f62bc804701f215e401e8b1302531c14197802a823705ec0e7411381e200aa07fd0e5061903f62f7901a808f03e4004804681bb0b8409f40d190161aac3a88c9d01a22ea429986310b661882068c80b1899024604883850cc6199406e40918122120c1568528812300340a7936300d214247ae86e9171a1d840cc8013021a2efa007c00f0055023606480d1015d003e007800d101e00bc07e818702261ae407f80f70122059446489b1011a2d1410e8441056e046a07fc00f001a203c08986b901fa061c017800901e604a404881651192237c07f803b2d5504a6089800f001a203c00480fd030e183c1b98a1d03ce512408f8cd51efe5d4cb3e96a504b5047e0f79258822703f40c3831b001a00bc007880f023e01d407b95252e6e232446a83e50c1e097207ec00f001a203c01780f101fa044ca9280f7049a0242090c1ef0fc1044e006802f07d6003c40780f101fa046c30787332f9e4baa07ec0710c1e6014221900500d260b424384730bea34fc048400f8c1e003c07e81210236342c7f58129030e03c43e985cf022504a6090811b01fa183c6858feb005e0e041f2812906361c7cb1e8279136104a607e860f0242046c685802f07ca3fac00787bf063604f408f8f110122059409488c911be26c4004952520363c549468c6f1d42314411681df01fe0f54432803b105a2faa09ec0fd0c1e048408d8d0b076e00bc00781292a4a269c177905682530e0432e8441025235bc42b827c824300ac090811f01fa003401783eb027a024407b95872a4904f6006802f07d6048408f80fd001e0cc4953813d25d654943ea862706f104f6006863a824300ac36481f500560034017813d030e0f9407e8f110d923a84090413d8056003401780fd1e221b240788ea107d6048609082b70fe104861f589b3119603fc01d82011b622a0208fca9d00762a6207ec11f01fa18ca08fc0fd0c1e00ac08f811b200a399c243411f8056003401795230e46183c7cf411b962200ec57d41178e0a2c4a07ec70502fd00ee30980f9005d003e00780f901fa05fc3828633005e184c7f5860f0076401424385f5042e018c260403b9fd605fc01786130076085c09c806328b503f607c802f001e184c7f5860f0d561adc35c811b0012044cbb9400f8c1e03f400786ab0d6e1ae408b8805100210043ab81b0822f2c3c3078feb01e256d4089c071300a40142218715050a60b40ae86ed04064e6c93b400f9626003c07c88d8801f183c5a18ab300c6003c7f54063864a1ac435980f10f7a0d3c15a80630fa2166a07ec60f030e0edc07c8feb02361aac796952281f3003401540e5809a0dc4072843e8197068445c40c58866085a04bc3c7068247040608675087a5a5a036c3c921521f8201cd02b005701b4584870516063864015806d16122d0c5588097018a050407483750ba6014c2c88039099248241ab89c90b3e5f640f48bc0818b15e40158a9b00da2c245a18ab105fa025c3828b030f7e278c54180f90e3e031477189250aaa153c77b87e107620edc1e483cb030e032c07e8af512a225644ad8b57191220c48b082d7087503f61928a390af20ec41e483cb033e23d479381f706a60d6408b80eb00fe03f40c68f38818b0bf43828989106249043f09161030e0ec41ee83251fb60e9c51c807f018903e617e925912a61f840c3898907620c944188a3922c20f741d483a71e7202d4062c2852615025e0368b090e0a2c0c0158a9b160e00b432880cd156249644a987e1030e26044bf83b1064a3b4443597cb1bca38641ba81f708ce2a0c1ac932715e901b60368ab1019a00ac54d806d15620814023880b16061d2c6858097030e3c3425c85370572))))) (q (q (q (ReplayFast.packedGroup 6 0x192c0288521093e17dc3a28cb8824703a4ae3402181062ac40668b05023a2b141928b030072269441889a31296322412080170bea17fc2fe813f087a02bc2ce80c101d22a0c0e2812300da008209fc0391336322c86f87050e2204fa057cb030056126421e859d2c66030407480af00fe1ef454180f5086e071409185c10942333209fc9e3160617fc2fe8195116e0474562832500722694418899b1916193c12090df0cea1f740fb8813138208e208ecb030072269441889a11a3e09044f1924122e2316492c83b70bea17f43888195116e204c0e292b30c822a0c07480e50b3a43d456b40cd848200ac5858b0313c604743e0899b1332269464588d516ae20c40638ac507be0c6c8b88fdf21b231647af82ff0bfa032a063c08315620c9467087bd044208bc15a8da0802f005c1be8b0701062ac419381d100562c0c4f180390fbe00a44cd85f50bfe322cbe58fa91bca1f8421e82a50b3a0eec074824106fd02be58180c101d24b945414097827e136a041cb03161a0f1c2448579019a020c69f87e10bfe17f404b8b4300562c2c58180830f8a266463a89a1172a266c64983c70fc21bcc69f85fd0bfe2c1c12e8ac506622c243a580c7015e022414583ff19b21bb43758e3b10f5031e583802b16162c0c3e28d3f0bfa17fc1e384890af2278c05083dd01dd02be33d849913c6183c0cc8af508ba452c23687b30f6e15d4343833925920a9c057409780562c2c58187c51336324c3798c85160e0f1c12e8ac5161a278c582875b01c64bdc26c8313166202840b082a707ba0f9c0d0819501de200c10489790c1e0664408854b15ea1dd423487410a61020e583825d158a0cc456b8b410de62d0c584874b01062c1432e86ad08b2038c97b83a50d3e100423f93fb1c76031a041cb0300562c2c2448b0715ae00e44cd8f7913c634fc2fe88fd00ba24540d088b9033e23d40c28b4316122d042fa89a51062324c64580170c9e020c54d94bd0d762a0c2e8809703fe19bc0bb8af5041606aa0bbc38f049a2cd40afc3190435020e56b8579040a2fcc04b844f0b86020a066c6c90199054e0398ff0814707fc1c780a2829f00d456b40c79e720cb41d483a702a60a2c52e40a383da1f7c3f085ff054a031a00bc02b16161f144cd818f0cca005c56280a302ed005e0158b0b02be2c144d28831031e005c1ee866503a22c0c4f1832b051a37443b086eb27a6053c37987df0fc230bc5a085fd076207dc1dd822515610166581802b1616318c57a401782be2c1400b818f10121d2c584870500b21f820c7c15f160a2c340c7802b16161f0c4cc8c0d160629044d08b951336278c47e80731ef22b141fd8619301505de31b8ab0802f078479c8933035a05dc00b41e1958a33540fe418f99aa2ac20afc15f0eb619945bd81e103e212f40c7415f80562c2c586866500361f144cc810b158a097c5818665181a2d5c6928c1515ea08740af818f0f79097e0158b0b1a662c32117c02b16162c1c1368fa8842332144f1845083fb097455841c7808a12ea053c0a7038d023e015821080af0a2c142808f00261384275805683bf2bd4541837b1af5073e38781948363193c2d683fa81cb17440729304823b00ac58589e30e0a073c08e81b10f862e1c4c18b9504560c744cc90df17863cf45ab81fd06ce0fa420d8f2d079610340ca84fb0f0d073e0158bdf161504763ba802b16161c1458287c51342260c0e7878103be466467984fd0239077e0158b0b0f8a26645ab899b19163cd418e827924aa0f742068b0d1ad6077c58341cf960a00ac58587c51336322c4f18307158a1c140e78725160e19740d881d10caa19cc0ff8ab1064a12b20efc811184d06c64f1802b16160c1c3e2899b19162b143828b4119e62ac4192811d084e552208ec9e300562c2c1838ac50f8a266c3828b4115620c943f083c9076233cc0b889a1130626645ab811d24b6322c0ca889304be2f0c0ef822f06ce10341f4878103621e1a0efc02b16161f144d089830e0a254c7718523039d04760158b0b0f8a266c645870513c60c443da831319e61f843399549156205c41d883c903ee04741dd82251c31073e0158b0b0f8a26645ab8c0d1342260c4cd896b1916278c1838ac50e0a3cb41e383cb07922ac41928269039e3e341f58cf90fbe09e40ef87b50ce6552419a811c83bf0d9c94683f3255e077a13ccf35063a0d9a134c7051a7637947d486510e4e14040c288a7121e49ec36a81d504ed073e67987c51e5a0f241e583c7076226645ab89a11306266c6458705039e1ed418e86732a92097e1dd81f70482517c81b41cf8e0a496c3a383f112ea25ec1f4819511320d9c0e78f35045d04760158b0b0f86266c64582a50e0a278c3da81d7063e33cc33883e32a92021a02cc02b1616193c6e481f7078e2ac41db8ac507920f2c3278b0300562c2c1d887c1133626844d18c8b13062e54bd88c8912960bac1a8832513c60d6406080e915060714091811d01f6095c02c95490c9509761c08039158a01cc4cd408380562c2c9738ad70ca619d42118af50ae61744041425b93c60a9c0c2802b161619bc2bc87c51336307414190370b0509364cc8c7513422e545ed847109ba2142116ce5b00562c2c3e2899916ae0f2c152857913c60614430822d0f6e15b42b8828303a60d9c1b5925507ba0fa45868107206e) (ReplayFast.packedGroup 6 0x64031802d005e1fbc4d989b51da2260c07140e7802a003400c80630116044c4078c4720720de494980031c864d8a071c0e31d7e5ed42058ab880c7022c08985a5064a027c07b880f002a01c403187bd2f3240e415a865f022a18aa045c0190116005205ccaaf148a2a0204dc6ab0ea21fa44058ba10972188c15c8e4d0f5e150412a86a6803300640894091955a10441e280591dd6035442d81068033401400c813f0135006600c9005012100663798e67200a00640bb801500e2133424340b5901e027e0068014813740140bb80b9016a28e4192809b0db61b641d582bf26c2027c22a806b0e3a08640c08bb10e9e1e2c3c687890b3208fc3ea8175199d027e2ce859503020b4204dd005017205dc05a8091802a063c5b3401982ee02e480280910032026c0a680b48137171450480670cc6114c218842f05562e342df85b901ce12cc08685450c710066048900502ee02e400c806b023a026c04f80b5865a387c085409fa00a024400c806b023a026c272940d0029026e05a8a390cc613948d34019812240142e280b9050a00642ca8f07029e1eec19684312cad006605c8091050a01a400c91e3065a2d9c3054019817217140488019050a01a4802839902c2182a00cc285074e0eac3dd832d2cae2d9c21a8018812317140bb80b90dae027c36d86d91f961ef471c810b0756026c0358f81024e17d40cb82490b3611f42459111012234fc45841978b8a10bc2dc85e3032d049e2e285951e0e10bc88885bf0b72049c0bd959e81370194997809a82ef02e47ed8177031e005204fc517013d063e145828500e26014a2480130a7a484c23a83a3147105de05c8fdb002a05843dd98590659058651c8159075d053e51c80b5075d02e605c839f200a28e409fc159002902e605c8014823b17141ca40b9801a01c420480b905c607cc9ba84e7281902e68028071001a543c20492ab027e17b42f884ef0216047432e8071001a091414485c5017104fe2fa9449305a345c26340b981720de4185411d8ba606aa071cb1315662c448e78a9c81a706f41f78418819b008c0128340818f061c56740af805e2caa056d36d09290276453890f04ee49ec3694039832a37b2015c415033d0076332809c802b005400e8ab1042200e200ec02b161600745a8408f9e42444c0c2401d802a30341f58015003a2a0c3f987f1160607140158b0b002a278c3e29353134626941e4894b106210741658335010740fc7b140298052216402c80d302da3c2202cc0a5215500a643081cd17d60b541b640219a824cb42b8824e803b0cc4010802b16162c0c00a83eb00b204640418ac5064a278c07494cb299217d428993751432048c0fb8a9b0072023c3f189a1133218641e48c57181a00741648b05066a00a42db4021a06e00843f1409587ca0bd42098875032a0a5c885400598de0c6c04a8005049d02a61f28bef26a23e92041c02b16162c0c4f183b70f8a1f84024850318b1012618d83df133626644d288d516ae20c473883870712106420b82970152119200ac01515ce00ac5858b0300922a0c3e389a51062268c4a5899b183a322c0e289e3206e4f240368cf30fc61f7c387805d123a0144116908e809b1ecc3368d2a80932c0c00a8ae700921f9c387802b1616005457387c1133601343d987b5206e493a026c01515ce01240158b0b0f82013411893c90ade15b42b887b713322d5c08c802b1616278c0b08711033e219410d810706d608ac10f81d3160a2a6c6eb814e809b00540158b0b16062b9c3e089a51062268c4a5899b183a012408c808313c63fbc474929d063a02b41f38711009a070c76085fb2d96192c222824305b102b67f784191a92070c026c19f07c621741144049810600540104045983a322c2c1858b0f6615c4069885f03760a941548676804304640158b0b15ce278c81b87c507920f2c4cd8c1d0fbe1c3c0cf885d0042160c7b0858a80432ac408c802b161633cc58187c513361f7c0108a9b06e20f244f183cb0e1e017448e819f10ba06144d1894b183a2c2421e844b088a2b5c028804d0d7606dc02281d1000a034c11b85cb015a11f426940458fbe1c3c141925303f23502010c3c913c60f2c387805d123a067c41c802b16162c0c3e289a31296268462b899b183a322c00b81fb04b5005e84780510092104c128401580562c2c0418ab1002e00843e1899b19160114074801507620edc5628325018e0d6458281f7042a2fcc0cb8d9e802b020c558804501d200ac585802115362c344f187e30fc217d4379837d260a532c2ce8ad715ea456c0718015160901160158b0b1606008454d87c3134a20c44d18c89133231d45ab801701062ac42bc89e31506071403680af0fc6206420c85f50bfe17f4178819f032a217425d8045048e2b5c05385c315ea092c0ef40af80562c2c581802115361f0c4d28831038a01b44d1894b1912266c645801701062ac42bc89e307620edc1e58ac5064a031c582864f019a17d42fe87dd033e30bc33888f503ee02bc1ac8421089d03363e189a51062071403689a3129632246798deb11fe192c0cf805d0a42217448e81c70ab500862bc802b1616020c5588b0313c60334582864f007226844d18b951912252c08e8ac5064a00846798e550fbe1f8c906870f07620f2c0cf818500ba21744b9891d02462a0c0e28deb0976)) (q (ReplayFast.packedGroup 6 0x2fa006c61b18aa1b14331815880175324289812313824dd4a1740098f8602ba001c7bf00f6013c00581870766010c00188e1136635b47d2863f0fc5000e017800f005e003401d8afd009e000c0059267119649540c3901b01ea0ecc45f8eef03fe081c1ef833b00b203040668907008600247d282b313722ef41bb883120de0f146b692c717d6095c0db985b10c604dc56a82bd026100ee027800b030e0ecc45f8eef03fe0f7c465800324ce0cec02c9255019a010c0048241005e00ec01e8d25136226e441883c5008e01042bc836f0ae6194c7fc4047809e002c0c383df00860ecc69289b91062105c1778d6d036e22fc77788cb0006499c92a821d203603d40fb833b018200241bb813b04ce174c3598046808334944dc883107664b1c4d9893101fa040c08283df008215b41c681c8805f027c017800b030e0e2c02985a10006499c02180f12e622ab44ed807304fe232446f89b1251a0242029c053009f000c006804f1571014e005818707be171400192670f7e01cc61f807a80834494572403d87ca4082006c09f0016061c0018075005e03c4005818700060034556807307ca237c4d881331f4a003c2e680f8801b00f42b2802f00160b04006403d8016000c0218047013e00bc00480f324ce00342e282e5028e468a006c0030086002c0c3800f02a605f2004c09f00a6000e001800b023e061a001c003008e000c004800d143a010404f800f0079010600485cf001a002c0c3802d147207d462c402d89a23ccc23e819b17a100260068003013e01040168191001100b604f802f001a00b40058187013e00bc001800f001a33e44db894b136223544d988cb00860f9416e831b212e0ee48b890d9138e0654214893108da05242d8873d0e7e0414104403d805e002c1c5803c808300bc005800306e600241c5800f007b43ec02a400d8006163400a40038006002c0c3800d01ee490457e400d807a1acc07b800d00160054bb485f50082069c86440418016058a01ec0f7013e002c0c3880f0fa602c462c400d9d92003407b8040801b03c40018ae50b2e03dc05a4003802a0194006803d00e204a40014071801a00bc021803b0016061c7d289b311961684032800b030e03c4c13406581ee0054006802f0016169c021803b0b42061c032865d2d461ef47d284d1136626dc465894b1ef601f42fa8e09101e165c038407d89de430c0f5406580162eac0c340438112010c03e8a9d13ce002c0c380f1076e2ba4032809b005e0f940458b0f286a0c6c4d382e50ef60bdc20c92590e7a06e438781be811701f40458043023218b204dd46901a20022045c09f01e22ba40458b0f00fa2a74021830b15b2002411d8af6811701f40058187011202ec72680748113013c589407d80ca01f404f819101e22ba203ec065001603c457485c500fa1ae477482c1005d01f6005818706e61b2c5594065813e2bdc02181190016061c017800f1f4a03644d9405380161792021ca8501e22ba4032804300a6237c58785a5153a03c457485d30016061c5268b130d563ba403a4065950a03c457485d306ee027c1e840538cf6002c02188c902e5010e54280f115d2174c005818700e62acc1ba81410fb2014c35b924109890026078800b030e010c574800920d23162021c09f00850156005818706364ce480d906b2669013e00585808087002c0c38043034601d2021c2890bea002c2dd402d9502002c0c383b715ee003c89e901f1f4900660f282928017044c005804f00321efc02a802d2ee601ea016c055001600b4079800f003207bc0278df100fa00bc1f580b92cca0c940214055803200b4044805501e60194236809f005e0facac1826b1621019602a87bf00f600b4079800b003207bc03887e1143a0f1c0a24055803207bc044804f1be2019404f802f2b6a340c29587df1366173c2fa805480cb027c044846d093200640278df1001600bcada83eb1a06560c4d98e030f2100b600c806500323e9c0278019005a002c045817f013e3a62045c0890a0a0d7427840898032013c58c86fb00162be4587809f005e1f8415d8015078e2a1c5978ab480fb002c219407b813e02ba038c15b15b1002e038801900f6002c017804f00fa02dc08985c503de37c423389b119f2183c5df91c30fbe17d47839363270603ac190941b1ab6115c0538407050201aa03ec071003201ec005802f009e01f41fe811303de37c411383eb08ce23244d8859280fb01ec089801903de013c005802f1be20fac2e387f080f7027c00c81ef0226013c6f885d9005d01c600c806500e2013c089801903de17146f880f30646002c55b973f005e05543ef896f002a17d426c91150be101c608985c5009e01c4079800b028d01c600c806582720052031c6090029013e027801903dd013e027809b0d56022c0898019002a01c4bcc807d00ca3124122806302b248d2031c113009e026c00a80710032022c355979900fa019462482450b22018c0f1819280cb044c0458063009e019435587cf00f6078c733859480f7022c0318379022601943e7807100321aac04d979900fa004c235832d02b2131c91a807b0f7a38ec68a935d274101f6044807d0f76197c0ac8c1e80cb189c312404f80c6022c089801901c6173c3588015001a0ccc248979900d20194110804f2262094c2fa80c281c7027c04580e7001e) (q (ReplayFast.packedGroup 6 0x13655e89cf004615e454887c3134226644c18c0d009a1c1467987e102e223cc7718cf90c7a1122026ca910f8626645ab8c0d1336322c55e89cf004615e455c815511e633e49c987f118de4f4c307871f00de1f7c3f092590bea5cc409b812b011a552402681950292080402f82c30201023632690b71f0200ba037c71f00462d5c606867b0de607bc37d870f0cba06144b9874305863bcc933815b00c603d202fc7c3133623cc6cb89cf0fbe17fc0c28195133230347ba896b19162adca97810d02960c241f6809c809b05c43399549054a0962011c09f0046014c0268075011a23244bf89b1015e013c03d8313251a3e349e3806f11fa017c0ca406f841201bc64a9198811b008c026807500a6013c03d805f0e0a1f7c9e38c8b068a324c60e810902720322011c08d009a008cb2e8ab2811b48cc026c04d00fa013c6808052809b066c046816d00471f144cd8c1d192623f40268c8b00460542026c7b5009905b604f89cf15662af455585f90f8a368c2258e85133626644d181650e221c3c3f187b7183a30345ab894b0b1642240b681951de60822046c08d03372ab44ed87c5190a027c2288af2811b1f144cd8c93183a066c47e808d2dc201340a8408d8f8a266c3da87b7021101363d986550ca6012c046804d0679066e04f89cf15662af46d185f90f8a05940f78711133626844cc89a3172a30344a587e321120f2c71483fb03362aba084cc8b183a153447488fd278e0c64084967b0b0d06762b9857500ba061447c8213089e06720b4c12b1f0205a20bcc64f0b5a168c1fd41518f8e266c2a687c1133623f464593c72f8a06141418b35063204242168c00829f03e408a8150829b32142284031881e00c2086c6170e723242067c65d019e1ad424281270695040607b80f4819f040410b80cf1ab64f3c08a80f281eb05e409b8129002500162d08999181a40445a283f50c1e001206dc32d08fe355a064c5870542032418640ab9b8e19a4307814c80330c940458018812f356c97680691cf100ce3db92c10065009e03e807b00ae03b40a783c3183633bc05589b313623b6c498896b1fde44dc82a86cf08e2077404b40258ae215bc4d08b951336322c0c282f311f60a0c5e2810c800b266c4cc8c0d16ae406c00280f50232036a011c027004600949c089ce81fb03f44e741bf98b6277a0dccd0315c906de05b87f0834f35140d341ad8d5e04f20d5c41d1fb210620d4c71f02cd069e5f797b68347229c0c2415f862e057a0cec1ff1801066e0598ab482fb04540be4199822600540b4c1690252110a0cbc6af04661a9a0c9c59d22b600520c8d0b50c6902564cd89991346269446a8c0d191220c466b841708320254a538a8e812b1fcc3f88c6f259a0b2c19f81c50386025453d418f96520f94566418b856a0ba20aecb17153a2b1c0ae87c2830f2c5c16f899c83033dec56640d580b203520bfc1db0fbd05f6229819c82f3047407c41778daa1b4439c84da82eb044c3774173802a03e40d68eae82d304ac0b38527027d059e08a86630dd1058e3308e8a82c31eec331813f075901be398806e82af19743ae815682b71ba4524811300d5056633886790caa0a940834157823a1ba20a9c303017d054609f8136829f015c076901880330d541a9942d0031053626c80f882971fc439d8148803307cc223801882933dd40a3cc6f041105165d3804e828301e4022800302ce306a04cc6ad013104ee11a827482731ed40c5402d8b8600b2017c01d005d000637b8000802b17c400a41378bda005209ad6a5002904ce30380148263179c00a412b82a20052094c1570029049e3148014823b13b400a411589de0052089c4e70029006e32f801b09160d22086c0070295042e09a80d8805b00dc0164099806a0262046c0230119042601383e2820f00941dd406980d23892082c65f2955040e3a981a88203198428a40c3813e030a07ecc2d00f503e62f4801481ef186c00a40f38be60052078c1d9179903be32e869e8007000c87040ed80060a72073c00324dd038e001810081b7000c0b440d9800603b2068c003224d033600195948187000c08440bb800603ba05cc0031cd902de00197628163000ca9340a7800658ca04dc0032be90246001945e8117000c1bf408980062a9203ec003162901ee00189f680f3000c591407580062c9a038c0031019019e0018ae080cb000c2ee405780062bfa02ac0030bbd014e0018af0809f000c55d404780062a32022c0031639010e00186c6801f0834b5f400d8006027c4068b15008601140018b15013e02bc00a860f00862bc42fc89f71a7e31643f18abb018e0f2419281791d1a46e46cb83350586003400982d302ae08f40074045813e02bc67c800315e217e462c80c72fd627dc3ba89b3136226dc7688edb113e252c00a8d3f0fbe1f8c6bc86450c862aec37983c9151a06dc2a484ff1d1a06540228837123619bc21e812b002e0a1cb4d85cb00f22a943d880db04c23e2a021c003162a2bc42fc809f015e27dc3ba8aff053a15b4bf58c59018e005467f83c90086019c27a84e7030a109458e8cef06023dd40c181cc8087000c2fc89f72a4e0f24bf883dd0fe60ed44d989b71db6252c96c8c7b0c86126c28f80388083036c7a7400b8016532a01ec0032f0d00ee21e93c2805f1bac02b86e8801f06cc0d785f3215e) (ReplayFast.packedGroup 6 0x19740be858e80b3016c566805b1652063c02c40958e0a4eca018c7c513363074024899924b230345608ac31e3e23cc018405b813e007c356805b012a02663e2828f0de626646068099134a20c41c58071003e43243a487a905de3f7204ac05b003e02cc864405b812a1f144cc8c0d0132047c00980950f8a26646068099134632245ab801f0716028c07280c3021e335c658805a81471f144cc8c0d013201c400f80a1811a496204cc0a315a10256009801f005b062c04c802d022201bc07340058f8a26645ab801f044207bc1c9970d2036024c07d800481272a146d18a7e80b71f144cc8b57181a2c0457b83db22c63dcc6cb917107ea3bcc0ca8146803f027c00f4049837e276a00fc01f15a22c7c3e1899b1916193c62c9549076e27ec0248b16803f007c4f58ac92e1201661db87c318b2025405080a922c649643878258803f1f0c4cc8c0d0c9e26845ca899b19160274647801f0126016457b805b036202861f293d281271f0c4cc8c0d0c9e26845ca899b19160274647801f15863c7c0d883cb0fc617fc563401f8716007c0498b1f15e62b4432783b706361f0c4cd8999134a4f4c64588d5253a2d5c418809d1ad60e1c1c480f11fd1024e1c5801f0142024c4f580ba812702842d087c3133626844cc8c8b172a3034647916300b2024a050c38b1592274c05087c311e6079c4cd89a113324f4c5ca8c0d251606c2049c3f5063630345ab8fa51de631bc04940bb95d602561db87c318b226644d293d30c02303441891631f4a2d142408391082d024e946833e803f02543e1899b1916323c4cc8b5713422e5405d801f163e2c5c5538e490c9e0c6c6cb9171221a36f45c181950a5a0ca200fc7c31336322c647899916ae30344d08b9522c6007c58780d71b2e45c47b9831b1de6185c049401fa2c6016400f8a9c81771f0c4cd8c8b191e266460689a1172a2b245688a93158e443407e40958482028400983b7071616843e18c590bea532c92c8503012902c609991ac811f0cd40e6808e8143559c56489d315a21dd403b409b8662004a039c09f0135016e30e83f90fe501668b88f730361013e02985f9001a05fa01ec06300d5008e031813300d5004e04f8012803b3ac4323849302f602ea009c013003a013c5a18074803b01c400980b1015e01f4027807b004600f4076805700b2011402d89b100e635ac3f080c700f21bcc32e8749005e023406d801c80b7015c057807d016e32c202cc64f19f226cc4dc8e0310625f2405080d304120fb439f92c7281d00f60388013016201f4027803d00b626c402c405b80e635ac063805b00f10166009807d00e200f42d080af009e0164063805b03b62d0202dc0b3246e00be3a4865d25ee1ba4017939b035901667ba807b062a01cc5a283e51f4a232446f852f224609fc02c824e807b004c0578023008a016c01e80b1009e01ec2bc80bd136626e445f88cb106223f46cb8f790376217c05b81451dd6035205ec0af00f602f430781691d9604da05ecf7514824fcc10480a191fa365c7bc819480bf3cec74789b1059a49c202dc64f009e01ec0638073077a257c4d885ad27c23dcc1048f790fc2013638881ce8027027c02680230af2004c06c88d911621f0c4cd8999191625ac6068b57191e016c58d8d9700e623f47bc870519e64974ab385f501562c6405081012a4a03140c1805f017a1ecc0ce40a18586168c6ef405b809a004c3e1899b1916323c4cc8c0d13422e5445888d901b2193c2d68f7511fa3de41fd4013809a004c55a8b1f078e03845874013809a008c2bc87c31336322c647805b157a2c5c0398f791b2e34fc1768ad10bea05a400a8137022a047419680a101ee004c13181b31266054a050c99b00e62b441e3828b075e0f74050405b8f86266460689a1172a266c645864f00b62acc04e80fd9eea03d6bf681b080b71dd407a87c31336324c1e787e300ee081402d40f58f86266c3278c8b013a26645ab8c0d13422e540bc40cb82661c4c0cc40bd98ea30342eb8d8680ef1f0c4cc8c0d13422e549f0899b250e193c645809d134a20c403b92cd07de4f4c06581aa80ef193c2d693e1036201dc1e588b902d61f8a04ec7110fc20a94339404d813e01345a1804d017a2ca458b809d15c61f044cd8c8b19263de407a80c305d903d647e89fb154e081494492e7033e057c952409d817a2c5c4fd8b29009a008c2bc8499013a030c03787c503de2c94580899b0fc2194418983cd079e23a472a85fd0339027605e8b1713f62ca402680230af22a9c10287c31336322c47e8f792512067c47a809d1e4d03860c687e28193055c0e540bd809a1f1407e814c805f1e9c9cd86e8803b05f43a4865d0206056c017801d00c604dc0708263017d028eb7b8cf8813b01c4046c6f303de19743a486eb0dd20704356939b2b1204f2043c063020101be35782e91d8a12145f180bd027603da02fc7c513361f843ef817111fa266463a8b571926322c0438185033e184c8a5815f014619cc07f833c80b705bc0b88340809b2af402687750e0a33cc3e185f5133230343f083eb19f20644b9887f10c1e197438f80f9026e03d40898115025604fc017805b00d501360268241157a055455c89cf0f86266c4cc93d3191630345ab88f319f21fc4637860f0e3e01bc3ef827924b217d4554813702560234aa481070ce5)))) (q (q (ReplayFast.packedGroup 6 0x17f401dc7df0fc205c42bc8009013a026c339803b033e034c03288f5000e1264227401d80360074004810a8037027c00d80430f862664606902f01b1010e01587df0f86266c6458c8f0af21f841d885f5000a168412080990202010c223828b0c9a0e6c378800f0262053a00dc01b00c500ee3ef87c30bea266c01d859480c737c42d0802b0af209043e2899b0fbe322c64780438fc205c46458673013a552406981bb218a075c474401b80360012015c705013e07bc120801d163661444f98076803b001400480990186032c0b480bd00d60ea405980632f65006e04c80c3019605a405e806b088e021a000caeb15e60004576401783ae034a00acb1b0e220fea004c01b0fbe005400493b30bea027c06c8005002e1f0c4cd899912d6303405580dd2c35006e004809f01b2001400a8017022e00a40c48095002a0024ba887c1133626644d189a5183a30345ab894b106238a400e4015801200540028035013e02a400b80990086006c011812900521f843ef83b10bea03842ce97d922b6125404280f8804701a40118192803702a430f92b7003604cc22d4015802e0024002809901be0ec405e802b0fc63e9c2fa8029022604a400a40298de603247d3402181321ef200bc01700121f144cc8c0d013e55fc06c4017802e00242d0809f01b21dc446c85f90f8205944cd89991346269460e8c0d16ae252c418801da11204641f587f10052008200bc009016a001404c80a90016187c95b80170a261bcc7d380bd017e0074bec80ad0cca0582009c0970025039e1e9801280330064009409b81360562072d4cb0025003e007801281c330c40094029813600a206fc12300250376670801281b75a8c00940d781ca004a06ac1f30025034e04d810680d301a400940c5af96004a061d1f1002502fe50c80128123024400940bda6ea004a05dd35f002502ce0758012815303a400940a786aa004a04cc325002502361068012809b0dc40094009813e0022015c013000a0c946a38122802f004c0748e670c3d002601580710eea00243e0899b134226644d18c8b183a25ac62b8c0d16ae252c00b80510132023409280a92a11005e08c8017154d00260098005001203a43e0899b1332322c606804d2996029c21e915b01f20054307816919f23ec2026c0130bea018c099822100d605a4034400980561dd408c800501662a9c004899b1342268c6458c1d18ae252c01a8017962e365c4fd839315e61f7c90687e3279201340c288371236005c33781fb050630ca059c0710056001401a8051011a1f8403f87c513362664645896b181a2d5c3ef80a9ac36028e32887df02e200141c093491f52552404e805d0342245445783eb19f2267427b82790e760992028c051013207bc6d1818680a31f044cd8c8b191e266460689a1172a2ba45758f7511e603d201ac01301d21744982859b00c604cc229806b1432083c09f80688057090408c803500a2028c1c98af3162e00244cd968519fe030c1e5802a8147026404d81ef0f821f844cd899919162d5c11083cb0792586c1f582790ca23794aa4810681330014020805b802605a404c404180261f044cc8c0d000a05a4192805b03e6111c63683dd18e210243f880f3035e1c7c020405180260dc40028325240e0ec49ba80cb024100d600980050eea046424c80e5006a27ec1c98af3162e00244cd8999134630745ab894b0fbe4f2490687e304421c3c026819f076205a4431891b006631b4028925307ba06f42b6857120f501fe009800502d20264009800502d20c9403f81f3088e31b4638840901e606bc37280418dce045436f804902b500d6009809b01ca09043ba80350f82266c4cc8c8b16ae01040f782210c061804b0d88f307d609e40838de48083004c00281690082026614684770cca4dd438981748083004c002816901ca0dc4192805b088e31b46388409034a03cc0d78115008100d600980e50482276c57487c500ee26645758c0d006a06e203fc013000a0ec49ba80050e2639740cc405b802600141d893750fc6542438985f50331007e00f89f280b3004c3f08db91b91012606f80128017002c009402b8136322c6478c1d163e0e4c0968af30c9e027494e858b2f8a00aa016c02d002500de0dd9840800b027c00281ef0f861f7c4cd8999191630349a487e11e2e00dc002811e806f2b445638d0d19f223cc2fe873b0669007e3829348800b001401b801f2ed20ac42fa80130cba5a8c3de8203022a05ca01bc0050f862664606801f0026027c32e96a301b2080c0d48d0c800b001400f809f0062028a002c01f013e001435784050022026400986af0e92197407785471b66058ca4b84d101ee4f3c09a85bd036a02fc097811a8023004c3a480371f021c5407580630b3a4ca488d842f1ade004201bc01300621d2432e86e90dd6059c8c684d1032e004403f82350ef235ba018c0130e92197466a8203020a151c08a86af01ba2ec2002c09f00b601240f78005006e5c1cad980311e2d00de009805b0092001402c80370f8656cc4cd83b11e2e322cbea8c3080b31f144cc8c0d16ae5c1cad98d0d2bb60602002c5a1009207bc02d801f01b2016400281a7023200d46d1815c80b3007c7258ec4809302a405987c31336307402480bb0e0a016205dc0a9051d02ce00f84850152197402d80d92ae62fe2054c013003e) (ReplayFast.packedGroup 5 0x14000800f003a004c00487c1000e266463a8b5700361f7c2fa814f0c1e0364b6782230125006e0028001001e00740098099005204a404a87e307623e0c1d4814f01e606bc089811500921832007c65d0132023411983d6800f090400780130f82266c110801d2b66322c4b58006801f007400980010cba00140048099019e006c3f087df076217d4080875f046a0a2c0078447020a04fa00dc0010012001404c8029012a015409481270fc616f41d881af0751004e01581ef003a000400480050132004c00d87c32b66266c4d0899913460ec4645898318ae3034644801f0116024405380c503ee03045908a89164a2bec5508cf121da09bc01f401b8056007412080d90002006c009c0050012005c06d802117c602c432f80bd002500ae00080dd0009007603f81ef003a1f843e0899b0442322c4cc8b57181a25acb0d80a3072500961108c8b12d60904003c17103de4d24b0d83931bca19441529549030a034c487800703aa05da00ec0050132000403f81ef001200743f083b10116039c053401d8002001400b824100fe07bc000806f0f8a266c645934900360074592401b83de1f144cd8c8b26922664606801b003b1f7c7d486510a0200ea00dcb111a062bea00bc0990042039c06d865f027e008a000c09f000a005c6f881ef0002002404c808b00b1005e00b87c1133626644d189a5190a322c606894b1062323c004853511b203640e28f7500da325c00d938b1f1a2c6a00dc083011d005e00080090f86266c6458c8f1346252c4cc8c7513422e5462b8c1d002e007400d8af3154e2c7c5478b1716020e4ca8b8d192792193c13d983711fe375422280a505b5007600080090f86266c6458c8f1346252c2d080170eea006c5798aa7163e2a3c58b8393241a193c6f581c511fe4f24012864b1d0a148401c401b80a2005e00280010132032c0b480bd01aa5f6404840158132032c0b480bd088e035408082850079000604f801b048200540f78df1002e1dd400087c32b661f7c6e483cb0792266c4cc860101a6322c0eb83451315005e00a8df103de006c12087c50fbe266c6458c1d191e1f840158171068a012c04e8dc9002e2cd200ac01d0f86266c6458c8f1346252c4cc8c0d13422e5400d8771002a1f7c2fc88d8802b002429a877130a233e41f588d9012a4f2430c86170fe2071400a87770c9500ae579807715d500763ba800500360904004809902d2016c3e0899b133226946458c1d16ae20c4647804115e62c7c5478393162e483432797c527921f8c0e2819f03420ec401988b9075207a41ee81aa8037027c00d802b048200743e2899b1916323c3ef8df1030e)) (q (ReplayFast.packedGroup 4 0x402b80530ada193c013400b80020032003c001015e001c00480570016011c15d807c80170004054803500fa008c0338169028100260008009008e002c04480af008a0184479807d000e0e040078001000a011432780af00f2076c0018013028618643ef817100be17f40d14013800202bc00181db00f201143278221000a17fc2fe81a1032a22bc104861700bd002e00082410012011c03e81c5000e01143278775016e002c007c0150019002e0008005015e011403c81db00065d9497587df02e20f244d889b90bfa06844b5883111721b4420e82c5035500260008007015e01140048089001e0034005400f8002022402280150017000c23c4009800201f400380990016013a003c001000a031c08f80af076e0114327807d001a001c04488f300c2002402391072b2e23843f18ed12a920cd2004c0010112031c057807d07ca002402b8cb11366232c05c40099dc20392003c001015e01f40038001000a011c06383e501c620b492c8c5911c2237428187110bfe232c606819503d20522003c001000a031c057807d07ca0edc06b80671b2e001c02b8cb108da33dc92c97ed1362142c3db8711006e439a003c00101ca17d4066400580f6000604f8009002600ac00e95b30762000400c80048003004c3e0899b003a000401295b28003) (q (ReplayFast.packedGroup 3 0xf2c13881a1092a22bc161827703aa3702007c009000a002c0038001001a000c06880af0102414c1fa83830fbe30d421584f92b66458c1e0805d122a136c28e8bd6801b00240008078801707bc004c00901ba001c0009241018d0026001800100e5001e001800100e9000e000807d009e027c0008009015e001c023800300fa0aec02b802d002d0026000807d018e001c023800304e6496402b803103b5001e04f8007000600d400b40078002001c06380710142000a003c001009a000c06b8071000e02ec1d887e10de600bc0ed40078002035c00180c70022047a001c09f000201140578009000e002c03c81db0006) (ReplayFast.packedGroup 1 0x13e00040048003000a00340058007015e0204068800f018e026405b81b70fbe30d44d884f912d623ccad98bb30762))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h50 h52 h58 h59 h61 h62 h64 h91 h105 h112 h114 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3258 u123 123) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z856,Z3940,Z856,Z856⟩,Z1576,(R u62 Z2346 62)⟩,⟨⟨(R u71 Z309 71),Z3469,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1777,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z487,Z3651,Z487,Z487⟩,⟨Z1190,Z4131,Z1190,Z1190⟩,(R u6 Z1923 6),(R u62 Z2761 62)⟩,⟨⟨(R u70 Z676 70),Z3828,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2135,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3324,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3960,Z902,Z902⟩,Z1640,(R Z2406 u45 45)⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1812,(R Z2642 u123 123)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3706,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),Z4158,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),Z2807⟩,⟨⟨(R u71 Z714 71),Z3862,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2170,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1698,Z2450⟩,⟨⟨Z421,Z3568,Z421,Z421⟩,⟨Z1105,Z4079,Z1105,Z1105⟩,Z1837,(R Z2695 u114 114)⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2002 71),Z2828⟩,⟨⟨Z752,Z3900,Z752,Z752⟩,(R u62 Z1491 62),(R (R Z2222 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3422,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,(R Z4000 u112 112),Z994,Z994⟩,(R Z1745 u114 114),(R u121 Z2529 121)⟩,⟨⟨Z454,Z3616,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4110,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,Z2738⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1336 27),Z2043,Z2846⟩,⟨⟨Z814,Z3920,Z814,Z814⟩,(R u32 Z1536 32),Z2304,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3944,Z866,Z866⟩,(R (R Z1585 u91 91) u96 96),Z2362⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4027,Z1043,Z1043⟩,Z1784,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z501,Z3656,Z501,Z501⟩,⟨(R Z1210 u96 96),(R Z4136 u45 45),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1940 70),(R u50 Z2766 50)⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,(R Z1451 u61 61),(R Z2142 u58 58),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,(R Z3964 u112 112),Z911,Z911⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨Z557,Z3712,Z557,Z557⟩,⟨(R u121 Z1252 121),Z4164,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),Z2811⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2188,Z2907⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨(R (R Z973 u28 28) u52 52),Z3984,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u50 Z1705 50),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z431,Z3574,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1841,Z2700⟩,⟨⟨Z609,Z3761,Z609,Z609⟩,Z1301,Z2011,Z2833⟩,⟨⟨(R Z787 u112 112),Z3904,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u62 (R u32 Z1496 32) 62),Z2257,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4006,Z1000,Z1000⟩,Z1751,(R u50 Z2547 50)⟩,⟨⟨Z463,Z3620,Z463,Z463⟩,⟨(R u71 Z1155 71),(R Z4115 u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2062 u112 112),Z2853⟩,⟨⟨(R u65 Z828 65),(R Z3924 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1540 27) 32),(R (R Z2323 u105 105) u125 125),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3316 u96 96) u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3948,Z882,Z882⟩,(R u32 Z1595 32),Z2387⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3498,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4032,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1795,Z2624⟩,⟨⟨(R Z521 u91 91),Z3663,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1216,(R Z4142 u112 112),Z1216,Z1216⟩,(R u70 Z1947 70),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u7 Z695 7),Z3839,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1455,Z2158,Z2892⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z925,Z3970,Z925,Z925⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨Z391,Z3525,Z391,Z391⟩,⟨(R u70 Z1091 70),(R Z4054 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,Z2681⟩,⟨⟨Z567,Z3719,Z567,Z567⟩,Z1269,Z1979,Z2815⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R (R Z2195 u44 44) u59 59),Z2911⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨(R (R Z977 u28 28) u52 52),Z3992,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1720,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z440,Z3579,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,(R Z2722 u61 61)⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,Z1312,Z2022,Z2837⟩,⟨⟨Z792,Z3908,Z792,Z792⟩,Z1512,Z2264,Z3098⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1760,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z472,Z3632,Z472,Z472⟩,⟨(R u32 Z1168 32),Z4120,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1900 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3808,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u57 Z2074 57),Z2857⟩,⟨⟨(R u65 Z835 65),Z3930,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1545 27),(R (R Z2327 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z896 u114 114),Z3956,(R Z896 u114 114),(R Z896 u114 114)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3506,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,Z2632⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4153,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1952,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R (R Z2166 u105 105) u122 122),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z3974,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1685 65),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1833,Z2691⟩,⟨⟨Z575,Z3746,Z575,Z575⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1994 71),Z2820⟩,⟨⟨(R u32 Z745 32),Z3886,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,(R (R Z2217 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z988,Z3996,Z988,Z988⟩,Z1741,(R u57 Z2502 57)⟩,⟨⟨Z447,Z3596,Z447,Z447⟩,⟨(R u71 Z1139 71),(R Z4105 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2729⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,(R Z1320 u122 122),Z2033,Z2841⟩,⟨⟨(R u1 Z804 1),Z3916,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1531 u96 96) u126 126),(R Z2271 u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨Z1176,Z4126,Z1176,Z1176⟩,(R u6 Z1914 6),Z2757⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1422 u91 91) u96 96),Z2117,Z2863⟩,⟨⟨Z847,Z3934,Z847,Z847⟩,Z1550,(R u62 Z2341 62),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3259 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z858 50),Z3941,(R u50 Z858 50),(R u50 Z858 50)⟩,(R (R Z1581 u91 91) u96 96),(R u62 Z2348 62)⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,(R Z4023 u45 45),Z1037,Z1037⟩,Z1778,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u27 Z490 27),Z3652,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1193,(R (R Z4132 u45 45) u112 112),Z1193,Z1193⟩,(R u6 Z1925 6),(R u62 Z2762 62)⟩,⟨⟨(R u70 Z677 70),Z3829,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1433,(R (R Z2138 u44 44) u58 58),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3326,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),(R Z3961 u45 45),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1644 1),(R Z2408 u45 45)⟩,⟨⟨(R u1 Z373 1),Z3514,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1820 u44 44) u52 52),Z2643⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3707,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2808⟩,⟨⟨(R u71 Z717 71),Z3863,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,Z2181,Z2903⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z952,Z3981,Z952,Z952⟩,(R u50 Z1699 50),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z424,Z3569,Z424,Z424⟩,⟨Z1110,Z4080,Z1110,Z1110⟩,Z1838,(R Z2696 u114 114)⟩,⟨⟨Z580,Z3758,Z580,Z580⟩,Z1296,(R u71 Z2003 71),Z2829⟩,⟨⟨(R u32 Z755 32),Z3901,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1492 32),Z2251,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3424,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4003,Z995,Z995⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z457,Z3617,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4112,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,Z2739⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1339 27),Z2049,Z2847⟩,⟨⟨(R u65 Z821 65),(R Z3921 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2306,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3945,Z872,Z872⟩,(R Z1586 u91 91),(R (R Z2379 u112 112) u126 126)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4028,Z1045,Z1045⟩,Z1786,(R Z2620 u59 59)⟩,⟨⟨Z504,Z3658,Z504,Z504⟩,⟨(R Z1213 u96 96),(R Z4137 u45 45),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1941 70),(R u62 Z2767 62)⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1452 u61 61),(R (R Z2143 u44 44) u58 58),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z913 27),Z3967,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1658 1),Z2422⟩,⟨⟨(R u1 Z382 1),Z3521,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z4051,Z1079,Z1079⟩,(R (R Z1825 u44 44) u52 52),Z2678⟩,⟨⟨Z562,Z3713,Z562,Z562⟩,⟨(R u121 Z1260 121),Z4166,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1976 7),Z2812⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2908⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨(R Z974 u52 52),Z3987,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u50 Z1707 50),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z433,Z3575,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1842,Z2707⟩,⟨⟨Z610,Z3762,Z610,Z610⟩,Z1303,Z2016,Z2834⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3905,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u62 (R u32 Z1497 32) 62),Z2258,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4007,Z1001,Z1001⟩,Z1752,(R u50 Z2548 50)⟩,⟨⟨Z466,Z3621,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2063 u112 112),Z2854⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2324 u105 105),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3951,Z892,Z892⟩,(R u32 Z1601 32),Z2388⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3500,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z4034,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1796,Z2626⟩,⟨⟨(R Z524 u91 91),Z3665,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4143 u112 112),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1949 70),Z2782⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2161,Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3971,Z928,Z928⟩,(R u65 Z1676 65),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3531,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),(R Z4055 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2682⟩,⟨⟨Z568,Z3721,Z568,Z568⟩,Z1274,(R u71 Z1988 71),Z2817⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),Z2201,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z981,Z3993,Z981,Z981⟩,Z1721,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z442,Z3589,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R Z2724 u61 61)⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,(R Z1317 u122 122),Z2023,Z2838⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2265,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z4013,Z1013,Z1013⟩,Z1763,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z473,Z3633,Z473,Z473⟩,⟨Z1170,Z4122,Z1170,Z1170⟩,(R Z1901 u69 69),Z2753⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R u57 Z2078 57),Z2858⟩,⟨⟨(R u65 Z837 65),Z3931,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1546 27),(R (R Z2328 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u114 114),Z3957,(R Z897 u114 114),(R Z897 u114 114)⟩,(R (R u32 Z1611 32) u64 64),Z2399⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3508,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4039 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1800,Z2636⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4154,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1958,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R (R Z2167 u105 105) u122 122),Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),Z3977,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1687 u105 105),(R Z2433 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3563,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,Z2692⟩,⟨⟨Z576,Z3750,Z576,Z576⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1997 71),Z2821⟩,⟨⟨Z746,Z3896,Z746,Z746⟩,Z1487,(R Z2218 u105 105),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,(R Z3997 u45 45),Z990,Z990⟩,(R Z1742 u114 114),(R u57 Z2503 57)⟩,⟨⟨Z450,Z3613,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4107,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1874 u5 5) u45 45),Z2730⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),Z2034,Z2843⟩,⟨⟨(R u1 Z806 1),Z3917,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1533 u96 96) u126 126),(R Z2272 u112 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3460,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z4018,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1773,Z2594⟩,⟨⟨(R u27 Z480 27),Z3642,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u32 Z1178 32),Z4127,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1918 6),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1423 u91 91) u96 96),Z2122,Z2869⟩,⟨⟨(R u50 Z849 50),Z3937,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u27 Z1552 27),Z2342,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3260 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z860 50),Z3942,(R u50 Z860 50),(R u50 Z860 50)⟩,(R (R Z1582 u91 91) u96 96),(R Z2351 u45 45)⟩,⟨⟨(R u71 Z311 71),Z3486,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,(R Z4024 u112 112),Z1039,Z1039⟩,Z1780,(R Z2617 u52 52)⟩,⟨⟨(R u27 Z493 27),Z3653,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1196,(R Z4134 u45 45),Z1196,Z1196⟩,(R u70 Z1935 70),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1449,(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,(R Z3962 u45 45),Z905,Z905⟩,(R u1 Z1647 1),Z2419⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),(R Z2644 u123 123)⟩,⟨⟨Z555,Z3708,Z555,Z555⟩,⟨(R u121 Z1249 121),Z4161,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),Z2809⟩,⟨⟨(R u71 Z720 71),Z3864,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1475,Z2183,Z2905⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z954,Z3982,Z954,Z954⟩,(R u50 Z1701 50),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z425,Z3570,Z425,Z425⟩,⟨(R u7 Z1113 7),(R Z4081 u45 45),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1839,(R Z2697 u114 114)⟩,⟨⟨Z581,Z3759,Z581,Z581⟩,Z1298,(R u71 Z2004 71),Z2830⟩,⟨⟨(R u32 Z758 32),Z3902,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1493 32),Z2252,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4004,Z998,Z998⟩,Z1748,(R u121 Z2532 121)⟩,⟨⟨Z459,Z3618,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4113,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,Z2742⟩,⟨⟨(R u6 Z642 6),Z3791,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1343 27) u28 28),(R Z2059 u112 112),Z2849⟩,⟨⟨(R u65 Z824 65),(R Z3922 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),Z2311,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3313 u96 96) u112 112) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3946,Z873,Z873⟩,(R u32 Z1589 32),(R (R Z2381 u112 112) u126 126)⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨Z1048,Z4029,Z1048,Z1048⟩,Z1789,Z2621⟩,⟨⟨Z507,Z3660,Z507,Z507⟩,⟨(R Z1214 u96 96),(R Z4139 u45 45),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1944 70),(R u62 Z2768 62)⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),Z2154,Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z916 27),Z3968,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1661,Z2424⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,Z2679⟩,⟨⟨Z563,Z3716,Z563,Z563⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2813⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),Z2909⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨(R (R Z975 u28 28) u52 52),Z3988,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u50 Z1710 50),Z2488⟩,⟨⟨Z434,Z3577,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4086,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1846,Z2713⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,Z1307,Z2017,Z2835⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3906,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u62 Z1499 62),Z2259,Z3096⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4008,Z1002,Z1002⟩,Z1754,(R u50 Z2551 50)⟩,⟨⟨Z468,Z3623,Z468,Z468⟩,⟨Z1158,Z4118,Z1158,Z1158⟩,Z1892,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2067 57),Z2855⟩,⟨⟨(R u65 Z832 65),Z3928,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1543 32),(R (R Z2325 u105 105) u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z894 u114 114),Z3952,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u32 (R Z1608 u28 28) 32),Z2389⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3501,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1797,Z2627⟩,⟨⟨(R Z525 u91 91),Z3670,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1223 57),(R Z4144 u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2783⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R (R Z2164 u105 105) u122 122),Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3972,Z931,Z931⟩,(R u65 Z1679 65),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,Z2683⟩,⟨⟨Z569,Z3722,Z569,Z569⟩,Z1277,(R u71 Z1991 71),Z2818⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,(R u32 Z1483 32),Z2203,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3405,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3994,Z982,Z982⟩,Z1724,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z443,Z3591,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R Z2725 u61 61)⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,(R Z1318 u122 122),Z2025,Z2839⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1529 u96 96) u126 126),Z2269,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z4014,Z1022,Z1022⟩,Z1768,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,⟨(R u32 Z1172 32),(R Z4123 u45 45),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1905,(R u50 Z2754 50)⟩,⟨⟨(R u70 Z664 70),Z3820,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R u57 Z2080 57),Z2859⟩,⟨⟨Z840,Z3932,Z840,Z840⟩,(R u27 Z1547 27),Z2329,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3958,Z898,Z898⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2401⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3509,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4040 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1803,Z2639⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3696,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4155,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1962 7),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R (R Z2168 u105 105) u122 122),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z3978,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1693,Z2437⟩,⟨⟨(R u65 Z411 65),Z3564,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1835,Z2693⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1999 71),Z2823⟩,⟨⟨(R u32 Z749 32),Z3897,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u62 Z1488 62),(R (R Z2219 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,(R Z3998 u45 45),Z992,Z992⟩,(R Z1743 u114 114),(R u121 Z2525 121)⟩,⟨⟨Z451,Z3614,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4108,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1876 u5 5) u45 45),Z2732⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1333 27),Z2035,Z2844⟩,⟨⟨(R u1 Z809 1),Z3918,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,(R Z2274 u112 112),(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3462,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4020,Z1032,Z1032⟩,Z1774,Z2610⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u32 Z1181 32),Z4128,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1920 6),(R u50 Z2759 50)⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1424 u91 91) u96 96),Z2124,Z2875⟩,⟨⟨(R u50 Z852 50),Z3938,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u27 Z1553 27),(R u62 Z2343 62),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z863 50),Z3943,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R Z1583 u91 91) u96 96),Z2360⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4026,Z1041,Z1041⟩,Z1783,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z496,Z3654,Z496,Z496⟩,⟨Z1202,(R Z4135 u45 45),Z1202,Z1202⟩,(R u70 Z1938 70),(R u50 Z2765 50)⟩,⟨⟨Z682,Z3831,Z682,Z682⟩,(R Z1450 u61 61),(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),(R Z3963 u112 112),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1649 1),Z2420⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨Z556,Z3710,Z556,Z556⟩,⟨(R u121 Z1251 121),Z4162,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1973 7),Z2810⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),Z2185,Z2906⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z957,Z3983,Z957,Z957⟩,Z1704,(R Z2459 u64 64)⟩,⟨⟨Z428,Z3572,Z428,Z428⟩,⟨(R u7 Z1116 7),(R Z4082 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1840,(R Z2699 u114 114)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3760,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1300,Z2005,Z2832⟩,⟨⟨Z761,Z3903,Z761,Z761⟩,(R u62 (R u32 Z1494 32) 62),Z2253,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4005,Z999,Z999⟩,Z1749,(R Z2537 u114 114)⟩,⟨⟨Z460,Z3619,Z460,Z460⟩,⟨(R u71 Z1153 71),(R Z4114 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,Z2745⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2061 u112 112),Z2850⟩,⟨⟨(R u65 Z826 65),(R Z3923 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2317,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3314 u96 96) u112 112) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3947,Z876,Z876⟩,(R u32 Z1590 32),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3496,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1794,Z2623⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,⟨(R Z1215 u96 96),(R Z4141 u112 112),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1946 70),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),Z2156,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3969,Z921,Z921⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1827,Z2680⟩,⟨⟨Z566,Z3718,Z566,Z566⟩,(R Z1263 u91 91),(R u7 Z1978 7),Z2814⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),Z2910⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨(R (R Z976 u28 28) u52 52),Z3991,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1715,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z437,Z3578,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4087,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,(R Z2721 u61 61)⟩,⟨⟨Z613,Z3764,Z613,Z613⟩,Z1309,Z2019,Z2836⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3907,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u62 Z1500 62),Z2263,Z3097⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1757,(R u50 Z2560 50)⟩,⟨⟨Z469,Z3629,Z469,Z469⟩,⟨Z1163,Z4119,Z1163,Z1163⟩,Z1895,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2072 57),Z2856⟩,⟨⟨(R u65 Z834 65),Z3929,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1544 32),(R Z2326 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u114 114),Z3955,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3505,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1798,Z2630⟩,⟨⟨(R Z526 u91 91),Z3683,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1225 57),(R Z4146 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R Z2165 u105 105),Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3973,Z937,Z937⟩,(R u65 Z1682 65),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,Z2690⟩,⟨⟨Z574,Z3724,Z574,Z574⟩,Z1286,(R u71 Z1993 71),Z2819⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,(R u62 (R u32 Z1485 32) 62),Z2214,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3408,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z3995,Z985,Z985⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z446,Z3593,Z446,Z446⟩,⟨(R u7 Z1130 7),(R Z4104 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,Z2727⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,(R Z1319 u122 122),Z2028,Z2840⟩,⟨⟨(R u1 Z800 1),Z3915,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1530 u96 96) u126 126),(R Z2270 u112 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3445,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u27 Z477 27),Z3639,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u32 Z1174 32),(R Z4124 u112 112),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1912 6),(R u62 Z2755 62)⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R Z2086 u45 45),Z2862⟩,⟨⟨Z845,Z3933,Z845,Z845⟩,Z1549,Z2340,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨(R u27 Z900 27),Z3959,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2404 u45 45)⟩,⟨⟨Z368,Z3510,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1806,(R Z2641 u123 123)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3703,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4157,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨Z709,Z3861,Z709,Z709⟩,Z1466,(R Z2169 u122 122),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z3979,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u50 Z1696 50),Z2439⟩,⟨⟨(R Z417 u105 105),Z3566,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1103 70),Z4078,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,(R Z2694 u114 114)⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,(R Z1294 u58 58),(R u71 Z2000 71),Z2824⟩,⟨⟨(R u32 Z751 32),Z3899,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u62 Z1490 62),(R (R Z2220 u105 105) u123 123),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,(R Z3999 u112 112),Z993,Z993⟩,(R Z1744 u114 114),(R u121 Z2528 121)⟩,⟨⟨Z453,Z3615,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4109,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,Z2736⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,(R u27 Z1334 27),Z2040,Z2845⟩,⟨⟨(R u1 Z811 1),Z3919,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2275 u112 112),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3465,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4021,Z1034,Z1034⟩,Z1775,Z2613⟩,⟨⟨(R u27 Z484 27),Z3645,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1186,Z4129,Z1186,Z1186⟩,(R u6 Z1921 6),(R u50 Z2760 50)⟩,⟨⟨(R u70 Z674 70),Z3827,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1426 u91 91) u96 96),Z2126,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u50 Z854 50),Z3939,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1575,(R u62 Z2345 62),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
