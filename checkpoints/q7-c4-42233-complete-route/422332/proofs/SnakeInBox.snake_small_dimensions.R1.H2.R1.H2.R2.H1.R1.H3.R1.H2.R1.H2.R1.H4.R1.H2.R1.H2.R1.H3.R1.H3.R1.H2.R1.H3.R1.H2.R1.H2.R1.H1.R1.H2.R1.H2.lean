import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2458780 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044869) (lf 155653) (lf 155653)) (lf 1384489) (lf 396360752573235208) (lf 131407546245291)) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 8781650092566125297862) (lf 62129856946225)) (node (node (lf 6715326495144419672198) (lf 138553095848026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 122610379350219) (lf 141304358756543)) (node (lf 14966579351) (lf 69823216672799) (lf 53332689952801) (lf 3227941))) (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 12175328513094859710530) (lf 13429788191944845393964)) (node (node (lf 1450129) (lf 123156577386536) (lf 1450129) (lf 1450129)) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576584) (lf 139653681234026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228358187) (lf 6510321741) (lf 141304358772929)) (node (lf 106113677893785) (lf 35738289143840) (lf 123709890896033) (lf 3195211))) (node (node (node (lf 1368199) (lf 16912449543) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 6241755205) (lf 9298240007368016167084)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 14899937478) (lf 1876149)) (node (lf 6241361947) (lf 8389107741) (lf 1135028616763637916) (lf 3219847)) (node (lf 11208532131) (lf 5033730115) (lf 15637995687) (lf 3309935))) (node (node (node (lf 1286289) (lf 14630920282) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 7449747535) (lf 132507192090831)) (node (node (lf 17044108140563) (lf 128655746220096) (lf 17044108140563) (lf 17044108140563)) (lf 846777897163456660) (lf 15101272265) (lf 17249050861)) (node (lf 1302559) (lf 1135011022027194524) (lf 17114603743) (lf 3293455)) (node (lf 8412490009117514285188) (lf 1026932878448541828) (lf 15638012073) (lf 11275378728)))) (node (node (node (node (lf 286739) (lf 16912449541) (lf 286739) (lf 286739)) (lf 26391030841380) (lf 128106595147913) (lf 1071986469458493610)) (node (node (lf 1695879) (lf 123155503644696) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 53331750395977) (lf 62129655382064)) (node (node (lf 396334361072549896) (lf 131956428636256) (lf 396334361072549896) (lf 396334361072549896)) (lf 136902151184567) (lf 120960977551514) (lf 140754602934462)) (node (lf 35736342749209) (lf 140200686117039) (lf 436900846807679008) (lf 3227943))) (node (node (node (lf 303109) (lf 14630469639) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 6107586627) (lf 974947)) (node (node (lf 6107160603) (lf 138555109113976) (lf 6107160603) (lf 6107160603)) (lf 34088887336986) (lf 68725987057693) (lf 141303956250849)) (node (lf 8264866511433774596240) (lf 141300197744825) (lf 9445746397716005191840) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 10200743953) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 13758980293) (lf 1957999)) (node (node (lf 1946361877) (lf 119858981978166) (lf 1946361877) (lf 1946361877)) (lf 3691405331) (lf 14899789974) (lf 8523800631)) (node (lf 4093878293) (lf 68723839311917) (lf 69825498701915) (lf 3350935)) (node (lf 1351717) (lf 13624729795) (lf 15570878630) (lf 3219847))) (node (node (node (lf 1417373) (lf 1867921) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 7449731143) (lf 16175194287)) (node (node (lf 10256524826167014998022) (lf 139650862661696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 531454995955236886) (lf 14564270233) (lf 139104127525053)) (node (lf 4228112411) (lf 8523358271) (lf 14967070927) (lf 3211543)) (node (lf 30239724216359) (lf 13490512067) (lf 9150666052578913616040) (lf 12214902838)))) (node (node (node (node (lf 1335429) (lf 1187847) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 7969930299079227113608) (lf 68727060930667)) (node (node (lf 927837191354318982) (lf 136349643374616) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 101553901350691461298487312) (lf 141303419347177)) (node (node (lf 88520954929289) (lf 15705342058) (lf 88520954929289) (lf 88520954929289)) (lf 106115288703129) (lf 53332555817037) (lf 141304359002353)) (node (lf 53328528777241) (lf 864796144030826654) (lf 123710025179345) (lf 3260715))) (node (node (node (lf 1351813) (lf 1867783) (lf 1351813) (lf 1351813)) (lf 3020251171) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 5570224147) (lf 105565196386356) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 50583441129540) (lf 811059)) (node (lf 120407194837147) (lf 4362575925) (lf 123709890977997) (lf 9482770506747171700960)) (node (lf 2617548835) (lf 7121298999747529801888) (lf 7181459523) (lf 3277151))) (node (node (node (lf 6198790635083801870468) (lf 12080783412) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 14832771277) (lf 69826572574799)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834773) (lf 6510288921) (lf 141303956185305)) (node (lf 10537361557) (lf 106115557138605) (lf 69825364451407) (lf 3244301)) (node (lf 10773132750418740527108) (lf 5167947843) (lf 16712016101) (lf 1106053))) (node (node (node (lf 253969) (lf 16107315312) (lf 253969) (lf 253969)) (lf 7449468971) (lf 14966989007) (lf 16040943823)) (node (node (lf 10268893331) (lf 136352864600136) (lf 10268893331) (lf 10268893331)) (lf 101717107859607) (lf 1117015867454455960) (lf 69826908110942)) (node (lf 10805829787) (lf 69823350956079) (lf 140202699612319) (lf 3195163)) (node (lf 11342766243) (lf 1646791) (lf 59930565173291) (lf 14630469637)))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 1597575) (lf 1597575)) (lf 128104447402121) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 401425) (lf 100066832859176) (lf 401425) (lf 401425)) (lf 35737416605737) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 6789122479188201341064) (lf 17047519358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 8389369947) (lf 141304358969569)) (node (lf 87046201075363972919820304) (lf 1144019320927797406) (lf 141302345490593) (lf 3350935))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 5167996997) (lf 132507057823917)) (node (node (lf 10403094675) (lf 15302295604) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 50583441014804) (lf 2040037)) (node (lf 119857371906203) (lf 4094074925) (lf 139103053766813) (lf 9482761497348356702400)) (node (lf 2886000675) (lf 9445602264933327044768) (lf 15638241477) (lf 3309923))) (node (node (node (lf 368657) (lf 12886089792) (lf 368657) (lf 368657)) (lf 11879686309) (lf 15906611405) (lf 13503521126143666798638)) (node (node (lf 810731505810817156) (lf 109964048269376) (lf 810731505810817156) (lf 810731505810817156)) (lf 29140413874196) (lf 66526963769417) (lf 8389492828)) (node (lf 12684894365) (lf 139101174472861) (lf 123710025195727) (lf 3162383)) (node (lf 99517413531813) (lf 125907840344261) (lf 16175145161) (lf 1187973))) (node (node (node (lf 647175) (lf 16912621692) (lf 647175) (lf 647175)) (lf 4058562945784431853606) (lf 16040714443) (lf 17114718415)) (node (node (lf 100615985488019) (lf 15302606938) (lf 100615985488019) (lf 100615985488019)) (lf 101167352037526) (lf 423388948615282762) (lf 572022031244836926)) (node (lf 10671579287) (lf 8523341879) (lf 1843297) (lf 3211553)) (node (lf 11745419427) (lf 1646665) (lf 495455339820105802) (lf 1867781))))) (node (node (node (node (node (lf 155655) (lf 16107217008) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 396360752573218824) (lf 130307900137643)) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 1712209) (lf 62129789829200)) (node (node (lf 1253401) (lf 139652607492186) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 122060556427466) (lf 140203773386943)) (node (lf 14966841503) (lf 106115691372719) (lf 53332555735073) (lf 3309861))) (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 120410416455883) (lf 13429788193594314162220)) (node (node (lf 1712273) (lf 15302197288) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 745555) (lf 9445818464107209818288)) (node (node (lf 7969822190145161560200) (lf 136355548954736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228358171) (lf 8389402717) (lf 141304224686305)) (node (lf 123708011454621) (lf 35738289045536) (lf 141302345441441) (lf 3260747))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 7315497029) (lf 9298240007368015970476)) (node (node (lf 1677893651) (lf 139650057355316) (lf 1677893651) (lf 1677893651)) (lf 3557187603) (lf 14899937430) (lf 138555109966004)) (node (lf 2214830101) (lf 35738221977645) (lf 1135030266232406172) (lf 3227907)) (node (lf 11476967587) (lf 6644342851) (lf 16040648871) (lf 3342703))) (node (node (node (lf 1679505) (lf 15033171985) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 6375989323) (lf 132507192090799)) (node (node (lf 30238247673875) (lf 131954281152576) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 16711950553) (lf 17249050845)) (node (lf 2214846487) (lf 1564735) (lf 15101321375) (lf 3326223)) (node (lf 1368103) (lf 1026932878649892996) (lf 132506789388489) (lf 12080021509)))) (node (node (node (node (lf 548883) (lf 16912523388) (lf 548883) (lf 548883)) (lf 22542538801160) (lf 128107132035269) (lf 129758144315562)) (node (node (lf 1433759) (lf 15302066200) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 62127843418185) (lf 132507192107217)) (node (node (lf 396334361072533512) (lf 136354475212896) (lf 396334361072533512) (lf 396334361072533512)) (lf 101717107875993) (lf 122060489179290) (lf 1153061708313116862)) (node (lf 53328528793625) (lf 140200686117023) (lf 436899747296051232) (lf 3162411))) (node (node (node (lf 565253) (lf 14630838362) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 3422724115) (lf 138549740404776) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 6107586579) (lf 974931)) (node (node (lf 6107127827) (lf 139654620758136) (lf 6107127827) (lf 6107127827)) (lf 32988704620570) (lf 8389369933) (lf 141303956250817)) (node (lf 8265006124671624773776) (lf 141300197744817) (lf 9445746397716005126304) (lf 3162463))) (node (node (node (lf 79791760533807327459983364) (lf 10201735192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 14832738507) (lf 69826572574827)) (node (node (lf 3556974613) (lf 123157516910646) (lf 3556974613) (lf 3556974613)) (lf 417827) (lf 1777753) (lf 2039929)) (node (lf 6241361941) (lf 68723839311901) (lf 53332690034719) (lf 3178761)) (node (lf 29139809902627) (lf 111063963566275) (lf 130857454583974) (lf 57349))) (node (node (node (lf 1679517) (lf 15704342545) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 7449862223) (lf 140203907735759)) (node (node (lf 10256632915856606773254) (lf 123158724870216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 531458844581478422) (lf 16711884953) (lf 1153060608667254972)) (node (lf 6375596059) (lf 35738356211759) (lf 17114587355) (lf 3227927)) (node (lf 10846892702916925472774) (lf 13490512067) (lf 1925227) (lf 12885426181)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 8560226109437932765320) (lf 62129722712141)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 132505178595529) (lf 132507057856721)) (node (node (lf 101715631349911) (lf 16107995248) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184565) (lf 68725987057755) (lf 141304359002337)) (node (lf 53330676293657) (lf 1144019871287656622) (lf 141302345490649) (lf 3309867))) (node (node (node (lf 1613957) (lf 1867911) (lf 1613957) (lf 1613957)) (lf 7181017131) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 5570256915) (lf 109963242962996) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 50583441129492) (lf 679987)) (node (lf 120407060603027) (lf 4362575917) (lf 139103322218715) (lf 9482770506747171700928)) (node (lf 2885984291) (lf 9445602264933595545776) (lf 7181459491) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 12214255633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 15906513101) (lf 69826572574767)) (node (node (lf 99516071190675) (lf 136351656640566) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 8120901705) (lf 1153058409375531192)) (node (lf 12684861595) (lf 106115557138589) (lf 69825364451359) (lf 3260685)) (node (lf 99517145063587) (lf 5167980613) (lf 15638241481) (lf 139269))) (node (node (node (lf 385041) (lf 16643981329) (lf 385041) (lf 385041)) (lf 4228243495) (lf 16040730831) (lf 16040943791)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 1794139) (lf 69826908110910)) (node (lf 10805829783) (lf 69823350956063) (lf 17114587343) (lf 3244315)) (node (lf 100617059377319) (lf 13893165251) (lf 59930564976683) (lf 14630821978)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 1663051) (lf 68727060930637)) (node (node (lf 663569) (lf 105564391079976) (lf 663569) (lf 663569)) (lf 62125695672361) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 7969714099905612644488) (lf 131957099724906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405433594024) (lf 6241869853) (lf 141304358969537)) (node (lf 106113677910169) (lf 1581121) (lf 123709890961617) (lf 3227973))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 7315497035) (lf 139104396091597)) (node (node (lf 10403111059) (lf 128654940913716) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 14967054535) (lf 2039989)) (node (lf 2214830107) (lf 4094074909) (lf 139103322218701) (lf 3162371)) (node (lf 6644097059) (lf 9445602263833815416992) (lf 15906676933) (lf 3309933))) (node (node (node (lf 630801) (lf 13422362641) (lf 630801) (lf 630801)) (lf 12685025453) (lf 8707854109071898132676) (lf 13503584176538449985582)) (node (node (lf 810733704834072708) (lf 119859653066816) (lf 810733704834072708) (lf 810733704834072708)) (lf 270245118056103956) (lf 53332287234073) (lf 8389492796)) (node (lf 12684861589) (lf 864795044384964764) (lf 140202833862875) (lf 3211535)) (node (lf 125905692598437) (lf 918844288368394372) (lf 16175145129) (lf 10200743941))) (node (node (node (lf 385055) (lf 17046683665) (lf 385055) (lf 385055)) (lf 11879702699) (lf 14966972615) (lf 17114718383)) (node (node (lf 10671546515) (lf 128657491050586) (lf 10671546515) (lf 10671546515)) (lf 855785096552431766) (lf 423388948615282714) (lf 572022031244836926)) (node (lf 12819095707) (lf 8523341871) (lf 53332690051161) (lf 3277089)) (node (lf 12282290339) (lf 396360752573235268) (lf 495455339820105770) (lf 1867909))))) (node (node (node (node (node (lf 286727) (lf 16643981317) (lf 286727) (lf 286727)) (lf 26940786647049) (lf 114912455614661) (lf 130857723322570)) (node (node (lf 1302663) (lf 105563317338136) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 53331750412361) (lf 62129789829168)) (node (node (lf 396334361072549908) (lf 15302656096) (lf 396334361072549908) (lf 396334361072549908)) (lf 106115288719529) (lf 999920078253801626) (lf 140754603065566)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 436900847076180048) (lf 3162407))) (node (node (node (lf 73733) (lf 12886007872) (lf 73733) (lf 73733)) (lf 8560118009301034123428) (lf 120410282221763) (lf 132507057873125)) (node (node (lf 1204243) (lf 128654135607336) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191824) (lf 680003) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 34088887402538) (lf 6510321693) (lf 141304224686273)) (node (lf 123708011454617) (lf 35738154827808) (lf 9445746397716005191888) (lf 3211601))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 3556941843) (lf 105565330604086) (lf 3556941843) (lf 3556941843)) (lf 450611) (lf 14497136790) (lf 8523817079)) (node (lf 4093911069) (lf 35738221977629) (lf 1826911) (lf 3260675)) (node (lf 11476983971) (lf 13356277955) (lf 15973810374) (lf 3252619))) (node (node (node (lf 1417349) (lf 15033573472) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 7449731147) (lf 17114734831)) (node (node (lf 30238650343447) (lf 136352327729216) (lf 30238650343447) (lf 30238650343447)) (lf 531458844581576742) (lf 15101272217) (lf 141304224653533)) (node (lf 4228128799) (lf 4362592311) (lf 140202833862863) (lf 3277077)) (node (lf 25841275035683) (lf 1630279) (lf 132506789388457) (lf 12080685108)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683653) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030841352) (lf 128107668906181) (lf 130857655943338)) (node (node (lf 1695903) (lf 128653061865496) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 62128917192781) (lf 132507192107185)) (node (node (lf 88520954929301) (lf 138553498501216) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297241) (lf 1810525) (lf 140203706269886)) (node (lf 53330676293663) (lf 140200551833775) (lf 123710025212121) (lf 3195179))) (node (node (node (lf 1122437) (lf 15033171975) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 132504104607919) (lf 6241804309) (lf 974899)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34088216248346) (lf 8389369885) (lf 141303956119745)) (node (lf 8265006124671490523280) (lf 141300197744801) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 11274616849) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 15906480331) (lf 62129856929871)) (node (node (lf 3557007381) (lf 15302311990) (lf 3557007381) (lf 3557007381)) (lf 417811) (lf 6510288969) (lf 17249018073)) (node (lf 6241624093) (lf 68723570810925) (lf 69825498701903) (lf 3178765)) (node (lf 29140078370853) (lf 1613893) (lf 15973531814) (lf 1105925))) (node (node (node (lf 1679533) (lf 15704662122) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 14027448523) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 15302459464) (lf 87421443301523) (lf 87421443301523)) (lf 4353710854812276670486) (lf 123709622395033) (lf 2089087)) (node (lf 4228112407) (lf 35738356211743) (lf 14967070879) (lf 3277079)) (node (lf 10846928735012479320070) (lf 13893181639) (lf 61030211084331) (lf 12885991488)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 8560262138234951729288) (lf 62129722712109)) (node (node (lf 139273) (lf 139648178307096) (lf 139273) (lf 139273)) (lf 62125695688745) (lf 132506252353743) (lf 132507057856689)) (node (node (lf 88520954912905) (lf 16644866168) (lf 88520954912905) (lf 88520954912905)) (lf 101716973658265) (lf 53332555816989) (lf 141304359002305)) (node (lf 87045020344130017658339344) (lf 1144019871287656606) (lf 141302345490641) (lf 3178801))) (node (node (node (lf 73735) (lf 15704342535) (lf 73735) (lf 73735)) (lf 7181000739) (lf 1053962173263995074) (lf 139104396091621)) (node (node (lf 3025491222364862709779) (lf 119858847760436) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607913) (lf 48384015106068) (lf 64877763379250)) (node (lf 120407194820755) (lf 4362575901) (lf 123709890977949) (lf 9482770506747171569856)) (node (lf 3422855203) (lf 9445602264933595545760) (lf 1594332548849745954) (lf 3342687))) (node (node (node (lf 7379454313395251101828) (lf 12215001142) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 14832738501) (lf 69826438324303)) (node (node (lf 99516339658901) (lf 138550679928886) (lf 99516339658901) (lf 99516339658901)) (lf 32988906012708) (lf 5973286937) (lf 2072701)) (node (lf 14832345243) (lf 139101174472885) (lf 12913153249393756454942) (lf 3293453)) (node (lf 125905424130211) (lf 11953832472922519257092) (lf 15638241449) (lf 1187845))) (node (node (node (lf 647185) (lf 16644186232) (lf 647185) (lf 647185)) (lf 7449468967) (lf 13893198023) (lf 140203773485263)) (node (node (lf 10671562903) (lf 139651399532616) (lf 10671562903) (lf 10671562903)) (lf 104465954168998) (lf 52233044189211) (lf 69826907979838)) (node (lf 12819112095) (lf 4228309039) (lf 17114587295) (lf 3277083)) (node (lf 11745435815) (lf 1630403) (lf 61030076801099) (lf 15033171973)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 58829979623499) (lf 68727060930605)) (node (node (lf 1187977) (lf 109962437656616) (lf 1187977) (lf 1187977)) (lf 62126769446957) (lf 8265082710607389065360) (lf 9445818464107210014928)) (node (node (lf 7969822190145161576596) (lf 136355146301546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150418326558640242840) (lf 68725718605901) (lf 141304358904033)) (node (lf 123705863954585) (lf 35738221944865) (lf 141302345474265) (lf 3342661))) (node (node (node (lf 1122439) (lf 16643981319) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 5436448837) (lf 139104396091565)) (node (node (lf 84672462880915) (lf 131953475846196) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 14564253847) (lf 2072805)) (node (lf 1946378261) (lf 8389107765) (lf 139103322218653) (lf 3187075)) (node (lf 6644129827) (lf 1597507) (lf 1062977070777794724) (lf 3342701))) (node (node (node (lf 237573) (lf 13422960712) (lf 237573) (lf 237573)) (lf 15906250925) (lf 1695823) (lf 16175194347)) (node (node (lf 810733705035423876) (lf 123158187999296) (lf 810733705035423876) (lf 810733705035423876)) (lf 32988905898004) (lf 66526963769369) (lf 8389361724)) (node (lf 14832345237) (lf 1135012671898681516) (lf 123710025195679) (lf 3244303)) (node (lf 125906229469349) (lf 8412634141899923931268) (lf 16712016073) (lf 10201636888))) (node (node (node (lf 9961593105864873607174) (lf 17046839422) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 12282159251) (lf 131956025983066) (lf 12282159251) (lf 12282159251)) (lf 104465886920854) (lf 423388948615217178) (lf 141304358887647)) (node (lf 14966579355) (lf 8523341855) (lf 53332690051153) (lf 3178789)) (node (lf 12282355879) (lf 3246987285079943315464) (lf 495455339819909162) (lf 15704342533))))) (node (node (node (node (node (lf 548871) (lf 16644087928) (lf 548871) (lf 548871)) (lf 216195324652584968) (lf 128106595147973) (lf 130857723322538)) (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 62128917192783) (lf 62129789599792)) (node (node (lf 396330512580509704) (lf 128657893703776) (lf 396330512580509704) (lf 396330512580509704)) (lf 106115288719513) (lf 122060556427418) (lf 140754603065534)) (node (lf 1318945) (lf 140200686117047) (lf 436900847076180000) (lf 3211559))) (node (node (node (lf 172037) (lf 13422362631) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 679955) (lf 9445818463007429755056)) (node (node (lf 6107144219) (lf 139654083887216) (lf 6107144219) (lf 6107144219)) (lf 34088887402522) (lf 68725987057741) (lf 141304224555201)) (node (lf 7084274890716363292816) (lf 141300197744829) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 17046757502) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 14027432139) (lf 9298240007367613317292)) (node (node (lf 29139004497941) (lf 109963377180726) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 122060287819926) (lf 8121147447)) (node (lf 6241394717) (lf 68723839311925) (lf 53332690034767) (lf 3326211)) (node (lf 93469629776035) (lf 13624713411) (lf 15973810342) (lf 3187075))) (node (node (node (lf 1679493) (lf 1867793) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 6375989319) (lf 16175194319)) (node (node (lf 30238650327059) (lf 138551351017536) (lf 30238650327059) (lf 30238650327059)) (lf 531458844581576726) (lf 16711885001) (lf 16980484317)) (node (lf 6375612447) (lf 4362592287) (lf 140202833862815) (lf 3162391)) (node (lf 30239321546787) (lf 1468216364241534982) (lf 132506789159081) (lf 12214255621)))) (node (node (node (node (lf 1204357) (lf 17046741118) (lf 1204357) (lf 1204357)) (lf 26391030824968) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 1695919) (lf 131951596797976) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 62128917192777) (lf 141303419363561)) (node (node (lf 84122774184073) (lf 139653010145376) (lf 84122774184073) (lf 84122774184073)) (lf 106115288703145) (lf 6510321755) (lf 141304359002361)) (node (lf 35736342732825) (lf 140200551833759) (lf 141302345490653) (lf 3244331))) (node (node (node (lf 1220741) (lf 15033491552) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 6241689621) (lf 811091)) (node (lf 87421711769747) (lf 1548349) (lf 105181121531399715726917660) (lf 141303419248833)) (node (lf 1335331) (lf 106115557105825) (lf 9445746396616225063072) (lf 3244383))) (node (node (node (lf 110512261243017) (lf 12080021521) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 14027432133) (lf 62129856929839)) (node (node (lf 83417800140907063963435012) (lf 128655075131446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 8120967257) (lf 16712016089)) (node (lf 10805813403) (lf 68723570810909) (lf 69825498701855) (lf 3195149)) (node (lf 10773096719422698307588) (lf 4899512387) (lf 16175145189) (lf 1089543))) (node (node (node (lf 918828892453732484) (lf 16107044881) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 14027448519) (lf 17114718443)) (node (node (lf 100615582834835) (lf 128656283091016) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 136904298930329) (lf 69826438225983)) (node (lf 6375596055) (lf 69823350956087) (lf 140202699612367) (lf 3162395)) (node (lf 96218610196643) (lf 13893181639) (lf 59930565173323) (lf 13422362629)))) (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 8560262142083443769480) (lf 68726792478797)) (node (node (lf 270353) (lf 98967321215016) (lf 270353) (lf 270353)) (lf 62126769446959) (lf 132505178579145) (lf 132507057660081)) (node (node (lf 119307817394325) (lf 16913301628) (lf 119307817394325) (lf 119307817394325)) (lf 106115288604825) (lf 6241869901) (lf 141304358969585)) (node (lf 87046200935750735069642768) (lf 1144019871287591070) (lf 123710025113761) (lf 3211569))) (node (node (node (lf 188423) (lf 15704580202) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 1679437) (lf 132507057823949)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 50583038361620) (lf 2072825)) (node (lf 86871888846994) (lf 8389140541) (lf 139103053766861) (lf 9482770506746634698944)) (node (lf 6644080675) (lf 9445602264933595480224) (lf 15906709733) (lf 3195235))) (node (node (node (lf 237585) (lf 12885426193) (lf 237585) (lf 237585)) (lf 15906218155) (lf 15906480325) (lf 69826438324271)) (node (node (lf 702645114753925252) (lf 139650191573046) (lf 702645114753925252) (lf 702645114753925252)) (lf 32988906012692) (lf 8120901657) (lf 68726792364093)) (node (lf 10805813397) (lf 139101174472877) (lf 15101321435) (lf 3326221)) (node (lf 99517413499043) (lf 112713432342723) (lf 16712081641) (lf 1089553))) (node (node (node (lf 385031) (lf 16912449553) (lf 385031) (lf 385031)) (lf 7449600047) (lf 14966972619) (lf 140203773485231)) (node (node (lf 12282175639) (lf 123159932829786) (lf 12282175639) (lf 12282175639)) (lf 104465954168982) (lf 51133398278171) (lf 69826371108926)) (node (lf 14966595743) (lf 4228309023) (lf 9371954918371161129118) (lf 3178785)) (node (lf 12282306727) (lf 1695943) (lf 61030076801067) (lf 15033475168)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 128105521225897) (lf 58829979607107) (lf 13429734148749316948012)) (node (node (lf 1319057) (lf 119858042454056) (lf 1319057) (lf 1319057)) (lf 62126769446953) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (node (lf 7969822186296669536392) (lf 138554169589866) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405299277976) (lf 68725718605853) (lf 141304358904001)) (node (lf 123708011454623) (lf 35738289143856) (lf 123709890961569) (lf 3342663))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (lf 95669055742114) (lf 7315529805) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 434227) (lf 14966907031) (lf 2072757)) (node (lf 4093878299) (lf 8389107757) (lf 1008927827197264028) (lf 3195139)) (node (lf 3615787041520735256611) (lf 4765294659) (lf 16040927399) (lf 3285391))) (node (node (node (lf 9887797121271134814212) (lf 14630469649) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 6376005711) (lf 140203907735787)) (node (node (lf 1237015) (lf 15302393920) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 66526426767385) (lf 68726725247036)) (node (lf 14832607389) (lf 1135012671898681500) (lf 15101321423) (lf 3260687)) (node (lf 6641602578041397330052) (lf 1026930679425286276) (lf 16712016041) (lf 11274616837))) (node (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 16040845519) (lf 1974385)) (node (node (lf 12282224791) (lf 136354072559706) (lf 12282224791) (lf 12282224791)) (lf 106115288719541) (lf 414381199000682522) (lf 141304358887615)) (node (lf 12819095703) (lf 69823216672815) (lf 53332690051105) (lf 3195173)) (node (lf 6715398561535624495238) (lf 396356904081195016) (lf 131407546245323) (lf 15704563818))))))
set_option maxRecDepth 524288 in
private def p2458780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275a4fec317076127d616289ea930f19bc382475d83e2171a105c04704151b9e1b486f28dcb178c353458f8eba01f22c6c7110cca1c122a0c6110db114fe06f82e6861b027c04e80f7061a048220fc48f09b216121aac4dd13e9018e1e6841080c3018c03083550ac215ac29f43558a8215141aa887110fa107c362858c883f21f43788649083e028c05086a50dca1a821aac87d0a820d54432806300c214fc280850d0a8a163c42e898710ea1b144f9886d0dce181432486f0930f028c04e83f10bba139c20b46e981960b622c7c4cd091e16121aac54106aa163635b887486ab21f42ab8861094616341aa885113fa21645018855057a1b142ab88610b1e15042a2850d0142027c4c386e9076e0d8c37a4a038a1a280c4ff884a9407027c04e8a0181ee0c1c09049ff89ae27324c3c6c50946151427c86b50de2106c2fa8649130d27f636289fb8a8a27da4c3c60510d90d562c7854110fa15144c388550d8a1514050809f0b261bd442c836306aa0eda4fcc0f70241261e36286f506c61b1404f898710b227de1b486f48a83018c03085430aae15024fac1930b0d27ce32586f093e307ec2e649ef83f617224f6c2c505cd1a26247868893d70d9417349e987ea0f2a4f3c4a5094e18ca4f2c36305f91cfe3e4873e93c70b141744943928601f24f0c2bd05cd031e06382d693bf0afc19882d493bb0d9417249db8bc217124ecc6bd10d11d363a6805e93af21a4360885113ab0cf436e49d383ee27124e8c5230db11cf619e86da8e771cf439d49cf8d8221424e6c0cb0965272e1a386dc883f173c434441d81960b5a11ac07d0cb21d843d987c0846708cc11a84fb09f2049c095841f083a18ca37bc3690ded0d7e1e3844907c10d761af806906b927260fb822a92cb0d644b249c78cd207e42e349c5860a0bd24e1c3f111e127060d1853d0b5126fe3828709071625223e5c3f70f95191622c806f0a7a19124dec45507b526ee1fa89bb0b8a1324334866701fe02424ddc01f07ea17142e4866903fd269622a83e0933f19a43524999808e042a4a3c17302fe0eda29cc539128d265e1c4866d0e15264e1c38708931f13b42d6496992d21b043fc496992ba1f8a4aac5d90b8d0ff61fe87e68fdf037c3e9c4e9131d1f361f684c68f97199c2e247ab83c617323b3c1fb05f11d8e0f182f88b271b241b786f480bb257402e43fd8052009c4dd405d8f9a20143b187e707fa1fac06f87e312e20e1c40686c506c6266402e87d3004e009400087cb0dea042c0b7899301d606643b387c70eed0ff62c9899901be00ac01380250216061c0c987f50972265c4ab850d09c21fc43f7855707f9118622f84608ec7037c4cc87e3133e1d8c4068955004e0094085818712fa1fd42b0802b004e00944b44763933e009401387cd100a266436380df01ca1d8c085805d0fa60de437986f508d6264c0cc87770e7a1eac4ab85548ec700ac01380250216061c0c987f50ec620342b08969932e138425c87ef0a1a0ff626485ab07ca120c1fe4763804a009c085819312d21acc4ab8762933f1f3440289990b261fac4cf88090e2a1c9c40687f50d8e009c01289bd0215267e3f58999133e203439087f512fb00ac013897c933f009401387cd100a266408587eb0d8e039406f805d0fa600ac3e589bf0fea0664397877710021cf43ac899f12961bc41bf807d12e6119c22f84e11349267e3e987cb133d26fe01280270f9a20144cc810b0d8e26f64c989b786f21bd24c9c02b004e15fc25c45939332037c0158027004a042c0c987f5136e13842c987ef132613223b1c6c70fa61f2c1b7894b0dea0b94235855504ea1ed43a4c07d0e921d8a4bfc33d064d1f364cc897f0f9926e635984b492ff138c4bf87f48f9b037c014802713721fac35d87cd0fc61f9c4ddc2bd05b126e606f8999136f26dc01380250326042a4dbc9970fe926d635c87f893670a7c10746378c6e01ba4d8c6250d411f3618487cc9333037c4cc49af8c761a9a4c8c63b132126b61c38970935707dc2e349a98ae6269e33c8704934b0ff43f749a387e217123e6c7d50f9a130c26282f905ee060c23d89a1851202424cfc6510ca601f24cec5510caa1bea4cdc54d0b12118623086f09333132c4c784d50fdd265e4ab87f1132b155c261499387ca0ffa4c8c63d00dd263e1f884c4931b0fc4263476f8f8e1dba4c5c6f508d61bca4c4c07d025a1d6c3b8c7c90ee1261e1aa82ff0769261615a83b893070cdc36e49818ad210b4285497f8056009c35b880912fb148c25c497b8cca1c1a4bcc5d10b8925de0fb82f892af00ac013895692eb152437a49738a8a130a4b8c2ff05ed25be182838705f525b616282e492d715b426449698056009c25a496786620c924b2c35700dd258e18082f892c315ac264495f8a261b723c4c7c50f11257615f895b8052009c16c495987e217224abc4a30969255635f88088f231efc3c84953857e0cf416a495189461ad24a4c47d1291253e33d847d0121253632e860c92971b143794949851a024238bc7170e09251e29b806e928b13a426249438eb6250602f87418e821d3a49fc73d018a1cee39d800c8c67003402f873b0f8e1d32318c6330c6201ba49ec42d0ade140a49dc6c906f21bca49cc3470db524de1f884c0926b1d6c03e4933824a02fc05e493181ee1312497c1f70b91) (ReplayFast.packedGroup 6 0x1c532c90d0d7a241221cc4a3096213ec27c86f50de204a421c846514c92a961f885d9154719742e24007800e2a6e496878d8d7a2462003ca9b000e15243c64aa18a4a14844a04a73857e29ca003c4cf000e1e3647c85f58d7a2402003c6f506d20dec1be8a5f0de20afc251850f153204ec35a84f9096212cc2c3800700f217d421c80cd0f192a6e54d89011252152437a884706c60da454c88d511ce224c54fc30914e92a7635c891695372a6c2a48a9c93cf072c0e689e695372a6c54ec6b711fd2a6e37a836906c61adc52588e5153229dc4484a998a1e128c5474a97894a129c39d4a958a4229f2549c8ab15231af44514a8f89a22732255c4ab0e852a36232894287cf0efc1f34a8b854a083a544c04703260422543c0f709852a162d884a90d692a0e0ca858a950302fc19882d694ff07244ef45118a2229f6244858494f718d434e4a79915229ac4914a77860e29d607b82f694e70ce4538c1cd05a929be107820d036207b2536c91b091e23ba535c29f073d29a61bc82e694cf0df4532c37b1285298e095863294c3123c2004a5f8136025c2c4486190c2006400a80170f3100361ea800d0f3917ee15f86b4846708cc2fd4a5d8ed6163a52dc1950e8e1dea3c6c19508421e343bd413b8946143c2c2858708c21d4c3bd8195027613ea4cdc587133614844a14a598ae615d400c4a5788e211ec20b4a5586ca0cdc1cf4191900a242c41e8873124622442c385850322062c529c48d090e250a528c047041d293e487851312052936143828b038d07e60fc85cc9497234c423892a88ef11ec23b83ca9467241c28988fa944b0da41bc88c494331bd44238a18941f211c46889f3119d26de0be8136907720ec48948478d9226da347c68f0d221812421c843108e136426f8888908f23ac26e88869087242c44884db11e120fe04e803c907718444884837920a1374445482f905e1b62419c0fd05ed20be36d833d116e144c45a482b84a6181a412c7990a261f1a410c06b026d207602180410b99206630288030c8d20561b2839e9007181412b860c8043200c01047f38fda20623e8c7e910291f2640587c88f8f1fdc3e347c5900e1f123dfc80f0f7d1ee63ff87b88f6f1f943db47b38fba1eca3d1c7fb0f451e863f087a08f331fcc3cc40918fb2024201ec02d00790146016805080a700b4029404b812a012a024c0950091013604a804c809700d40254049806a0122026c035009902463e88090803300640484017802e024200ac0150121008641d8020903320940104815904200823e4c84300411f1e41780208f8b20fc01047bf908e00823dcc83700411ede40e80208f67205401047a3906600823d0c81900411e664158020810f021c0104085810a0082021c04300410106020802081130224010403f807e008202fc79900bd00363cc800c80fb1ecc03e47538f7e1d4a3a3c7bf0e8d1d163df87448f1b1efc3d147438f8a1d0a3c0c7c50f011dae3e2876a8b6b1f242da478b8f921e823c2c7c90f191dfe3e4877e8ec31f1c3c5475f8f8e1e122dac7b70b691d5e3dc85b480fb1d8403e47538ebe01f202fc75700bd1d463a8805e8e8f1d4c02f400d8e8e00323a2c74500191d0e3a1800c937700644dd499b8d8a266a501c6c51449270600c8a02937f010c4df49bd8d9228ca079c30701e5265e38f899693631c9c4e0494f8086253a074c03701d10a9604c82a4854702641514195812e06520ccc0970331065e04b819683a300a40e841cf8052073a075c03701d507ae01c81ea83db00e40f643e780760f9a1eac02b07a9012e012804a80930094024449181361242026c0250099033e01380ce89d7028c507430d89d60c324d2c5cf1361128601989bc87bf00cc4d2405580660f7a01ec03d00a91276051849c893f028c25042b98146127a06cc02f01b1035e01780d681b700bc06d40a181420ae215bc0a1056d069e04f81a680a300f402841ad813e06b2029c03d00a506a604f81a89293010c4a44101807e04020ffc04103fd0f6e01983da81bb00bc06e42bb81420aea0d5c09f03550f8601983e087bb00cc1ee43e380660f8a0f0c03103c1077e01881de945b00bc5164a09889228221afc03306bd29260c983a0948f013c0904a4587ee1732521c1a10775290634f84730d4d28de21686710c091d6e02781228e9f28e432a807d0eb61f243a78a370c32185c02f4a3f893216aa51ec6290c5601ba3acc75900f928ee2b08708947314a41a786dc946f1b6c36c834f069a149c02f4a3584ee09d41724a33870228c62a786f48f2f052c16b475580be1ecc3aa47418c221b6a229c69f08a61a9239fc73f00190a86150805f0e821e5a3cdc7c50f3528be134826705c928b605c815101b528ae28986d8945319bc3864a2789ce1312512c5490de1288e2298410944315ac386442b88560f2a320c72f09361a9231cc60f0c0d18de31c86368c7f18fc0368640943f07dc17a4a1d858a0de41934a1b92761bcc50cc36911890e560fd82fc87270e540458392942f14a436e81450b0d285629d853d00dd0d6e035806d06b5284e0c1839681e70e1407982f694230cdc4704a0f88a61272506c2c513b9268602089a0941705fc26447598f8e1d62504c3c70865281e15f82d4940b1c3c38249b18146028432e89b0940700741fa81010991275e4ec88790a1a)) (q (ReplayFast.packedGroup 6 0x1c3a7832311852cd619f86db048e0c92599c37d06f624d2234c46108d21002534c2c514d12cc61c18b168f831bd41bd837d0dba1b642c28ac1067e10fc4a143238f8222d425188b70a92148c37a86dd064613ea597c4b3019210e419f86dc964f111c24e4b1790a2005400c80170f6d1f063e08b13917e2be635c88b88f8322dc291884f10361f8c26786dd0db2260c560832f067e0d0430788b115f21bcc37a86490a9e22e43e086570ca622ec45e85cf0c0a1a743e589a3162d1f0649a807d12821f0430d86170cb12be630784cf0a46213c40d87e306c60df41bd89351282186c30b843f088622f445d858b0962061c25283b7035e0acc156823f149f1974303474f800e2be43a78a4f13a91d3e57c80070e9e2284593889e8e9f2be4003874f015b02b447b833d057e2754417c32709ea1bd2056c33d140e072c15f82d714e623dc1bd837d10c61fd4416882f13aa111428f89410eaa24d43c987bb0aa202b45898a850c3e2cb632886f0963b14644ea474f95f2001c3a78b270fe2217c58e474f964e1d3a595c88b119a2b7c476474f90be20a43f8874e96531ae44184b278a2627520b6c16d02ca0422592c169161d02b605480ad06561ad4137805c9647005c3d04b21802e1f1258fc5450de92c7615f833d13aa28e419386f50a4e153c5874a7d8a4e29f258dc2b30d4d2c66242858880bb17c411b4025804e009402e8106962f109c24e4a8b860e2a2a58ac40310b51d3e4ea852714720dec1be82bf067a281c5398b0f039625043aa832b126a1e4c2a682370e9e1bc2585c36906f60df45854b13940e2c4653981cb0c652c2e5398941126a15345854b0f857e29cc16b874701521dd40964b0b8ef22c2c49a4b0d94e62502585c461032a162257cc00715f22c26579890e960f1ae448c4af9800e2be45798b02960b1d644ea852b0a5a29cc3a64b03857e0cf436d83250de6183c2f6822f0c92181c4834b018bee08da57fc2bf156e0b5c062812c95f32be40034afd8d72241257dc6b911bd2be657c8af311412be61bd837d09e62bcc41687f510c62bde15f833d13aa1b6c5398a07156e0b5c22281cb018a12b43a687510e861ad43b787610b6204b457ac23706552bce29189d495e32244577ca7711c92b062a68ac087a31d641e88934800f001c5544aed9176192c45e49ed89d2130c06f80f713da22ba575c4cf0eb224d45508aeb094a12ca575c0c901860f463a683d10e7d2ba62ec89a295cf0fc4264499b87e21732003c00714c91ed623587458e921ed42aa404b9212192c4834007800e1d14455892d0096266c4494ae595422a3c252c4a5094e1cfa4cdc99b12e52b3e3ac89350b1e1d0c3a68aa107a1266e06584d1101221dc42082bf09e62adc53982d705b2245c197833103960b4c4738acf06c60df41bd86490dde2b344cd86550ca2061c48f8925076e0acc15686250b9e181c2e38ae3838a08fa025c4f31156012c4b9ca9d1251081e06f8972809721dc420804b11ce0da40dfc2d313bd012e081880910ee21041cd86af140e202443b84cf14e60e6c42081030d5e2b741bd837d156e2b0c2a6893515421d643a6874b159a0de446a830706c60afc19781bf0d6a0ecc0dd8291040e12c41e9804a8d5f29cc55b81cb05a62b3c1be837b0dde2b0a0dfc6af073629cc55b8103101221dc42082bf15ba0d8c1be837906f60c8456188d50a9a0c1c07b8acd05f6078c0df4745800e1d143c64a4986622922570c8e906ca235a56fc0f70fa52b5e55e81fb099215a45594abd83f60fdc5594a9191a62a2e1b18a748e8b1adc15f84f3157a0e6c5488ad715a6133c4ad8ab714e60b640658ad50e8a2b741be837b158615343ac89350e961ddc3ca874d154206542c58489091a012c5454ac3899e2b0c0ca899a95bb0afc26782d9019603145398ab712b6252c37a854f0a9a2b645668759126a1d2c3bb87950e9a1dc45508195025a162c1968489091a06e402582a5040d08c6118832a95b704942834ad984d609d41044ad787360afc27980290396073456984cf156e2b543a28acf05a61bbc1be837b13362b0c0ca80cb159a118432a85850a42279c3aa87578d6a12d41e18756959b133c56647458d7a20c2169c4cf0dea15342a786f3156e072c01482bf0e8a07340e58029057e148455089e70eaa24d435a865704e21d5c1e1832505a612d256ac6bd10cd1d165628745094a2b4625883c30d691d163a287430eea163c0968ad095a71af448a4ad184e20cb2567c4cf156e1bc4379854f0a9a0dec566c7590b1e24d43a68aa107a22b143a14abd957a2afa565c4cf14e62adc3f5882310ae0afc3798a1b06f61d642c789350eee1d3455083d1158a1d0c0e582d9019622140ca80f70b16130c24484e911b12b1625380c509650f4625283d109612af627983690de60cc4562854d0a9e0afc35e883110ce2af2564c2bf05ae031441e887314bb0b9c51a8a5d01d12b1e4248813064e26241924ac58dea0da455f4ac38eee1de43ac8aa1158311842c24abf8d7a237a55ecab705ae0c9c19280c513110c3642a830d10952aee489864b12212ae6470864b11c52ade15f833b156b033416b417782ee0eda559c019002a0102558c04704192abe3b88785046e0cac054812c955b011c2014aab87ea17324c4c2711311001e0038aa991822a9e35e88b8800f) (q (ReplayFast.packedGroup 6 0x172001c0030fe22bf2431c7550f260cf415f88628fe32bcc3f848a1965a299a431c953164a218a14dc29b0c3a1a1244fc02700520b6a44ec0990d0d226e11786490ca608dc3c987550c0e21aa431c32b039608da3fac11f0242055c0d547f180061dc635b8a9c81f32acc07c82f68eaf25b4462457d891e1a1a29cc0c7161914861b48469866229aa1f3c475086509061208502815b2bcc485400380060f9c41687f510c6228405684f316060df41bd8af687cf2bcc00143d18ec208da191c48b0c261a0a060c0471332042406080ea848305f42844195832a1d4c3bd4231808e11a20dfc1fd0b99064627e841b0c0904ee023840107ce100a03cc2bf0481000e0018a6480ef174c4d1403b857e0b5c1938325018a05ac4c44003800e000c01d86f506fa0dec1b48077109a205c44f88a90946143c26789cd027501de03b8a99032223fc292852100f101de37a80770a1e149429087f11052217c47f84cf161501de37a836906f60df4423807711fe20f443988d3112204ec2668adf11e101de2678a5f158d00ee2a4854f0a9a1fc4414885f113e240447f84cf00ee29cc55b81bf06f60da4599875311b62a843bd8725032a23f4529858a8007001c279823100061bd4378837d06f60da401d88ab109a1f7c40b889b0e4a229c32889350ee22a8419c82bf140e2bfc121832a807700ec37a836906f60df437885250a4201e44948805107a21cc47287251246194419140798196134437a837b06fa1bc415f8a7312ba0b6452f81cb07a21d5403c865513ce1d5a120c33b0f2d00ee37a88470a4a0904469803b1121090637a836906f60df41b18847099e29cc4ae8a5f1586090440f40038a1a0afc2a2854f0a9a000c42687df102e141c092853910fe032c16b833915422ccc2be4539902e1f7c426854d0a9e14e42bec6f30af70cb4193824504e22a8449a453986f22b2c44c4003800615ec2bf80cb0a72025408545398a9a153c27980771252201441e85390de6292447287251246194c191c323126914e603b883d100a1534599832394e62a82001c57b0afa151427982bf00060c8c04a885310920de417380df11390c8e2a6854f064624a4402883d11a60de449d8ac906620ce44728aa10e4a24d432989228647153415f8a7312ba2a8429c8379103e2cca001c57b0afa151428683230006025442480f7113b130c26484e907ca100442d4323857e224407b85070986049451684e9107e00ec19188e5075b0cc4193432381ee0c1c08c83ad14e900ee1b1836915dd000e29085250af615342a7854509e60afc539895d15421d343b78323037e00ec0018813025a03dc19384c3066213a4530432386c60da45998241904629dc4094231800e090411888471496226442984cf03222b1a118c2bf0a9e1534118884d0fbe205c4548899099e0de449d8ac514ba25b451a80cb151e24d416c81b1094908c611883228d5f08dc196423189e6134456e80771252234c1bc8231127501de2a6854f07a20dec03b43238646026c04b8873099e162a191c54d0a9e151427983231252201441e88d306f224ec564833106760ce447287251246194c3ac8a530eee06542c584cb099a270c2604323857e133c55b83230a7306fc01b803905da207a0dfc95d037e1aba191c95d0a9a153c1bc837b06d2289446a881f0e4a1d6458588d10eee12345414241857e001c19182410dea0df41bd8369032222ac42687df102e22a444d84cf01961c944538ab705ae161419c8a5283231bd41b4837b06fa14e449488e50e4a29cc2688103032116d60e582d88a73134456e8ac107a109061208a92818f0afc19d80c6848313cc2688add04821bcc03b89290463292447287251246194c2a284f309a22b7403b8805100e21d441e854f0a9a24d4118883d09a2032c56e8935100a0afc16c81cb15c90b4e00585b480ef032c2a6854f057e0f4403b82d305b109061bd854d0a9e0f44494854f0a9a0dec1e88ad284630afc12083390a722a3c28384a5024a08c21e8c0cb09a20afc539895d05b2072c5758037006a041a191c007064622ac454887f07a22b2c37a43d1899e21fc40b87df109a0afc2a2854f0a9a03dc26184c909d20f9444e8acb0de62bc4453872511360cc456289df156e0c940d9824304e20f42578c4cf091e194c3ac874b00921002565c36306d229dc44d4323800e0c8c37a836906c62b2c52f86f506d20d8c5638af0966f08bc3034ac78dea0da41bd837d14e62adc4ae8ac30b0e16144208823032a1c943bc8839091a25023a7c6e30a0d0c8e2a280070e9e0c8c3798add158d0c8e2a2874f06462b7604d80970b152b1e55b854d0a9e13cc15f8add11221f6c4098ac50d5e0cc45634add8a9a153c15f8add06620e7c1d08327052616042798ac5025a1dd43a9803b006a100456f882695bb15342a7854509e603dc26184c909d20f945308929107a239447887251246194c2478759166d29864ae86af006a210441188270e4a298441c46af8d5e2b72191cab706452b2e2678af0864729cc2a283230e9f132c26784c301ee2242191c3230056009c25c432386d20dec2a6854f0e9e2b2c183881306461d645298b378eee2a0a565c6ef06d215342a78545159623923a7c3630e9e29d4409474f86d20dec1b1854d0a9e1d643bb81950b16294c53a832391262214392888e800f) (ReplayFast.packedGroup 6 0x29cc4ea86db00f211143aa87bb0c3e10e4340c3250bda1bca21cc9d5067a1b6c222807906fa0dec533855115ed07b600381ed0871148619e82bf083a139444844399402148442b86f50d021bc20f6c00708721bd41bd837906fa1bc44f98681163a07b221cc9230dea21bc400883906c60de4468843909ae29dc447443986f60df45398ab715ee146421c46818ca229cc15f895b06f60de419e89d50db601e430d86810ea2299c3c4803514dd1dc628e851f14cd07b64a981cb14e61dc40f68787057e0cf416b89d500f22aba3b8c09501320832003c771000d0f76374889284e3101c1e283dc825716bc23882b881f31adc4924007800e2a4a060c5630abe2aca003c003000e03e4060877681f3001c41f80f9057e000c1cd813d025624a44798a790a8a2b2c44981a509ca27e42d485ad11aa11441bc82e70572037c23784c68257000c1388ad3107e1af441888670eae23b409586f312760df453982bf12b615e42698ab70f62119c023888b13f22332095c83110ce1d5c53982bf12b615e4235812b0aa624fa095c86714e60afc4ad8ab711f2134c2a28579106204ac3d884e502ce222c0658998913b026c44e4a4b808e119a4d8c09f0146275c2d5493f89a62adc3d8475786f627b2245c1a5060e0ed2138cad30dea1bc432486510d7a17a453982bf12b62adc476883110ce17142698a6707ca122c1e983fa80c309c404f80a300c216ba003c003000e1d5c3bbc9250a42239a3abc7571402148455f40078006298400342d388622062095c9b10a661ddc283819f026e02ec4ca40b589460afc062812b016909c604f80a30b59001e09e82710de21924003427184e20b4a3bbc5330aae16a2357c2bf14e62adc16c893f0e990b4e1fc88470de2192403b8b2a84e3000c569839b057e15e44ad80c70dea211c37889f306fa0dec324865100ee20c44338b330b1e1d6406584d70ed61ddc16c81990396041425280eb05a61ad209eca8b124903e600180f90d5e1ccc060c0c1027a09c45258545057e15e4539895b158611a44c586f310ae208c46c88850ca613942698ab70f6205bc1738a8711891ec63a989350f621554251894115bb0f4c28b84b0958715141b48a25110a2a7e2728a8684e304f41388a4b91ca0da45254271857e15e4539895b018e09c44c586f308d2194c42b882311b2137c561427186d2215c41188d9008e137c2338a9e827b0afc41c880110de238c1b4833114e6277c16b8327064a262c37981cb02d602a409e827100fa1d4c49a873f0f261dd411b8a85025903062bc8a010a4223943f688590182221437a86f114320d8c3248add09ca03dc17e81fd0986158c55e4add8b8a1db635e85e8818327dc42b882311b21bd442386f106fa0dec32887530eda1dec0604a0193ee238a357c83f057e0e6c393884110ee24a449288f314e629e45658893034a139450088d506f20b9c4b6893b03ce262c0b782750c9601f452e8793015e1aba565ca73101221dc4208579008e137c0638467153e1bcc3298ac3819626640b387530ef60662233c46108ce100254fc6ef14ce122c3418443155929e64798925125221dc420839b107e15e437a88470de20df41bd88d50ca21d4c3b6877b0182224c4fcc1a5060e13944fc40c189be031c0cc80c081f3000c53080f88eaf2a2c54f8a790a8a1bcc3248469110a13b41f885cd098e078c07b875694f315141b48a2514f2221254fc2bf0d7a107419888de95171af44894a7989da2a1a530c54514a3138449b40f981f21bd2525c8e5066229e207cc36901f225e655f88e681f31bc43248727000f01dc48b4003800e000c45b8a61014e03e439588b110a3148c4c144db93ee22c207cca610006230c427881b0fc622dc45e80f90a9e15344bc89ed10a104ee26d813a93db194c37949798a9a153c427881b0fc60dec428c7590e6f0cfc294874d0c3b149c30d86d88a5314a42bdc3410db903e600188c30dea000c46186f10006230c1bc88af06c6225c45b8a61014e001c36a8737117a03e454f888109b61924247804708020f944bc88b8867f0cfc152c61d0db503e645986f506c60de445783090de221443f286490bba171c2e281fb03fa0fac1f780f90081029e53086d50006230c427881b0fc622dc44b8007117e1cd4398839b0cfe292c54585450a9e15344f688b3129615ec45782c512da28d459a81e7126a1d643ca82a5014e1dfc0e88a508af715342a7854505c60e6c427881b158615ec4404ac3808e2b0c135827504192b0e3ac858f0f2a1e2456549ed917e213c40d87e3116e225c4a58ac3115e0b144b68a3513da2cd40f38aeb11012a2e37a8a4b8cfe0e6c427881b116e225c1be837906f622bc54585450a9a1d642c787950f12292c4408ac31166011c565c2a514dd2b2612786da854b0a941258ac7867e1b6a561c8510bb20fc44dd89ef099203f43db4a8b917e22dc54587e3109e136440d8a170a461f02545c6f11166176432489a29507064c1d140a7899e029a2bdc0f71506129e1fb84c8814f0b141738a5d094e029c057857b09652a0e1838a75070a2cc2525c379149527b637a854513d929860018aa894972a2c457400380062c245254a53894613e2525c0031232000c516c6bd1259123624684430d0527362748936938716c43a14989814e03a24aec33d0fe30afc20e405d837a)))) (q (q (ReplayFast.packedGroup 6 0x2096364838101ca0b9a34bc6970026004400787c90e531af43fd46978fd21a5c39487e594de1f92394c80f0026004400787290f8a0cf41bc82c50d921f5c3e789d51296211c4c5882f00f200ea394c6b90ff51a5e53386970e52209438387210fee003c00880130f9229bc57987b694df1b043fd4729904a299c38a872894cf2094008800f0026299c3db87050e421c543fb8af30f91299e01780310e1a1c141d383a905c120960098011001e28041c5808d04b615d438487150e3e1f24010866f0026019c3ff8433104a1502525c5710a050136026810686bb032c1ae4a018cf627ce33c8090904b004c008800f0a1a140c41249b58502028249fc37d1461236625184b2914f0fc4278489f945e1a1a44dc3a3028a0e7a431c7130e09216e27484c290af0ccc1cf48498ad610c240ac37f146a252a405c36f05c919ae33585730e091f7e017802d033a05fc08c47c7830e0e82116c065005a00c4114822d04fa0aea394c7070d2f15d42b98389012117f614f88148bc709dc4a145bb82f60e42290c62f0c5a01ba252c29f0d0d122e35882d488c7219400b80150f8d0d7619e82d6867715cc190c6790e19096e3908a3a82bf05e4080409585ce09cc174403d82be000c01e80950a4107b600b8019007d025619e837b06fa0afc4ea889f12ba129428c84ed012a216c4138af6807b096c003800302be1b540f6835d0e5e01841bc8363119a118c01e888a84b7001c001815f0daa07b41ae872f00c20de41b1846304b6234c01e889084b7118c003800302be1b540f6835d0e5e0de41b18321107e0254463825b110d0c8636a833b06b9096e18381a50772048c12d815b06c107b60af833d000e0afc001848b083a0da41bc836306420da41bd837906fa0d8c25284ed03d912964ea8519057e0cf444f881310922bda245c15f06d20de41b180070006122c4ae88df0e5e1f7a245c36906f20d8c003800308c6122c190c8e50e5e0c82245c15f06d20de41b180070006122c0f6c09511b21cbc0f64095867a0dec1be82bf09a629cc55b89d50db6227c16b85190a5612b425786b5012a2c3c43185f10655122e0af836906f60df42458b1d0fd6208c42b8af68917057c19dc003000e1cbc030849b13aa14342d781a50fba014419d446392ba057a1ecc65d0b8d0cee39780610936178c20c85bb07b21a9c159806f034616bc28689d48643234c245889083db231c245888682bf0da41bc80070006057c35b88d511ce138c39483090bae1b4a0afc007057e000c0af81ed065e0c8420e84e511250c8619782bf05ae032c35e809b89ca222a04ac09b012a2c520f6c4cb06d20de41be8363057e15e419d884110ee2024473892911361cbc53980c70196107416c8321122e07240e581ed094a118c49f84e1149623ca231c60f0c4a118c48f433b86d20d8c39185fd100e21d4472833b10ea201c39186eb1322068c1db86970d1a1a542d584bb0b8917f639184cb06d20de41be8363057e15e4539895b156e1af441888670fbe032c20e82d90642072c0f6850d094a1bac30786271222118e32a86f108c617f219dc59f076e0acc50a415f800e000c0af8ad31251057e1b4837906c60afc19d832f083a202c43c88d511ce224c397803d834a0c1c1dc825b06c2057c0ad85af0246126c01e480b857e0cbc20e836906f21af4391806111be1fec44583571016069450a88a1893216ba405c965005a00bc3f487dd034a0c1c091433b86d20de41b182bf0676107444d87230d7a1f7e46f88cd0916222a19dc36906f20df41b182bf0af20cec45088411016202443c88e7122e226c39784d701960b640e481cb03da14343ef88a7127f1bc4324893e894b299c5998441094a12d249fc5cf0b8a1a742de849b09320f141ed41ed8196135c56284b3094a07b2453c5450b4a16a424d8187133223ca3efc72f0fbe18da450c37906d20d8c39180610d7a237c3fd88cd114214342998a1511f20acc25183b3060e27fc44548a18e46018437589910fbf068c3ef44fb894613ea44ec4df1559226e46a88e711261cbc245487f85661a8a3efc3b70d2e16ba0f6c7690ef203ac0cc8104800f000c0038005114e07b43ef484d846e0c9240bc33d057e275419f887f0de91f7e37a88170fbe213419e82bf13aa0cfc43fc52b0a5a25041938757131605ac49a42378366090c11b41ed83da1ae445141ed915207b443f833d057e0b5c065889a90ff229c2bc854506f222641b4837d0fbe21344ea833f0a5614b44a08779150e130c0cc887f01be135c06581049137139443f41ed83da229a419cadf09e91e1e0db81ce89eb20fc4fc41ed902e1f7c426833d13aa1b6c19f86f10c36194403c8a66800b001c00181ed0f0e10e4419886f136a2754296833f0a561d543c9833d0db6184415f84f5064a1d5c00282369067138c419488f8196041a419c78706f20d8c2a289d50a1a1464419836915f520ce39685a9033e068c35c88cd11f20c242838833026d1e1e37a84390f0e21be35c88668f0f0cf436d861b13aa0cfc4da8b2900f2228221cc6b9122507b6003843903d91dde20e889089eb0cf415f83270eae262c0b58b04887310e419e82bf13aa1b6c19f889f05aa1d5c03c860f0c3618440e584f5064a226c37944f580f20afc19e889f0dde22743a688630ec213d457a4439867a0afc41c880110de) (q (ReplayFast.packedGroup 6 0x13e436c841b0c1e1812232c65306fe252a14ac047136506d60da88750d7221a20dac8691096135c4eb89d910f22044051809f0126020403f87d5010606d427085a70a8a15842ab887d10c21b1428c84a3165d06d6425829510ba06d4397887110ba01fc040808313b221e43608b1708ca1b6c36e861b0a5a2c2a232c9d9067a21e20dac84b13b221e442c89cf09ae204404987d5068e26e44e5893907a614b40da429589ae275c4ec88791022028c04f8093010201fc3ea808300c216ac14a84e10a8a155c43e885d10c21b1428c84a30966032425887dd0db213ec27c86f10dea0f4c128816908ca178a585c4d71022024c3ea81b513712c2619b86da925f17544974b058d8a1b9a581c0a3013e2bfe2ab85a695ef1b1437a49b9883a032c4dc4af584960e7a4d8c5190db11be62918540852b15844d841e5852a079410645b5858216d2319c37f0ca61be2257c2b50d3d0b763a487c285871b6436e861b06821d320dac3cf095e0b7416b824f036a0b0c31944ab8ada04d428344a9895212aa578c6670abe1202165c2cb0d692bbe2ed8aeb83ea171a242ca7d0b0a161c242814512852b9638a89a915862acc2ba8ad787161c22561c715157b19ec55ac3890e0d2ace42a8017002a00643e84aad8e4a0ad435349dd91ce277446a4a8789361cbc2d74a3d80be28563de861e94030de449d82e50c921eaa3d9c84b002e006400a87b293e70af417249c5853a250a060c66f1345003e00780c083db003c0f64521801e14824c8c00f157925960078ab2903b003c56b4087801e021a042c00f010900fe007803e8113003c0444041801e0102021c00f008518de0078636901f003c50a4807801e28f2322c00f0c891ffe00789908ff7003c4b2406f801e01ba318c00f0c611fde224843082a7054c09b47ed801e20723f2c255047d1f860ab83b68faf19bc2e6400f801e1fea3e7c66f0e0d1e6638887068b7f176c4d542ef8b3a141a048c0ff05f9019e1da83b10d321cc2019c48305221a82018c4950d3900be0c98104805b118424840238ac21c744c34013831a250a008c0f712ed003e0098011001e1af43e486c10f6e008c58e87988047004c008800f0d7a1f24016802f085a008c36c850d0a46140c2ac87f6804700b4017842d004600cc018860f0b7a16fc302402f8026004400786bd0f9227cc01087ff0c22201a016c0130022003c03387cf0fe6008c01787d7005a07f4048402d801e004c00886bd0f9214643cc85230fee143440782ef005a27cc36087b7005e1574283817905ee0c1400347d78022004c00786bd0f921b044ea87b680cf0044009800f0d7a1f2436087b700ce27523e7c0130022003c35e87c90f9e203c4c18067805a003c00880130d7a1f24033850d0a4614643fb87990ab61c3428184790cde10ca3e7c6c10d7a004c008800f0f921edc01980311272183c2de83690fc1008e007801100261af43e487ed101e00b401782fd01be0bbc35c87c513e6008436087b70fae008c07b87b30196135c15281050f9e14b4291852b0ea225043c08779102e06641cd834715161f9416e82c10402073a40bc16502ce1bd23e7c0130022003c35c87c50d7a1f244f98021005a00bc26b86c10f6e032c3eb87cf0046272c25986dd0db21fcc359834f0c36271416c89e70f411fb601687ed005d0bbe01680130022003c35c87c5005e1b1440782ef0fdb0bf407f8a010b9a12fc38642ef801e004c00886b90f8a00b4362880f067600bc0fe8091057715d407f870d045b170c264402d8026004400786b90f8a00bc01686c5101e0e341c7809114020fdc2b980658b9a0bcc264402d86c6004c008800f0d7a1f244f980210d821edc40b8a870fda0d1c0168a6b0f4100b603282bb005e00b4018822d05de089a15dc27f05752a1e01888170026004400789f30d821edc017802d070e203c003830503ee08a240bc3630026004400786bd0f9227cc01086c10f6e00bc3eb87cf00461f843f98387102e203a3f0c0130022003c35e87c913e6008436087b7068e0e7c14f85d50fc129c607b84e5132927ce2e7800f0022004c35e87c9006200cc2de860f100f1b6c007801100261af43e486c1067a1eda3f2c02f05ea0bf407b831e84cf09cc133839e805f00bc3f247e9879e18ca3efc0df03c60baa3eec5190db91f1e2518519096515f614f857c8e530d0c538469786860b54124c249073d14fe2ed85c6805f1ca40098011001e1f2434b87ed005e1fdc089c523139500be3ef880f0ac22b0c3ee802f150e1fa408986c7100e1c645008704805f1394017802d033a03d408d41138fd20af434b87ed001e004400981130f922b0c3ee853f068e1394017802d0f8d1f7e34b87ed001e004400981130f920d1c56187dd09ca1fa415e802f005a1b241b782e701be1f1e3e3811a8227044c40787df0a8a1a5c3f685930fd11f7e34b87ed0fd2044c407836f0d920af429f8ac30fba1f6627284c282272b0c3ee84e50ac21c4c3828709051a1f7c3ec811301ea2ab42d647d989ca1f64017802d0236131c0ce89488fbf0a3456187dd0fbe27ca1a2c34515692b4e32586f295971bd44c5874495871a5c3f687e9057a2abe198841c955b11cc0484a8b868e1072543c6970fda0d943f44a79857a1072537c1ff0b99299e32a8758905f1b241c082e702de1bd2152c34d0549) (ReplayFast.packedGroup 6 0x25842818b1f82aa02ea05bc0b702012c0e14581fe95e30a1411f4ae788ea0f242184a4d80c2109c03785350262141a4acc5e112b1285607e82fc8f6f075452645b78cf61c3205dc1790175099e1fb849515e1070e55381c307ee2be445f826711860d8c4a587b70c9217142db86c29093183c4d847b795f222fc13388c30d8a0d8c46086f50a8a252c32481c308ba213c3f1881b0f6e22ec302842d08ea22d42a48553116e130426584e109ca22cc44084a313621f7459d87c7019226cc128893500be194c50a47b795f21b0c57c88bf04ce230c1b1894b0c9622f40e185cf0f95070e57c88bf04ce230c1b18b1f0c1e2a9c460894b0c92070c58b8b3f050a22f430384a18c2222ea0e1c2671186212457c88bf0d8a0d8c55386f50a9222d42a2894b0c921b0c58f860f0af22b9c0bf817b0992142c28383c90896150c21984a102ba181c58187b7038616f42ea8002963f21244e88aa89093099c461836315f222fc42488b516822a9c46086c312961b64324850d163e05ec58b8855050a2ce43038b2f15d92d065538b4095df060c5774b418c1e212457c88bf04ce230c3628363109e206c460894b13161bd43248b2f117a184432988bb0c0e0a1458b81610e892cbe57c88bf04ce230c36283630dea15144a586490d86212445a88b715ce2cfc0bf8b2f09912cfe57c88bf04ce230c1b1894b0c921b0c42a8b3d8b9e171a597c08b02f6142c28383c9094214c42e784330b7a1f943034849916e2be445f8ae71166134c13388c30d8a0d8c42787e31036128c4c586f30dea154c59e884909ca220459f8aa711821f1c3ee89b316760324128893500be2cba59fc9b115512cf613388c315f222fc36283630dea154c4c58ae71166134c42787e31036099449a8aa91677128c28c87c70fba26cc36c82510292250259cc5b70b8d2c7e58f8506965f1ef432986570c3d2c7e57c88bf04ce230c3628363163d2bbe0bd850695cf2bbc58b818302fe2b9a577c28d0512266a424cb1715de2122586c5e114ad21260bf84c284cf099c2b9826703062c5c1428703161a22ec3068607089a21542e683c910912c36554826710a222bc1628af9117e1b1c59788b106c60cdc58483250be22c3435a477d8ebe1df2133caa704cd21461c7838d162d0f46162895084cf230442888bd04ce0e3c1c3838d162e22c458489830c22143445d893d0a3222d2133c8af07a20d8c133838b07122c5c57c88bf0d8e25b40f18a4484cf099c457434986920a741cf43d1851a099c1c58679162d099e57c88bf10a2230445886c7117a0d8c42787e303730cdc162898316120cfc4b68327064a11140a086110e9a099c0dc83d090a319944284b3387ee0192428c7050e3e22c438e88b710a22302598c5e70d4d2cbe1c58389162d2cb615983ba965703ec0424b258a1a1b62129c5c70c0e1a7c129885c963311b459342ed86f20b141764b158302060c17b4b0f84a60ada2cbc0610b2e068c40386a2961b128c2b588b49617199438b422983e208a2581c0fb026a02f257fc4e309812be635d8af895df158c2af8b1695c707f42e34a95858a22ba546c44b086528060bf839093f7142c2818155026d279e0348542817702ec09b49d980c21c2443e870493af018400a81ec91ef148c28c88f6939f273c285850302aa11442a149cf88da111c24f49c581ea130a017c0cb005d269633b87069343018400b8019002a1f224b2c415082e113c1f049558e3228ec03084e30ac2130c38284c110fb05fc4a448798516204243ac0ff09852046030881090e301842ba8a59002e00545598041007e0bf2436c2c510d900f6167803c800b080400240078dda001a436c6c9140100f6100803c800b1bb40024007859e001a434c02913cd065604b819490cb1b14378480b8d92202a266c4cd1529091e3348aee80bb091c02e485d85062b8a3f2c1c30fc9057e05d815e90b3018400b801500321fca3f6c061002a006400b87ec90ab01844d04811802e25923eac1c9079a16f23b8c37912d9020e289858480c301844ec8878810303dc18182f880ff1b142a68b2c80c321a40308865010201fc04185230d82275458b465b83860782319c01f07c1178e15e82e885bb0b7432d45a78cca2552186c649127506d62eb85c4828f153458c40a78d7e1adc05340a38a92164a04fc5e1134502760a383a08127147c28e894080c71d6419f87710585018603081b50146027c040807f0106128c4eb886109ca2bfa030c1b509ca018c436830d10b2178c43e81b513b221e4051809f013a020403f808300c21cb4397887510e2275c4fc85a7160621542a288610a3212cc05f80930245018e436830d10b2276443c85e310fa06d4051809f013a020403f808309960184396872f10ea21c44eb84d30b4e2c0c42e89f90a8a218442a85190946018c049c6c51022024c040807f0faa020c1888b17057a20bc36e82a509f21bc4319834f1519018e051809f013a048c09080bf097e018c25b486d93b221e429586d913b221e430d861710e221a44d2886c861b06d4272830c937314b436e49b38a560f4c258430d8bc621f418688750d8a028c04f89d713f6169a186c5e310fa0da42f1887d036a040c4d986c9061926ce04f81b509de178c43e89d701462c7c2d345e38bc606d2425c2971389178e27280a3013e275c2b085a689f7))) (q (ReplayFast.packedGroup 6 0x60c1fb80811186036447482bb04da1efa1aec30b107e046a15dc017050a29fc0e3426d86c61ab419882d712660c9a119c6c5029a13141f888f507ea130c0fe81fb1322003c3df817d121e02f426c80bf06b9053604086c51186036447486cb029a0fd425e8233057607f40fd89910f7e11dc13682f688ef1ab40bd8a8101790aee46184bd0d960be4136c31f09ca243c5798a9a84671b140a684bd0102230c06c88e90d5a25dc1858aaf1129053604086c511860364474814d01be03dc44a8233115a092649789188467132c362823311ea032c5a7423389961b14270802f121d0536362814d123107362e6824916b5053636284c90a8a132c04088c301b223a4422887b101a1ab449788ad029a2b7c27288f5121e1ca41a284cd0e9a1d543dd81cd124e173c3e58aa30b8a2484324823310f21722119c80d10f61d543dd8545108a1aac354856d1206143c4e5862304650736266829f091e107c34484a50b12148c310864d0c9e06343ac414d8d8a24bc264808101b21b2c0a68927063e073447a85d31346172423f8b1510f107b62ea85c8839b225447488ad063e0a7c0238763041905362e787cb0b9217140fb8879063e2c5206cc14d0d8a073406c414d81021b140f681fb03fa03640a687cb102203cc07f88950992003c2b6890f1206230c355850f151d07b606c814d0d8a07b413682bb16b219a42e642bb829a199c2e6426d8b9a199c334801683db03fc1c282fc829b1b141fb83f50256274c456814d05fa285407f81ed0f7e271c0e6c5cf123104ae1fb812a829b1b141f888f50102230c1fa83e5108a21ec40681e303fa07ec4c885c10b861efc07980a5112a137c023820b0576072c0e687250e5e0ffc200892d121e10f451c87e882570e141c189490fd9036606c812b07361b1413680f7112a053445681f7060a274c43e83bd8baa2462136c39b0d8a2d7c456814d112a0c1c17c826d14e9053604086c5118621ec40686ad0d56032c26b84b3096a10743748441029a093448c875112821e6c3bc83bd11ea2d3c4cc81630332148c51643bd92320fe41f885d307aa27bc1de87be82571b14422887b0102230c40686ad0d56029407e8b5f115a04ac44a80510196135c25984b506ba107437485b5088205341e6890f049a24643a6873b079e23d41f884e10ba61052095c0fd16be04ac05e801d00362b7c18380f3107e287c08c881d08ed0d76355835c81b31b1435580bf01b2243c267835d8966036e2918a9a81b31b1404086ad01b61c9c496835d01b203dc4fc435d91862d741ae889481b7036c00d80fd16ba2d7c06e806902ae056c09580a1076e0e1400a84630abe2d42095c1fd0706285206dc0d901b603dc56f84e5034a01ac0ae812b09852d7e182897696bb03f44fccadf060e27e44bb883e943f0be407e87be84db09b450f4b5b830611fc1468b59802a00643df424988fe060c146801681871d3406183cf0e75083e1248299041d2d4607e84c894b30e1442a82ff0706275c17c4a1f83f61efa040c6c101021b1448c49638ce619c44eb47b38d4a1a7412e82b685770834200829109061a92040c2bb0101129e3c0875085770e3c07f82bb05f908b62ba80ff04590c86332871f0e150c061808a1e81030204190838d16a215841cb84c908c70fd41fb801500850e5e0fd80170cf22912040c321071a2d4404086ff0e02129c3f6408196a226b4190838d06c602041cb896314b21c144a486790cca168c231801510b22c8c00b87b30126008252ccb51064226b41c680810a8a15cc2b58a5908c621643d9886116af143c1aa432196a20bf419081fd0ae62042190cb5105fa07f4190881096ab07f44c884c896a7260c1938adb8a1a2b6a5a8c0ef16a217341fb84bf1692275a5a8c0fd05e607f419d81ec969f011c0834a4d8bc2172a040c0f7010103be33c867b13ad0206077808106060be417b81fd03f60e3c020885507e70fcc2d1477d8e721c122d1ca59099103be18180ef05f20bdc040838f072f21541c683968357047c08c814f0356168c3824397932215cc2644081860629d404080f703fa07dc0fd826d0082034c56f80bd107e05ec08c881d072e11de0d0813884db1b140fe80f70d560fd426284c9099613940c1890f10aa207423b8903079a143c25842438aba29320d8c1b104da090c3be4b4d84fa0282533c65714cd13fe28c84fe86a30d4c1a8806e8efb07ac3be81ce96971c4c51d4b49871a16da049c29f1505018e36287570126018c5a3c6510aa22192031c37d00c5024e3ab833f0dea262c2a98759126a024c161423d847a005a57ac6c51296262c11a480b84a22bd2124c24d0491018616381e71015003e030800e83db01840f6452180c214824c8c06113212076030881c802f018400b401580c2005200cc061003129660308a588c6f018431b480f80c2203a403c061100d26ee03089ba8c8b018432247ff80c21ffa4dfc061137d1fee03087fa929f01844a7405180c20142029c06100a52526030894880df0184037463180c218c25a2cb45122e1adc48a4b458d7a1ae44944b2180c2006459047c580c21f142ba857300291f1603085750ae6005c52c87c4968716a42d6845105712d06130825f05c12cfe36381b986ca06e259dc4c1099213a40804b2380c20064591487d80c20be42e4887d0b8d2ce623c8b2f8a16) (q (ReplayFast.packedGroup 6 0x1e6e2ef8a6e8edb1bd448c46898eda0d7c34487a10f3615a428147a186be14223cdc019002a20841f047998ad200623bec7250d451a1605c86848edb0a2414684070b991d8e26988ee8e0701541f1801d1041101e20383c500a91c06308873c8dc320ec48b46c780261b2446946c5851a0a1430346ab800a22fa354c72f0d451a260c1817b0a091a160a881368c9b10342604621857e25fa2fcc3870ef9168e206840709811626291890486ef22dc46088bd0df222ea1bac6d90a462372191c44f07b50bbe22c860485db1b2417642cd86ea0ddc49a41dd83ba0c3c17042bb8316161c0b781088453005c5ac40818e5e2282009c0810d8e004a082c1d3045103ee24d898e81b30b3435a401380261b1446b80d90ae615d455940d9802603ec1fb8ab30d8a235c06c838b118a05ec466876305de260a06cc0d911a21b1446b858911aa0414386825b0cde232c37c88ce820b0c8c08288cb0fb20364468858911aa03ec1f888c709a6004c1fb8ab30d8a235c35586a91106233415d84b30f8e14344648a2114961924337841b119e18442fc45898d8a162446b4323802603ec1fb8ab30d8a235c0bf832311aa16265a58ae5020a232a191c01301f60fdc55980f502f20fc446384d30d560bbc46684b311060aee06582ba81f7130407d88cc85df143428c8507119103ee06c88d10d8a235c07d8ae511aa004c35486cb09920c8c0af85890716168c03b82ef0e15168e324866f119e18442a085f90a1a146420d8505119107b60f881ec8b130404077801b0a2b17142e685d503fd0c8e26580d911a21b1446b80130d56207c42987e701ea139427480ef1196231c2e285cd0a4617540ff81af0d8222bc25889b3158a28e415287e885df1c8427840fb81f6130446684c9020a232c27286c511ae04040af817f1696235419188c905de1c22191c8c50a32272c15d40fb81021b1436388d7020a232c2b08013003603ec26480ef0b9a17140ff85d5119904163638081020a231c19185e1134602043638105118e0fc400986c511ae19e4559857501f60c8c462895903e21f442d180f51106233436286c70102235c00983f10b46037c26786c1005e22ba07dc0fb09910c8e36380810d8a235c08288c701b223444628899053e233403b86490cde1a1446786110ec5041604086c7119a03644688579118a004c36288d70d9604141fb8ab30aea1af446a8739130e233c308893905750a7614f8688820b1364468848f118a207c42987e70a2a2acc0b085750992037c07a817902fe220c38681930c9219bc46783230d0e04142c58589053a0a5c0a5850d1282141c49a85471191145633c85730e1a280426441d983b20b82252c4c109860fdc07a89d680271b1c04080d911a21b1446b867b0e022884464801303ea188446387031196123c26c870d0a8a143c2c240138d8a1b1c04088d70cf61c0c4658013118a2b9446a87991199004e36380810e021b1446b867b0e0e1b1c04080d907361c0c36288d70d961ce400988cf0dc219ec30382830b8e17341f8876c80271b14363808111ae19ec380870d0a8a03644688899053e1c0c4658a211192099440f88530fce233403b88c7091e136434486130c2a129420f85890c9a145400947038d8e020438086c511ae19ec381479980ee231c04086c70d8a235c33d87011442232428980d911a21c342a2841e8e531b8430347038ac21c32380c6c50d8e020446b867b01b20d8c1448389118a1c0444c899b0e061ca43b1c6bd11a91ca6363808101b2234419b8a6a8e071b2c2f485c68e03020436386c511ae19ec14488cd0d5b17542e34127824e298a327c5610e0918861f88a4c81b31b1c04086c511ae0364462871f0cca1c1436380810d8a235c33280d9118a1c7c2ba8573156a2aca242c28903fd036604086c701b223321f9c5610b19036604085cf0f961b1436388d70cca171c03b88c7103e214c3f380d90a8a15842ba856b11961fb442a88c909b2099431088d50a26161c36c86dd031a094424240d981021b1c06c82bb8d8222ba06cc0810d8a1b1c46b86650b1a2354382871d15e6232a040c2bb01b202043638397872e15cc1f987010dfa21c4119c1fd05fa08cc25f81f887e70e5c2b9857507e616d6383838d0fd90fce1cb85730cf61c0c438439787e60e5c38286650b690fce00d8b5107e60e341c7846287e72d4438685c314290e5e1cb870d04920e5413684c8872f0e341c786ff072e118c3f6808907e6188e17985cc8b6b26a44c987090b6a0d8c1c6838f10a20e5c00a88590f4211a401046218cda1e622dac38d071e006215dc2bb01b114fe2b28862857707dc04882bb03ee0244119838d08c617341c6846304921c0c26444cd8552088a1f9c3f3003111de0fb8958877b199429f42bb872e0e3433d85cd05fa12fc2db426d87ea010a124c0ff01dd08ce04882fd142a03bc0e6caab007d053626b84d3110d02461c7809081b31b1406c88e9029a08cc07b80ff112a07340fe8991102213042b4855f0a8a240c5ab890e839b08cc36280fd01ee03fc0a680811186036447486cb039a09241fb83f513ae1efc17a831f077a171c3db891884931b1404088c301b223a40a68233039a1b1411980f701b2020436582f504920c7a0e6c0fd01fe09b40e684c084db0fdc1fa82bb0f7d08ce362814d098613141fa823305fa) (ReplayFast.packedGroup 6 0x172443c85c496e711e423a85c488fb171c23e85c896e323341b788de96df205c1d04b6d81960b6a5b5c06b00d2191a4a1c7fd106a21ac4a146438ff220c4433894288b311643214b69808600fc26443dd9182235415e83dd11812d9e07f89d696cb105c20a844f093d2d8e46e8889155e22da546c50b151a141a1f1c45707c52d8606980ed01790a5e1b5829707452d6e247884b0d0d2d3e0a98b5c965f10744454aff8d4a13ae275869e934b0e244d24a5f895a0b5a4d7c0c505ad125e24b89ae8a4b033429284b292eb03342594231802608c2161c33f058508ce1c6823292a3137c5a747c1802625d227fc4a309fd1ace33786b30f9e26a4382857510aa17343f682850c1a1b142268ae68d0b297c3e0403b88d600ea0d5c685035508c626f823090e3004c35a464d8026254201ec6ed007916661fa864c846719ec11945978ae621c2002c2cf000913462cc859685f7022417d435d86ba0472017c4d1005d29be2b58b2e94d30af44f549e180262782520c56716b51a2631e868893b30afc53749b98d9229a24c8c1fd132105462ab81508fef1c944dc43c7878e1fda396c18d0b0d1c663538a41093913be3df870c82a3138c2618aff0e32276206bc72d09de0c6436940b98172054406b4b5d88b2191a5acc407123111b6236844705712b6600a8ad895032a045ac8b1f8a062c7c2854adb87120e2c38147bf811a1efa4bfc8e3066222f2450c2bf11422b6c4bf4b5b8e422b5a5acc59d13292ce623e8b3896af10b440145f98bf21c3240cc42d10312cde0ba817f02412c8e18781d305c10bbe21382ee855f0abc1d8444988b2140a0aac42d0892055449e4449900e1122590c33716120c943078b3695c30d8c3854ad9802e00643d14a8b871a1c1a536cb0911bd29662c48798944b068c2d547a990b21b6a359c56b0e091376078803e868b1acc1a244cd916e137444041ef83de1332297c05f0f5214ba442c8851306224a06cca9701b21cea4f3c27b0d4505de0c181768b2f0ab43318596937318f41ab86ea88b70cc41cf4273857e22da04cc0890865025e04b8099074509a600a8b2284132b644a5826904e608221a5c53108b502761a5809d0db9196e1a789b8834f095432d417182e2053c0d349c1893613842d249b787d2010a475ca5905ed22a648d890714da1a0a3f9c93b11a11e9e296852b0e9905560aa850a85f702143f9808705fe0bea248c7490f4e1242429c45f08011ee60b787b88fc30cf415f83248f73059c084449187fe100421e84908edb2d644954703802a2c8222ac5311151112621686610c0909c6214801882a701b44f34067899e23aa02ac15300ce1154224827100aa00741e387028893174c0a9806708aa11241ed801d078a1c0e2858155017625ac09b464d898213944e045dd944a2b822dcc83f0fc1168e0a4874c8a0322ec4e588e0881b15043dc440b8086214a0a9c1530bba054c03384550ba20f8a120c48f11e5054e0a9856b00aa090420583c50b7224542a280131232283c3788649037d0a1e14382830b99102e03384550b9e17641f1415380aa019c280840d0481019e02a83c7078a019c20585050ba217740a98702881701541e38067048217442ee808b0e061422120c5690ada006210fc5231195019e0338055078e140a0a9ca8b12d5019e02a83c700ce16e435f856b0482142438185570bc21f6c48a40678ad601541e385090482151432685b900ce054c48c821f0026245210fc98f0de9054e00e89b7029e01a40a983c5043e17a42d18b5c843f155c398821e80cf193402a83c70482142400e8153136e053c2dc806700d20f142ed85570e6a2d5c047866908162d6a033c54516c2019c2ed89151232004c3b682ff00052d863978559076e0ab400c4b5d8e620edc4da8b4d969a17325adc6a304fa17325acc8d306de2392475c4d311d52d5e00c82b7162b11c423f86a2926719b438f893295db11ec23f85cc95cb07f417a4ab390b21b72508c6dd0db22844308898311c501562dc805495571b9c45842fb9022275c17d45a38aae168a54ac0071179128625088bc951706040bc8504843f019c10f83b694ff0c940b4812c84971a1c12586828fc30c6c08c415b82b61f821efc8e306ca23420a5c4b5029612c202ac3df00a9103630282870c15101e49d88cc847308e4303435f826a021202ac3e100aa0d7c203806b081a29fa540c5570a05282623c8a0894ff142405d84c494df0cf41954a63847a181a526c50302fa1422525c36511a928e615f8a9482fb05f434249f98cd20ab4354476d93f21db2516c90b09a2224250fc37911a927e61bc88cc931f0da446f497786d2239a4acc36911c124ce15686a2890315642404263850a09fc13148f58ad61302464c17f13ad231e4ea88be915314d403748a193aa226645e854111751df6046877c8c9b16e43264887851a1c12431c17f02f602f40424859867a0cdc45847999306237a3bec08f07311a26159877c8c9b1a241ef84070c9a060c3cc8289051a1732326c68908aa101c32683e290a700fc26346898b721a22428c0130d8e24aa355c92b0d5622a2410c0071181207657688c2889311241e383da901b24b449488ab1182004c00247db8026000a012c0250fb50eb615f83ac8fd323a44618895057e2a2a3dfc08f07211e8623189d70989102e205844f0939))))) (q (q (q (ReplayFast.packedGroup 6 0xe5448b88d50d820d945244137808a156c09b821284e3221c51d42138cf61c1209bc0450e3a1c843898137123a06e6494892311ca18445844155808a156c2838b8b0b3a130209bc0450ab62d2402287130e421c7409b415387be055209bc1370026022c04780450ab616dc2cc8363163e265426584e5004a05540a9886b119e06e44704155808a156c471831511a1054e3a088590d820cdc46f413791ce23541b2808b011e01142ad8599151a02de0928a490d82245a04cc66d1515011604c86b9013215ac09b866f0e0a1c6c5148b0b016e01140aa85bb1402141c26181530da2171a0a9c153169e057642e860682ab1ca42168a370892206209bc0990d7202642b5813702aa199405b857117190556386838f011a1e6c56b4137813201140aa81370e361bfc12487ec826f01142b589a70032005c00a8a8d13f6005409b843282ab01142b5870d0cf22b6205bc0990ad61c3c50287090cde241c05b80990ad61c3c4d38045081a2b6205bc0990ad62814337870f0e12241c4a740998ad605540ae8045013202dc381821312c205fc51440b78cea02da109c15d0132242c0aa89290a4615ac51483f715b6260c472415d82ba0a8453784230ad6023404c891d02aa24a4485821304e10a861fb815c84271b3437c892282bb15ac02280990e06241c48e890b02aa24a429185ed0d9a1504491415581321e9a048c22d012102662b5815d04262ce451080990bf20e1c0aa8249811a0fdc138842314dd02662b5815d1672084c04c80b7930224f45c8813305dd02662b5824912c2037c109809902ba2ce438284ef0e3e28841b186c106ee22844f088d4813315ac0ae8b390e0a13bc38f8213013210b449e815316ba181204cc15d0ad62ce438284ef0e3e09245378429084613044b080df14420e9c1d483630426023404c84e91676057c05b801b0a0e14340a982a105c2276c0f042a180262e5204cc4c112c213c407885cd013217140f885e884930fdc0ae42418b9e1712109c15d06760fdc33c89610c4615ac0ae856f0e2a13ba0d7c3cd097106ae26b84cf111105760d5856b008a23d40d78a290cde1ca41b1838b02fe05d40bd8b5115d2130c285850709e2109c286854302ba084c36088df1306245a109c8570b72078c1de420581ea216a0d7c56b008a06ac47a8a290d661b8c57741ab8ad6011447a89070e9e28842f681ab05c6092411689ad12de0e5a0d5c56b008a23d4483874f0bda0c844e78a21048206ac537896b0982282407a8179163e13c4283801f0ba6054c22c85c90826084c2de41ab848215ac0d5804511ea241c3a785ed07360c84510864907ca0fd41f886c1151a28e41bb813504da06bc38082a1040a2bcc49242a195e6247a102c6f9002621dc404884111aa23cc24786830c26185455b868707f6100451783cf0542081435747018e022432120c56b008a23d4483874f0bda0c84510864904820fc44b581790a0e1434523424192261b8448288a90d061be4120490782fe05ec5c589608e9f15ac02288f514421d3c124822d12c20e5450a826c8e9f15ac38487150e9e2a3409286bf0d7a237c45c83ad06ca23323a7c0450ad61c2447a83f512d605e43a748f5802a2dda3d3c6d516891a3e216894d16ae1a3c19fc85d0b8d0b0e19f87a70585215e0098a3913ba2dfc1728523130623120e2c1c503fd1ca6514866f071e1fb2177c2ef0a851c0648388b70e0224221b0c01906c11c5e096832a8d9b199438f87048bdb1c3438486650e710a260fb86ac808b15ac02285b70cf60a1438b8a050e0a0a245c986c50c1a17443688b4f089a191c261850700d202ea144c0450ad6022c33d85b705122e5c382808f163e1b34261457d803a215a18ac2c5053b0cdc5a940458ad6011414e866d14420a244cb8b3d14b2245a14ec56b171e01162b5858d008a19dc2db8705050a1ca20d5c4cb00ce23d426183e9163d0116045808f0ad616dc33d8ac306c60e341448b97163e2a344b084c307ca0fc426584f10d7a244c482891111be04945cd88ed091e0a74200857d008a228c18a81aa853b237c092848f0802233402282c503560cb418a85ed05392e6e46f83ad1171215e1f48b3a812f025c425885712812e661998940972f00742e683c913f510362e8887886c3005400b840c84c3177c5c2415987660ee41a8826102b20d82559c52315652e1e2f08b86972b28e417388d513aa22ba5c9c08b011e2dec5144b8b9716142a5c8c08d085a27ea109c21303fd076e0ed8224971711d41e48a8c948f1b8436c8916884b0c5c523413780d61094042813696a32884382838b0e7129265c588c0910b2214559890d11ce292446042718ad6023c1fb84ef16a209c25c7c67b0b6e1c141c48738971b1b84536891697170eb447349fd833627f25c4c1f50d590a764768905053a228a58fcb1f08662a3403580ba970f07d42e54ad78e1a05ec546850b079217123cdc08b0e1a05ec546850b003e0f243cd44ef8cf213ba138c9fb04e22df404c456f8ade269a2b8c71b0ae22b5a5c2c67315d52066338881897072dcc1e48878970319cc30649c7938e005a23dc47b08fe1712140c28104fa171a55dcabb12312dfe46589f3116d2df623c847513e12dee43c88551292171a33ec28d0cf92de602080430b912dde00c801716d12dd645c82bd1199012e025890e90f3) (q (ReplayFast.packedGroup 6 0x53444884d511e1021e2a4884680831afc0ee8521061e021c05f80d3008204dc04281f103a6071c12b86030c02171c5ae8a4d07ee08f410884cb0231085625188f8842303d40cd84c30242060c1108222826f0fd40204119922e1f1c47c4041810e034c02786bf03ba14841f181190ce217340f8842b0081046635f830f023217142e685df03ea085c10c8453002a2cdc0cd838b077613943984119810e013c35f81dd0a420f8c2ff860101a60b7c1e5808503e2071a043c30f05c2021c0cd8119042a19c433980148233021c0cd81a5061e1afc0ee8155089a2d041fb8b23061e005422c8673055207d413083b30e62011409c826d026e02f2043c30f0d7e07740aa844d05c214845a0804f07c6021c10e82110436172408c84bd0245021e1878b230762021c1a984590ce209da10ac5c5042a173222ccaf1170200521a9c17b16c1021e591808683bb01ac034835301aa0774323422387620454111445383ea085c4fe8014889f132445384c2867f060c50542b18c96248a121c5db056a0892043c243010b0214043408990a2283c48c40878112021c00a424384da0f2a0aec15d121e090c3078627125a0ddc36c42438cba176c121869d02ba18145748b188487176c32e82430c4e181c1ec82b100da2172158c5db0486189c32e86070c0a0f645b9833f02ba01bc15886a115d22c9a19fc06910b9090e496815d0e6a090c30785db121e197412383d90b8a07c451589030d1e243c5158903002a09b459284aa8487176c15a824302ba197435085c508de2ba424e42438cba01b431486a1088e090a0aec92b02ba004c22485db0e5e0f640f1829d11ad090e227860882bb19742ed85c70892090c15a82b10cba0cfc313815c867f0a4446b88e914aa24b2121c5db0cba1a7c22986a5092a091c00a833f0c561974306824315450cfe2ed865d0d3e18ac19f424384862b9a227c85d07b111260fb85db07b1109615e86e8882b146447f440d8cd2199c00a440b801e13221fdc72115790fbe2b9857507e22e1c00a4303860629d21f5c66515d10ef638e85610e15081e10389b8875321743064361808a0d84303860515e201b45734361808a18b43178ae704ef2bc43064271806e00e42f1881e84d31bc413b86f484530c5c4c24043871e005200cca5716c9005e2b08270802b2b6400b8019002a008435e87c8804300641348229002a005c02183a90042011443088110fae14641b043a984d208a433287ec84d30fac13442fb8c2e1b62134c3bd0e060f7c13480130032005c00a83a906c600f41bc8b1705f61f421d4c3bd07521c0a1f5c3bd0e06004c37386490fd90f7e00b8019002a010c40885c90baa1e8a1e6c2b50bce19021dec3cd0d9e0ef21e6c0170f410ef600b8019002a010c40885c88753004c00c8017002a1bd42a28b68874f13844c643778a4624b218ac9dd058a2352078caff062a1eca01fc0f501e2271c01f433b84920a0433484ea866f12fc0c08878866b130423d887903021312168cb030b91073649783f503ee175423e8289142a2de41ca87b716cd033e42f804510f502ae25187dd0db212c4128814908861d343a3805f0eca1e743de80ab066e033c1688335039a1ad219bc00b07a902ae25184b108860f3c30f8335019e02ac05486b50bde13fa19ac4b108862b140dc873a862b127403682b685df246402288f885830cd45cc42af918a0cdc46a42a18a32239a14ec5dd12d90926140899e8457158c27184c283df1f6c49541d991ee2404287890c839b16c430f41b98582187c0b2c5b30d69058e55d8b58820b2dcc21940ed935624bc1c28948809f13a40768317009e047c21280d30336058c0b28105098e0fa4205416582c603b43e64163809e2c3407684250336013c18b811f01a604144db80ed098904160e981ef002d03b62748317009e17840b180ed13ae0fbc20b8473134503b62f08317009e041427480ed02fe066c042875b07d6035420b8415089e0d44157806e82c707d4154822a82ab0d440ec806e82a311cc23f85ac826f03c40e64135898603d447a40b782ca058c1734045808a0544022855b026a02dc33a842d03721c1205bc135008a156c4c38045026a156c09b80b711a602dc02287130e42239449482c506ca055205bc0450ab604d405b8986842718ac415869e816f04d405b842d037301142ad8a80816f011409a855b016e04de514838d0e5102de09a80450e42156c51483630cde02dc09b88c5164228e40bcc6c1119904de0228721016e156c51483630cde04dc0bc860f0c0e237c11787e10d82070a0bcc7a90d82237a09bc2c5016e01142ad8a2906c619bc59040b7808a156c51483630e261c8400988d511ce0b144f580df132a167405b8506826b04d40bc856e826b04d409b80450ab61c0c0bc8907147505e609a891d008a1c743908713037104d6022855b026a05e459c870482f304d409b80450ab628ec48388f482ab01142ad829c82a7185c30c8750826b084c09b80450e3a1c840aa81531236238443587fd008a156c12488f5167e241c0bc8135119e25841ca826c82a7084c09b8155008a1c8438e86d50ab6092447a890702f204d44b0826d072a054c30886db171a1b0442c4213826e01142ad821314761c144838b3911e9084e02287130e42239c09b855b02aa092409289a1120e05e409a896104da) (ReplayFast.packedGroup 6 0x241407882310e6908ae07f84c3099605841718579153e08ac445891500262544075876b0f8e262c37a87af0aa906d620585c68317041c0958363081609940fe838d1232171c0c3c83b030e175c48a418791be102c009809d08f2262c36b844516de13aa083c40b030e241408384c9037e157c2b18020820f20ec205818b114606bc0c38905036a24544f884731116137c08388df008e037c07f80fd021217340df81e300420834133839d08521f7447c429193e209dc07e8354830f061c48a82318d762bcc45c4187820e20ec205818b030e246402288f90a261e620c5c5db03ee172a0c3c1af09b2004c08388df0816228c0c384c9037e151428a8a1704d229f437a88f906e6144c56084ea830f037c07b8a891115041e20589f1035e20ec11880df01fe03dc07e888b04ee16fc2e681bf0bae228c0f182f105e6008448a804708ba004c26f820d020e0424148818702860ee41d8872f0e3e0cbc48289190dba062c222857f057709a42754231881620ec30784c9098a11f4482823106c60e0c1c384710ad2246447c87c1122a175c395869c8463183c41d840b0992131423e8905099615140df851511f20aec00a8575123205840d78b5f01e60bdc451888b061224540098865142e08c4488826909cd0aee307883b08161324262847d120a06fc28a88f90a26132c2a281af08ba15cc48c8b5f05ee228c1848307122a222c0098047142e244413482bb09cf1444240447d8ac6157c2c889f90029102e41d840d01fe139c4828563099220ec33289190816245420680ff0c9211f2273c83b0cca24642058915081a03fc3248a0311f225ac23ec5c313ca252a205c83b081a03fc1d5c6bb117208ac579890486ab172c0fe840a835f06bc476433f873e0a4c27541af907617641f889ef035e03fc29d41af8daa183c41d833f08ee17641f88adf00a2222c26484c50a8a132c27084e7120a2454291835511be25c42c288b90906032c0d7433f8bb20fc44f7833f081a172c0fe82f310aa289c5aa840b08fa124c2b9873507561a8228ac56d0ad20052018c72f081a00c429041819076183c397854307ee148428a840709de0602203c6d51076156c48c83f111da15e4261822b09962454203812b12e21b0a2adc38b0641101e466801302c2244430c88670ff220c420382c506f21a04423846b146a0d043d845438c1e20ec28a84c9030203fc4f7853b881a09dc07e45158e5e157c2b18520830320ec30785150e5e06042af85208a2b20ec307872f0a2a199c0184515919a20ec30785150a43103401082ad0d3d145606f883b02fe0c8427fc9b9123113be1fa83f701fe271c07e42158026244430c88670ff220c447c82150a32030c0b2c2c702c900461858010838f131426080f5038d00fe1fa83f7007d13ae48884818c32190a22ac72f092a12042ac887f084611521a5c72f069621fc22ac06f08aa06aa271c4ed150d0e0e1c183850029131e3978351076a0ecc0d182b300dd12f6108870a895715cc190449d8e3e199434e84710d9911f62ec84930d3911e65088b3d0f310bd643e82f488e71394498446f857a20ba1a7c2bd069e1e5c36e43d98cba0f64109885c88b3004c40a44578aa60dcc37a4347868e1f72044c9a307e2022449b445383ee274c182887c839b0d8c0e6436d86da06241d143df88d609ac3ac43cd856a126c2f383cd0d4e189c31a863d0ffe19140d581a308fe05dc1db828d07bd10ae2b180f5074d0dc632983710de5104e2a788170b0d03b62ea80ec815702ac3e343a9921a123c492403b956e00ea14ec2e3053909ce1398b62872f0b8c1cb437589a60dd20a6c66f029904be0228b06810b04bc04240fd81fa0212068c0d10109034e0698084814b0294042420b9156082c47942a18542236a175c01305d50dde287872c86eb128c56e436f8946145c21e84b084fb09f4457435786c60ed21a9cb0906e90cde1bb890e81db03b40e6413382660212191c6bf11790b4e26784b2829b200c0a641ed83da1452168c927050f0a1c54a428b82560e142e481c705e62d52143c91300261ae4491427f83062dea13ec8b106de230a13bc3f50b8909b6364800684c32a3c445417582ea2d0a12fc6750cee005212bc53b0ff502f605e8084847b1c1c0c1870484330a2c13e869e811311fc044409981320862111c013000d08864078357165908664c98a410431087616885c484371c9c37542198aca00520d7c1af0825085e20283228423159410840a1876a0eec13f80a08423159c00a41ff8cc2198c00a41f58c0e11e430541dd8ce22912064c5750029030e25184d50f8e12c44d980c9018506ae3978a24826f0fd4080c4c10abe022626283370981003e00d8119026e132c26284c10a8a06042ab855f0ac2003c00a8101038e06fc2ec86490ce619f457282ff011224ac37b88e48113135c4328894803706ac516400f823207d42f084cb026e131407e84c103020774007801b003a15140ff82870112258c30341ff802a07fc57641f5899604dc19a41dd8bb2071a00ec5d3038d003e2658137098a13040c08119001e01440e385d3003a115c511401d803a06041f086bf082218fc238896305a5074e12f81e0838f11ec43c400f80361afc00786c10c7d003e2658137098a13040c089630b8a17342f081f5001e210a0a6c66f07521f5a09bc3f10233))) (q (ReplayFast.packedGroup 6 0x21643ee4061910222bc4588897021222f403080a3116e0d9404940a383862d2a030c8b115f222fc08488bd112e038c0098881115e213c40d88c304fa06bc03080a30c92194c32888b70dea115c2a2807d0f06042c4598047052a083c0e8410b87e20e9c3ef85cc82132be445f8109118606bc45780130c9222e459e81e30539028e05188b0821316343328711135225ec2ba8855167a22e2071caf9117e225c45788b1116a011446181af0c9209f40098881109e1f8c40d80610276042445b84cd01262a0c45e829915d2038c4594109932a037c51c82e681c7011c0c98a830212042c1d081470526038c0728149159d04ee44b8af9117e22c445a8045118622bc0d7864904fa2204427881b099604ec2f581b51166011c101820d03262a0c08481470526039411a420d916a22fc02288c3002622bc427881b1472136c51a88250f69080e45888b5008a230c009884f10360a7c04986510ca60db43a284da836b2ba427088bd012622da09dc4cb117e22d402288c30026225c42787e3103622ec32b8655036a22cc02386f5041e1ee453387490e8a1e7c0c9813b02160e8424485a2836b011445f801309c2000a0d7c6ed04fa252a09fc8cd04da04fa0bac08d02e9062e14688c8830f14fc11e85b483030e341c7816f8cf200520a2cae30979050e446895d1175030e28c80c2827f2be43614107870629d2055c519015503c61b98a308193158c43a403386e62dba018c573019100b639782b509362cc2010c033119a20ec018883b004224542eb8033119a00b448c86c906f21aec45c85c703c627ca016c021122a00b41188904805b00844aa8914804300840168919008a23e4041c5190f3101561088704805b008446f803316e20274010803316e2004c078898b005a01c403984ea805b00840198b7111be0154405802c80ab00840198b711296192441d8ae909a623b2016c033119a06d401988cd0042237c2c9854500262dc44c58055120a1fe4078883b0cfe13ac40b816f105e0e8c17582c9058e00b452888ec805b00e4009874d12821d7c39d87a503d600b41018401077e100a02ac0210af21e6402a851305dd008601988cd004220ec018c665061a2462010c0210062060448240318062008441d860f020e020c48c80450e3e156c47c869d0a8a144c2418584810715e402a4031804220ec307808300622462083c83b09b22ba447640838e3e1274290403180662334307883b004200c44828083010e23e2041c60f1076008401880451232015601988cd058a0de44828459020d00864888033119a04fc0228919036a03c4010816100aa13ac32a8b5880ab011448c801306f20b141a086808043050c2a28033119a20ec041813f008a24640da860f00aa03c4206802108ba061c0d784eb0a5224120a1c033119a04fc0228847123104fe0a1883b010604fc00a8145123215d419041458316020c09f801502c223e40a1883b0bb6228c2ec88ed006623340788545064224642a48551120a1cbc0cf81b509d60d3c28f88b90dba0cbc0a28149076e0ed434d83110b5a222c2658998836b0b1422c413f91f2050c41d813f120a06d42a28549064224620dac13f120a20ec2ec88ed09b211740a180130066233450b81b5095624620dac0f1137a0aea09fc83b0cce117447c81430bb223b4041801300662334078872f097a24640da82690dea0e04275851f0dba04fc27e841b04cd06d641d8495011a00cc46685450b32099c21a844b0b4a139410a888a835f125422a84750695061e01988cd1076183c2a989bd11f224141fb8454828720ec2ed88a3010600cc48888cd058a0d8c00980f102862464022838b11f2008422e818702520b9c193832d02de1b5c2f984fc830f219c3fc88310c320b140098a8512da07a40f38481024e0d041934143858a0d8c00986ed07320584340898b08b20d0424040839076004c01988cd01e219fc132808306c60e2448c898b058a20bc275805706821a040a141078026262c37a80f10a9e061a041c265107600cc078860f010624640d78545036a23e410689050a9e041a106c08b011e27e424c8599163e10cc261859b0a0506d60d780831232099407885510aa613ac28f857a835f020c48c818b8066211c4664083907619a42ec88ed0c1e0114190893311f2151424183bd120a13640414107820e061e29484ea828720d457a41078a9a219432a891081e3185c4884033881603c401989190e1a0b8c11985968067041c078814301fe0bf40fb88a30b82061c1f2840b035e0eac07f82fd03c620ec3078915002600cc4458303007a22e2019c4df008e083401984008287061c078810707ee0f940d7883b1322005417e826501be13bc07b85d70bb6222c48a88a309be011c0098951080204240b6843f08c2050a0c3c0f1020e0fdc1f281af1076061c4c8801505fa099406f84ef01ee175c2ed888b122a228c26f804700262544200898b0dea042421f87b90287050c275418781fe0eac48a8013020e03c407f82fd03ee228c37a854513160584376818712e2101c001418791be1e6404e86d7088a0cfa078c10707ee102c41d83630256237c0c58021071e246407885db0b82228c0c3829308f21b5c1cf40f1820e04ac36a83f7031600841c7891902f6060c07f836307ea102c0d783f9107606d40fb81fb1146029405e80bf0456) (q (ReplayFast.packedGroup 6 0x1d6360883080e71c1c38286c5006101c606b8af880b700c4252402d805a0f3431d87fa80b3032c26a899880af015c4278ad5019e21da02bc05900b601c4039807500ae1b0432140a980421b62051c625149d026632e862704a5023607f896280f72c1c0ae405d833e16840ff86a8807b2adc06b807b007a24ac009808d067a0afc16b8953115a072c539884500520174067873d0dba111451e80c50131023603d80d7007a24ac100865b016500f601e80d700f21cf419e86dd088a254c127802900ba033c15f883d11ca0da43f08621036605043aa874d0f76028c09680d7015a023406b805d124601ec206885101520a444c885c6811b035c19e82bf0eee035c056808d00ba254c06b807b00f21cf419e86dd088a23941b487e1049e033c014862102821d543dd80a3036620f405f812f0192214205fc07b00f206740458a13072605fc19e82bf05ae02fc27283a706b9028e12785f10c3d01e606b805d007a248c41e80a312a600a403d80cf067a1cf436e824f088a01e409387e10366245451e85f1025e21442e7828b14ed04be4a980290e7a0cf436e8445049e033c3a682bf025b2a5c35a4127814600f406b837911a60c1c1bc8a908147028c01ec33d0dba00f403c80b380260afc067895300520cf436e873d088a04bc52f86b4807b254c39e824f067a1b7422280130052017406782bf05ae01e451e84ad007902a606b85cf1229028e06b833d057e1dda04cc0270a5612b40dc8750807b1cf406b82bf0d6a00f42f887e080bb0cf406b807b0dba14343a080cf057e2c740548805125623fc57982c312161d8402e86c70aae29c42838891024a049c5b6405d819e035c054880500f619fc16187610ede196c4958b1d067a1b7439e82bf000a028c16d84ad018a026435a805d064d02a658e80a8814700a439e833d0dba11141528741019e0afc3a38755025e1dd43c187930d6a073c09380b3014502a64a9802900260cf43a080cf057e0b0c3b78761024e026416b40a3836629fa04cc65b067a1b7439e82bf095a031435a812d02d2026202ec37b06fa017438b40998fc2188409f805c80f7033c19e86d5057e011404c80a30e7a1b74222895b12a60b5c03c824f0e8e1d543ba8793054205143a08127015201ec3ee812c80f701ec1b382370fc105163ee88fc824f0cf415f832713b209bc11b40a3842a035c051872104b6015433c8ada82131c8433780548147085439081270422261c19e80a3008a0422093c33d01460114093810982121b72093c389042a1c843e740a3808a026419e874111fa20e4400801312a6033c19e873d0dba147c093815281330114067833d057e19fc39e86dd088a028c04c8619028a004c4ad82d700f2054c02f87bd036e080c3ee882884070afc25680c50373270c35a41b78c32111425681b8824f1114067833d057e049c11586b4828b0cf436e804501ae1052051c33d0dba011406b8415041e080c19e86dd0e7a111410a871d0cfe033c15f801313be1ad44ad82d700f2028c0db8751147a17ac2d885f100420c94195836306ca02a43a1881f0cca173c0a2420f84060cf436e873d088a183c10a871d008a035c06782bf11ca1fac41188db00261ad4332812711c2181c117820f15c20c92107c2bf042a1c7439e820301ae239400986650d6a08441078706824f16cc30c8126841f183c1b187e10d8a17c44704203867a1b7415f8a5e80ab1c1c1c4805481f7197c3034099842a1c7433f804501ae033c19e820f0132042448e88fb0ffa233c36f84a3156e29e44a9888d049e069451e8203087612c427c87630a8a03ea10ac0450429049e54285f1024d08ae27b84a903662762093c127065504be12784a70f0d035e11580d7025d051e23d827e827f01ec09640d781ae2bcc57e40d7828e08ac35c833d0daa0afc16780d70bae177c20e888b14e204fa06bc6b9067a0afc06b8b2e828f051c57d422b963a1ae447c42158daa07644ea4147842a19fc4e583690c42050449c8445057e2cd4067895b0eaa1eec30f85eb028d08564e583690c42050449c84450fc20afc59a80cf067a0b5c01387550f06281c0d981cf06d20b3c1008469050d083e52081ff134a0152106c5db095d033e4ea80cf10de21ca067c33d057e297c06782bf067a14644d78013057e1ad439e807300e2015c10687730f1e04b402e89d8841b004c15f86b500b20cf43c08787140d033e28c80cf0e7a004c365807300e2015c19e82bf007a0b5c3f08621018a12b409686b50eea1e4402e42038886110436f41ef960e07ba0fec4870a8e16120dac4e90113174c04441af878210820c9c337123224b436080f882871e3449688e9066e260a085c54b06ed032607b82fd03fa005427280c88213146447d40f993aa230a071c1930212042c18c86b9062610e407c80e311f21adc48b8143027624120c9c6b912aa2aea085c10b02121ae432480f912321c6c36985c5097626fa084c6b90d6e06bc0228955032610e40848904835f03e4583419381f224844aa86bb03261adc48f4193808a28cc28040f9835e064c07c41af8c961adc48f81938dda1aec40e873d028f1ae4010410b8d6e174448b810b12aa174437089d1120904ee28985408217174455d41098212245c28988f88213150448b40e3808a2462051c34d1592122a049c5451451018607180611182) (ReplayFast.packedGroup 6 0x17a20ecc227062e014a07dc0ff0ecd01ce05185cf07b1017e4608513116d0116022825310b2257c10a88b68047017c01180fb00e6245c022826281f709bc46f80738046197c3128605083603ec039871104da0a0c142870d0a8a011412981d914a50a0e32f862501f6181402280310fca0a0c1e385cf0b790a0e32f870d0c4a181413784750f7e03dc264426d8cbe09b438683630c4a01cc388826f008a1b040ec888484db197c07d803105062cf207dc62501f507de0658074815f02bc3e141c184da07da038c6b700e22a720d4c04504a5010e0e0804282e705cc0d4428f82a60e9414b834303650a36583892a805f040c01780df089d01f6009898b058a01f4004810c84db2b0c01841f78e2a2b0c13641dd83ee07741c189d2850f181458c86a084ff0fc443642718c322b1a137c71f0d9a00c43368ab484db1c241c589a7002909a636080a884c707644c1425d8d3e1654350425b802627da12cc68b0d1a1cbc31d87ff0ff614f40d183b70b560a340c1847f0029094e12988f884ab1cbc51f820e84a717d4129803d1169079e39781e70dd606ac3ff416f8e4e1bac2d581a30c61015639083fb148205bc02a41698eae05a2129c6c111f1093e2e9866f0d5a17140f88360848b197435042378a26107a02fc71100bd043e50b810e80bf189c32f8072801719942e78a7a8003002c000805e82d302c40b44235904a068204ac2bd012908ce18b8a4284630bfc24c84950706131a116c49b150e079e344880e838b1dc40f3807c835b149c17d41578c0e2c3c35140918056009c25b405f80be0f52021c09100861c32048c6790cf6024400a40439666010a0a7c157035904b6096806c81a70a0c0e240cd818a0334069411b8236053c05e422b8ca2033a10dc37f13d9051e4c381470f9d084638a8ac313521f1456d8708841f1fec10d42058c761baa02fc05f0f39080e338860c80870e3402141e18f961034571801483af136c46141c1846600c20dbca6b1145038e07181b68373192414441b785622472069c0d300d906ce058806c80af015c51e40ab80ae296a01ac03500ae02aa0d0c03500ae2b2a0cec057006a0f7a0cac057058105fe02b80351621030e01a8057018505e602b803505b9025e01a809682d3015c161415d806a015c5ad400d806a00320a9c03500ae212a06cc03501b1051602b852e8283015c01a8744827f015c01a84908273015c01a8af4825f015c01a82cc825b00d402b8a6680c7015c01a8062824f015c39b412380ae2a82090c0570a7100ee02b80350075047601a80571599045601a805710d1044601a8194821f00d4342410d806a015c52e40d7806a1cfa06ac0350e85034e01a873a819f00d402b8934819300d402b858e8163015c01a8758815f00d402b8748814300d402b875280bf015c02f408980ae1d4203cc057128101b602b874c803313a400c83f1009e1584260404f803213a42158179009e0e9c06f808909fd013e1f8801d10da246200cc4e90d7e01e400c8089065e076436e891680330fc418880b105c2006403686bf09d2013c36580c90982131408780cf015e1b044b285d901421cc437e81f90061033e1eb8411088e0f2a058c01900da013c05881b503c102c60e089cd05be01e42748311019e02c43e984bf01de1732067c19b01ea0472058caed0aed006603c84e9016200641f889cd01a6066c2bb80cf14ad034e1f884e9098a27341f8807901620064274804f062203d42bb8a5708e2043c20782e101ae0c4417082590efa0ec200cc4e90622034c2b980310aea0e2406a81a100de0a9c1d9871f093e00641f484bf0272043408a84190d820f82086c2e103ae02f200cc4e9098a044400c40d580620e242b984e9009e0c441da83b10e3e0a9c24f806f01aa047417084bf081e035e360863303c1034e274804f06221304102857d09860fb400a86c1132e0e241f0849f083204441d882a7136a1c32058c1790162068403780d3139a0684037831100620a9c1c483b30dfa0fc4153831109d2004c06484c504aa037c14781e313c5034e0cd80790d7e13a418880130d9617640c98731139a15142bb86f507da0d8c06482590765032606482e081631afc27483110d9602c41f483ed081202bc090812301ea035400a806f054e075c1d883bb04c60e24348873081631afc274804f09820c442a280b100620e241da83b101a61bf41538b4c8163004c05880d306c61bd40c940d3876a1a641d840b180261b2c0c9873106ae1bd203cc4e900f224da057c0d309ba047203ec057006a004c162893b108e0de44dc8459105e11ac52e807d016202bc3c986b5143a0cb41228b00819f044426240c9821a131203cc5450d7e05e40228847032501d6251850f05a5016e1dd825d014100e62af8563002900de0d284e2806b00e440f8075103620c401a8813006e208c35e884102260d1c4168a71105100de02d884500f21af44204035965220f401a803709ae223a01cc03900b6211401b82ec817f0fc403b85d30cf21724116887880b7016c03a881a80b7016c594883d00260b3c1cb827080b7016c41680451052143c594883d00ea206c251801313fe204c008827080b7016c2ea883080b701d440d856114a2209c02d80bf1025016e272805b0cf62baa05fcb29107a134c01a8037111d02ce2b08a50815b17841f884e9038d)))) (q (q (ReplayFast.packedGroup 6 0x1c40b586bf11be004c25189111172263c3738331057e17ec2fb832482d71c8c35f830b031e0c3c1148a9f063e08dc0b884c904a603fc13241298d7a098c03881290d7e189c2f582c90cba181c2ee822f0d7a246446f8a390cfe0c9419682f3019a262c198816b01421164457416788b204e2094c5dd059201c43c686bd02ce233433f82f30c922ba446f82f31316115c1e886b108b225a409c85f711da0dd409441678e461afc185830f04520c7c0c7823702ce13020c7c35b0409059e26484e502bd038e28b802680770cc401d40718d7a01c4071808d031e01c4167828d05921bcc164864902ce1afc160418f80e2038c046818f118a23a413f8070831f01c4071808d031d052e18784c0811b052c0ca808c831f063c03880e30026235c4fa8a0d01be078c1d3899b032b19cc01c408d829602341d3414b87e206fc0a5418f80e2004c53089f6831306ec0f540e380e2025c14682a501c6298437b4097812e24620b3c3f1170e052e01c8a5081ef192c5824097802629840c740718d7a098c35e8919157e0da435e8b05002601c422b830f06160c7c09283ad0d7e22e2038c097045623b43fc86530ca2004c0a5816706ea06540db807101ee222a0a5c22b0ff2194c3288013119a059c03e83750295059e2bc814113ed02be3188342812f025c2f581890026262c3738af7015e02840b383a10d7e25fa057c0130dce09ac22d8322814302bc32c40978af2092c150892111c223bc48d82eb12b2004c57b86f306e2262c48880970372229414f8a6b0746226c1998817128602841e9833b0ef622740cb40978542004c4c588e106e21bcc3fe88cf058a20bc067809700fa0f4c0a5c19500e1025e009898b06e2068406784a306ea052c04b424b8d7a244c13180131232263c5694229861e0c2c19342038e22163433285db135200c41f782ab15fd07e60fc88dc822322cc26f8880815704440558a35049507e61b4890e83130da44934071873e0e840c4807083372df4101404b80961b9a0c7c9f715721bc2038c18f02a501461f884e10cd2176424d8277170e07e420b807100a1060e34a8691076505ee0cd82b50d4e1c641148451030605ec16e4225859a18120f8c4e5026907560ea81f1044908ae329822a865319c419443438c0a08840374135807204d21a0c72706161baa119c2b50ffe1c94119433f86060c9a19ec5d507ee071a119c35904650ca6181860486230c0c1888326826f139409b430984420c9a17ec725056a2ab431d87ff0ff608ca174c50d11b20c2a165cae516ce0bda132c015081a06fa06cc2cb01b107862e781e084bf0c24186806e84a7125418885aa849f126c37242438996271408c423787920f9a10ec26f059107ce0f9820b96261e9c01e897283e71b0413141ed93960a920ecc21d10f203fc176410583e60c7c2258104838707b44dd831903c106be15a81d90485043e2a4810e83230c6417e8014831b1c94106417d864e05f41294129864a0cb40ca8128828f0cbc19441298252033a09dc71112f503be10588928017002c45b80ef117a03d638e86650c9d03be45c86bd01de19fc0d488c1094219bc0e18a290a8a02fa077c8b901261af43d488c080bf037c07a82e901de1eaa005c57901262c4c0d4800b117a2a9c460828500be22cc11b813b0a8a261c45d405f812615e400581a9154e017c46088b9050a174c0a3889880172c4c0d484cf0a1e06342c685450b0a120c00588b8831b06a428780931162260c460412f887a06342c18581019e13e43c581ae817f146425184fa812709bc02a88b71626133c0e088c100aa22dc2948055116e06a405f854b117a070402f8b1303fa2304515861b0dba094444c88b9012622bc00987e300f204bc067896d03c607a444b866f0d5902fe0d48055117a070402f88b7162607f44608a2b0c361b74128860f113222e404988af00261f8c11b8a17116601e4036812f017e02c4132803112da07a444b824f145102fe0d481610252097c0c8409380aa024c13788bc812722e404980bf1165024e58988b7070e19fc0d481c11182017c11b809311310bd60fd82f48677117c1b7814082ff2e240bf432b89e610c2129c50904a50c9e2818252863f141c129431d86be094a099c13304a504c60988252863714dc12943198ada094a189c55d04a50c462ac8252861f155c129430d8a6a094a185c53304a50c262988252860710b412942fd8ad2094a17dc42304a50b3621782528443109c12941ed803e0fd410e408f811e0cea066c2cd1431009e01380cc82eb060c0ba417f851207b2014c02902fd00ae3938220801b00ac00642f3859a286a005c71100150bc62f0845285df1b243b842ed85fe23aa016c727005905561878154830f1c4c0c3407b804601ea175c76305410b9e41b8262842f0f1410b42df881a16fa16ec50504a507ce285825281ef2a7c01c81f301ee0c2c17c407189ba2512017c071005d0846038821085b701c4227400f80e2003a08cc0710231006e038801a85a701c456d42cf80e21db2166c0710d8d0b260388850858f01c446342c380e22032160c0710d550aee038831e856301c439942a780e2242a152c07111c90a86038891c853301c418d429780e20c7214ac0710e610a4e0388734852301c4361428580e21ce2141c07109e109b6038889084c701c448a421580e2) (q (ReplayFast.packedGroup 6 0xc3c2614027800a0a42008c30f14a1003639782b5060a021c16f40058d7a00140098262800b1af435f807d001a001439380110f4e017c31388b90946009c2868257101e27fc15980291115009e00680050e4e189c3758027065e0afc20e809a805301741db86c50059009e313800d0e4e1bac1078499010216940cf84d1075e2c5400a401184c600444518005005202bc015830b001a1c9c3fc88b9004e0d0412c87ff0346094c00a82ad076e2dec42a86930b9a06ac25d85ae804f00142bc800d0daa0cbc3fd8437057e29cc55b82d505ae072c0a28027022a2b42015c4cb00f500a601480ad123100a600888a300520b8c45c891116ea1fe40028037005623b4269864d0b6616c41bc80c7031e29cc1e9899d05de26e4044806d03d2039c06a402b89da00aa01bc7f9001a00142bc839b0002222a016c00d034a1c9c27281f1007212540a881e6805700340d28727006e126c2ec822d101e096458d4029800a003401481a500222334183802b006e13d2014c0111146244444580050af200341cd87f91172000615f80cb09ae128c4ff851b0a2e2a1425a8a7305b204840148779016a0004070819900b1001635f80048037006c0278066800b001401680b6818f128c0b28a85096a12c453980e2800b001405680b78022000a057c3130199017e006862706160d043fb805f06b207fc057402d84220032008c0b7005a003415a821d0bb611dc008402d8d7e1af401640ad84de0032043c19f070a0ee2016c02d016e176c00682b50e4a021c05683f1092e1fec063840d0d4a2e1c2498014818f251c0bb82da810f00b4131800d016e0ad42ed801103821c94063823305fa063458c840d02f6246448280871199031e00682b50bb6004414180e9018e035a074c905111607dc45c40d78bb6091c19a819107ea0b6c0af8104805b00340e0802d123103262ed80c912d900b600680b7056a176c0168011048e1f2c01c8015033e090c0f888cd111622e4065837905d2095412c85c703c625b2064c42503c60322066c00d033e0c2c18f825502621ffa008c3050022014c4e440c9839206ba063c00d0e4a1974313820c816f1af403ec263000b00140e0800c800b1af4002891880e323444de87f306f201f2026c3830595001635e89130d7e0012004c107034e07d40cd81d2800b001405b80710026050a002c0b705c601c400d8905111622e406587f9002600143ab893f018e0afc03f80cf0162032420e86e90efe1d2c3b58339039e190c0918009097203ac1e9804c816f23340388905014f211c2a780a081470b344f440a1908e24ec1bc85450251026620e8882812b22bc0e2889680f70034393830b04520c3c0a585a5088e08da038c6bd123201ec00686bf002601c445c84a3012a0774003409592261afc45c807100262dd44668b4710e2086c23780c90f1200140c482ee80e300341858229061e01c41108a5105721fec0b7407b92321afc45c89131222058c006801315a60d8c4e9822280e30c2c188405f801a0c4c07b831f041e04c4318402f81ae00ba025c54b016e161a017c769019e03a404a4017857a042c54c895709462a140b280d70ed203a4534400d8d7a098c01780430d7e005c017804b001a01ec00582bd00ce006c265801307e2017c262400d8352128c011800b03521bb446f818f024a17ac009890516ea2334489850f02161ad456284b103fa01c41e1848d02a605741478687001a04bc0dd81bd06d609e2038ca3502f1012e00b804b00f6005c00d806700e20282025c02f0352128c35f80170016012c388813b0cca1634101866b047a0a6442a85a7107e173425d84bf0fea09cc2878260809704945ba88df0946004c4828911119a244c28780751532042c542816503fa2b1406a80d701921da44c48094802f00bc025802f0d7e28e45a587bf00161c4c2b0864f002e0fcc0c58391074e05d427288df06622cba00fc7bf090a007c195407180261fbc4fa404b830e06045a5402f8d7a00ba01dc0a3048e1f92017c263009600bc01d801300e21124053407b899e232a01dc099005e012c038807b0075026603886bf009600bc31385eb0cfe1974303822f0bba0bcc06680990a8a2374462854f0251026651c801305e602640788139146a09ac22d88ae8133259c45b402f8d7a00bc131403b8d7e07ba017c91911be096c01780710a922412017c8df0076004c03889110d7e1b9c45c854f0a9a151400986ef0cae00bc4458143099e22e404c87f9002623345ba8697021a002408e41438022000a094c9b900fa037c08182da807701c446e80130d7e22dc0fc803b0dcd03de18d830880971af4025826281330d14292404b8d7a237c009807102861b9c07b89130096004c2f5807102861afc45c89f70ca6153c377822b0f0a0262092c3fd0fc5039e07380b081ef1af4038890480971af402582628143133c46e404b8d7a244c038814311be004c025807f01e20dc4067878501ee256404c86bf117501c63d380710f19026615f8331109a277a038c071025205ac35e86270e4619742248607013208bc2ec88df00e205ac35f86270bd6004c09487230cfe0da44fb86e7131615140928457014209ac13a845b112e22cc54f8ab111010496185831f0dd604940a3416b8d7a05aa06cc3d3079e0364036416b92321af40b5418f8946146c4ba416b8252) (ReplayFast.packedGroup 6 0x445e800311622aa400981d7155621643778a6a801b001c00080030016009c2ea8013117a230c458837115521f8c00e827d129602741a4898b0dea19245c4817f0eba118c0b08017001a050200ec0070016230c0098003051219245554007807a001c04482bd0006000409e89790026041406383310bfa277c0d88324800f00f40138013000e010c54d4007800625e400080d703721b9a001c20b000e0154001400780462a6c0008aa90026001c0118aa90006000409e8a9b004e03b404482bd016e004c00e807d08de086c2698029168e063c3268375019e02c403c874b005a0204073824d083900b600e807d0baa080405b810309ca00d409b81c7009200cc5c283e507fe029405783cf0b6600ba014c0230006009c000813d153603b4044801304362aa4237857901aa0682011c02d0076008a00eca5107e2158c00e4023800600a42bc8013007a008c46180df110100a60168029007700f43f18063118500d6272833d03e100a600184e50206008c0138013029600a41fa83f709ba04d4019803d012a230a019c3170baa0aa40ea402d800200f445e4023804e000c0768023005a00f43f188c3112e018c3f188810af2004c00881111166011c01987b908ce15540a087ad0ca608240f2877f05360742019c01310ca2bdc328816d02d100b607688328047009c076800105a1000e0168003155229940118081153206a2018ca35113d008e01681a900062aa40118089057a009c000813d14ca02dc009839b020606d403e84d901d2143c1ba818f03fa162c02580aa805b03c401180030112029c532402380860004001802701da0332001c003007a024a001c01300060004078802701da00f43f188b7117a22bc4de807f08ca02c4093401780fe033c30e8078801b2d1c02f81b2800b19244a54001800a004c00680270002199412085cf007e005c2b087d8802f009c00280010b9e004c5a2800b03520a9c28981ed0f960fac38f802c800b07cc00080f500020fac002800b004606a40188979015e299403e84d90086022403a80c5002d00c60228000805b023c16980310641001613780018002004c1054001804e00cc00080050116173c2b18a510076003401a89bb0576014c016860f0f52036c5544053967a192417980ff05f100b601a82bb03c60a740298a39005a0182029c0ff03f60bdc43180dd00d601a41ed81df0b7900d601d80350c920bcc0e6894a806b171c4d581e30bba28e417288af005b038c04c4005804e173c3e5840d002a078443c89c700ee171c123828103c620fc14c802d00c228e4002860f0e7a25e45578080800b28e403080270b9e1a8410b85bd0392001442c82d4805b173c13b84e5007e047c26180d10c6e0972000c027006603840458001001b09b45a2895d162500060138033005a038404580011536230c4ae88948003009c07080730cfe00043f18aa91166146425184d309661b740a48035096226cc36c825101b2030c2d980568003009c07080730736173c2bc8053007a02dc05780cb0c6e022c040800d01aa02240648001152500362b1819f001a0e1407f89bb072a02140c240cb804e038403985cf007a01f426984a3057e022c04080cb096a1f54374408b8116173c3e581f081c31cbc2e787cb081a00540f0887916f6271c03b82770b8e092415682470432126441f863701c2056c14b84e5007e046a039c19f0e5e126c2b184e10b5900ee3f48a9a805b082c0168a9b007a230a016c03300762aa401385cf0af201cc44080df03c200b40b088b110b22aac1b4839f04d6068206fca39115e0de422c8234807700cc01d80270b9e01cc01e80db810225e419887f080e71394039403b804e00f401680d5004e00b404485cf01b60afc008807d061e15e433f89b905de037c0f1802909922cf401d84e507ca19242068a9301021bec0b0804703d2214c09f402d8b9e1f2c187800d03c20e0c0e1819f01fe0e5401640db8022132c08c8073820200fc01440538e5e01ca01dc03b0e5e0c3c2f282b500a6069427283170b52076c12f405380a6020411381c90dd100ee397830f138200ec186863680771cbc18789c1049e0acc12f40338066004c153803b168a144c163403b8066009c00982a716262d1401d8113054900ee16481e101fe0c6426483f1098603cc141403383e6036c001803b0066042c54d403380762acc554867f040200ca01dc03b01b7299401e88b6807700ec0138003153624fc05080ed011100ee001803b01b603e201dc027007614a4076810c80770ad42e7865d0c4a0914077803b0b7a10144ed410d824a00f445788bb127e24ec13881ad025903be2e7865d01dd042e06d88c3139623a2077c625050d001600280ee820b001452540f7800a2daa078c005032503ae002833681d300141d440e7800a0f72071c005055d0386002815881af001441040d5800a287a066c0050585031e0028314816f001440440b5800a0ac2057c005123d02b60028294813700141494089800a2352043c00505090206002889280fb0014479407b800a245a036c0050c7d017e30d851d0db101761bc82070de900ce00288e7002625dc15f83310dce27dc22d803304d606743ca86970545016630780210cba181c30280590bb22c644f3815680b3181c109869f04f60ada01bc379105e059a016c31d030900ae00980348053))) (q (ReplayFast.packedGroup 5 0x1c2f58022800f0004137865d0cfe003417f80070e5e08c443f89f90c0a181c11f80fb16fa298a003c0030026019c28c84a3012200ac0818006801b003c001800d0f3214340d480b514b20c3c18f832708da16ac2d284e502e1004600888d0801b0004007801f0c1e03dc36c850d001a0c3c188831f004e02ec176400d8002003c00180130352007c30786d90a1a0f8c0518015042a03c400d82ff001a0bdc17a80fc802b00040d4860f0db2143436d832f01ee07740208015061e0c7c18480b902a9007e0d4800f006a006c2bc801e804f15e40d4801f919a002c48c401b8002000c00980f100360054482810300e224fc03f897d02d10056078828300ba2332007c00f002a183c5364015801e007c013830f0cba0ca430286070442005418f850d0f310056112802900de08e411d831d002900a6112813114c604ca013c1a9013601641a9401f801e06a422483930bb619742e28277048e1d74231819116560c742618185017a0c7c08b859f029d003e007801e8047246433f80111199007e33f81a90bd6233448c8011858a00da007c0010352004c17f80350c1e18a440386d906a2009c28680eb001a060c3e582ca80070074001800f035202cc0164003801e000c017866f03520fc402186b3013e266c0a6808701a615843038a29089a007a007c011005e0fc4011800e802300bc0018011012e0044016800e8023003c001808d0051003e001801114b1000e00e8003008606a41f8800f001206a433787d7003326c40698638801f06a42f080c1001300844d8400380062124001802f00120004360806c8013007400080090032003a004c02f000603dc307801305e21b6428686db065e002400082f105fe004407880ad001a016c0b989708013000417f8009020e0b84181817c8007000400180390a3209a201cc00300220074012c5890151000e0018025000200bc1f886c1004724644368022806725a403140258066000c007c0110002003c0178025002603c41f8886d043e232c4688413158205a2001c0010066003c01280350d82004c04680f10006241201ac00105fe0ca4026403380022b7c027402f805e29440288038805f0fac017801d14b100be000802f00322a9436080a9004203ac10f89b900660394050402f8002176417f82f507e211dc017403393a22222017c0010f960762014c0290f3100b601086d90053144c482402780021cbc17f806b03460c3426382530705008e3f3806311a100763608000802f14b42bd400d86c60e0c37a8545067d002e1bc82c50026211c22c898b105e0502003c919120a0b9c001c513021d00061058007001a225c003800b1186) (q (ReplayFast.packedGroup 3 0xbfc002821505ea003407f80fd17060c9a006c00105fe0be44b884c9070a2642002c00106020d8c002800c8017001c005800f804229b2005c007015214640038919015214342c48579001e002c466400f80020c3c39782ff046216ac0cf840d001a0b2c26382fb04cd00360958064800f00340418003000e003400882150026003c33780190b8d003e003800300220854007801380020bfc17a828b12e20b2c07e867104ed00460018007001a004c0ee800f0cde042447680670a3226c446686dd120a0b1400b80bf06ea094448981fd0a96123c0188642801f00342f5800f00662462007c011124d001e006884904de) (ReplayFast.packedGroup 1 0x3a098c00086c100f6000436080030352001c0044003800e003c00380210db2146400580070006009401086d90a1a000448c830f02c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458780 : (runProg 6 (evenMask 217) (s2458780,get4 s2458780 0) p2458780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h42 h50 h52 h61 h64 h107 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458780 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,Z951,(R (R Z1824 u52 52) u164 164),Z2730⟩,⟨⟨(R u71 Z302 71),Z4016,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),Z2005,Z2863⟩,⟨⟨Z521,Z4138,Z521,Z521⟩,Z1403,Z2304,Z3247⟩,⟨(R u71 Z730 71),Z1553,Z2444,Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z996,(R Z1875 u5 5),(R Z2778 u50 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4040,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1184,Z2061,Z2908⟩,⟨⟨Z578,Z4161,Z578,Z578⟩,(R u29 Z1430 29),(R u42 Z2340 42),Z3300⟩,⟨Z777,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2476,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,(R u6 Z1923 6),Z2801⟩,⟨⟨Z424,Z4061,Z424,Z424⟩,(R u57 Z1225 57),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u6 Z642 6),(R u29 Z1491 29),(R Z2380 u106 106),Z3320⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),(R u115 Z2630 115),Z3824⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3998,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u7 Z1968 7),Z2835⟩,⟨⟨Z475,Z4097,Z475,Z475⟩,(R Z1316 u89 89),(R u107 Z2254 107),(R u122 Z3195 122)⟩,⟨Z686,(R Z1532 u93 93),(R u107 Z2414 107),Z3388⟩,⟨Z894,(R Z1744 u106 106),(R u115 Z2683 115),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3935,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1835,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z310 71),Z4024,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z2022,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z4143,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,Z1408,(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z745,Z1569,(R (R Z2460 u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3961,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,Z1889,Z2782⟩,⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1194,(R u57 Z2081 57),(R u57 Z2920 57)⟩,⟨⟨(R u29 Z596 29),Z4165,(R u29 Z596 29),(R u29 Z596 29)⟩,(R (R (R u29 Z1452 29) u61 61) u157 157),Z2345,Z3307⟩,⟨Z787,Z1620,Z2484,Z3749⟩⟩,⟨⟨⟨Z162,Z3979,Z162,Z162⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2806⟩,⟨⟨(R u42 Z434 42),Z4068,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 Z1232 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z3012 57)⟩,⟨(R u6 Z650 6),Z1496,Z2385,Z3328⟩,⟨Z845,(R u65 Z1679 65),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4002 u50 50),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u7 Z1977 7),(R u115 Z2839 115)⟩,⟨⟨(R Z496 u43 43),Z4101,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1346 u28 28) u155 155),(R u107 Z2258 107),Z3204⟩,⟨(R u7 Z700 7),(R u29 Z1538 29),(R u107 Z2419 107),Z3424⟩,⟨Z903,(R u107 Z1774 107),Z2699,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3940,(R u65 Z22 65),(R u65 Z22 65)⟩,Z978,Z1847,Z2755⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4029,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z2035,Z2896⟩,⟨⟨Z558,(R Z4148 u50 50),Z558,Z558⟩,Z1413,Z2331,Z3292⟩,⟨Z752,(R Z1581 u93 93),Z2466,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3965 u50 50),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u29 Z1009 29),(R Z1900 u69 69),Z2787⟩,⟨⟨(R u1 Z383 1),Z4050,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z610,(R u29 Z1482 29),Z2357,Z3311⟩,⟨(R u1 Z795 1),Z1634,(R u57 Z2505 57),Z3754⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,(R u6 Z1077 6),(R u70 Z1946 70),Z2814⟩,⟨⟨Z448,Z4073,Z448,Z448⟩,Z1275,(R u42 Z2236 42),Z3095⟩,⟨(R u70 Z664 70),Z1518,Z2396,Z3375⟩,⟨(R Z870 u50 50),(R u42 Z1698 42),(R u115 Z2675 115),Z3898⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4008,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R u71 Z1993 71),(R u115 Z2844 115)⟩,⟨⟨(R u107 Z504 107),Z4110,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1356,(R Z2275 u106 106),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R u71 Z714 71),Z1543,Z2424,Z3443⟩,⟨(R u115 Z928 115),(R u115 (R u107 Z1780 107) 115),Z2707,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,Z987,Z1851,Z2762⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4033,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1174,Z2051,Z2903⟩,⟨⟨Z574,(R Z4152 u50 50),Z574,Z574⟩,Z1420,(R u42 Z2335 42),Z3296⟩,⟨Z763,(R Z1586 u93 93),Z2471,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,(R u6 Z1912 6),Z2792⟩,⟨⟨(R u65 Z399 65),(R Z4056 u50 50),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1212,(R (R (R u42 Z2143 42) u58 58) u170 170),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R (R Z630 u69 69) u93 93),(R u29 Z1486 29),Z2365,Z3316⟩,⟨(R u1 Z804 1),Z1638,(R u122 Z2581 122),Z3773⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3990,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u70 Z1951 70),(R Z2829 u51 51)⟩,⟨⟨(R Z471 u106 106),Z4090,(R Z471 u106 106),(R Z471 u106 106)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2240,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z673 70),Z1523,Z2410,Z3382⟩,⟨Z882,Z1731,(R u115 Z2679 115),Z3902⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4012,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1132 u151 151),(R u71 Z2000 71),(R u115 Z2849 115)⟩,⟨⟨Z512,(R Z4133 u50 50),Z512,Z512⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2297 u61 61) u173 173),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z723 71),(R u29 Z1547 29),Z2435,Z3470⟩,⟨(R u115 Z937 115),Z1799,(R (R Z2721 u61 61) u181 181),(R Z3925 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,Z957,(R (R Z1825 u52 52) u164 164),Z2736⟩,⟨⟨(R u71 Z303 71),Z4017,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z527,Z4139,Z527,Z527⟩,Z1404,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨(R u71 Z732 71),Z1565,Z2450,Z3495⟩⟩,⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z998,Z1880,(R Z2779 u50 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4041 u50 50),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u57 (R u42 Z2070 42) 57),Z2909⟩,⟨⟨Z579,Z4162,Z579,Z579⟩,(R u29 Z1431 29),(R u42 Z2341 42),Z3304⟩,⟨Z781,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2480,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2803⟩,⟨⟨(R u42 Z425 42),Z4062,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1226 57),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u122 (R Z2998 u106 106) 122)⟩,⟨(R u6 Z644 6),Z1492,(R Z2381 u106 106),Z3321⟩,⟨(R u65 Z824 65),(R u1 Z1650 1),(R u115 Z2639 115),Z3825⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3999,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u7 Z1973 7),Z2836⟩,⟨⟨Z477,Z4098,Z477,Z477⟩,Z1322,(R u107 Z2255 107),(R u122 Z3196 122)⟩,⟨(R u7 Z691 7),Z1534,(R u107 Z2415 107),Z3390⟩,⟨Z898,(R Z1745 u106 106),Z2685,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3936,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),Z1837,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z311 71),(R Z4025 u50 50),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z2023,Z2888⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z4144,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,Z1409,(R (R Z2328 u105 105) u125 125),(R Z3262 u123 123)⟩,⟨Z746,Z1570,(R (R Z2461 u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3962,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,Z1890,Z2783⟩,⟨⟨(R u1 Z376 1),Z4046,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1196,(R u57 Z2083 57),(R u57 Z2921 57)⟩,⟨⟨(R u29 Z599 29),Z4166,(R u29 Z599 29),(R u29 Z599 29)⟩,(R (R (R u29 Z1453 29) u61 61) u157 157),(R u42 Z2346 42),Z3308⟩,⟨Z789,Z1622,Z2485,Z3750⟩⟩,⟨⟨⟨Z163,Z3980,Z163,Z163⟩,(R u6 Z1073 6),(R u70 Z1940 70),Z2808⟩,⟨⟨(R u42 Z437 42),Z4069,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u57 (R u29 Z1234 29) 57),Z2223,Z3052⟩,⟨(R u6 Z651 6),Z1497,Z2386,Z3351⟩,⟨Z847,(R (R Z1687 u105 105) u113 113),(R (R u115 Z2645 115) u123 123),Z3895⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4005,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u7 Z1978 7),Z2840⟩,⟨⟨(R Z500 u43 43),Z4105,(R Z500 u43 43),(R Z500 u43 43)⟩,(R (R Z1347 u28 28) u155 155),(R u107 Z2259 107),(R Z3208 u125 125)⟩,⟨(R u7 Z701 7),Z1539,(R u107 Z2420 107),Z3425⟩,⟨(R Z921 u51 51),(R u115 Z1775 115),Z2700,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z1848,Z2756⟩,⟨⟨Z315,Z4030,Z315,Z315⟩,Z1168,Z2043,Z2897⟩,⟨⟨Z559,(R Z4149 u50 50),Z559,Z559⟩,Z1414,Z2332,Z3293⟩,⟨Z758,(R Z1582 u93 93),Z2467,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3966 u50 50),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u29 Z1013 29),(R Z1901 u69 69),Z2788⟩,⟨⟨(R u1 Z386 1),Z4051,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1204,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z613,(R u29 Z1483 29),Z2358,Z3312⟩,⟨(R u1 Z798 1),Z1635,(R u57 Z2506 57),Z3756⟩⟩,⟨⟨⟨Z189,Z3985,Z189,Z189⟩,(R u70 Z1086 70),(R u70 Z1947 70),Z2815⟩,⟨⟨Z450,Z4074,Z450,Z450⟩,Z1286,(R u42 Z2237 42),(R Z3103 u123 123)⟩,⟨(R u70 Z667 70),Z1519,Z2398,Z3376⟩,⟨Z873,(R u42 Z1704 42),(R u115 Z2676 115),Z3899⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4009,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u71 Z1994 71),(R u115 Z2845 115)⟩,⟨⟨Z506,Z4111,Z506,Z506⟩,Z1365,Z2276,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R u71 Z717 71),Z1544,(R u107 Z2425 107),Z3445⟩,⟨Z929,(R u115 Z1784 115),Z2710,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,Z1852,Z2767⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4035,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1176,Z2054,Z2904⟩,⟨⟨Z575,Z4158,Z575,Z575⟩,Z1423,(R u42 Z2336 42),Z3297⟩,⟨Z771,Z1587,Z2472,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1037,(R u6 Z1915 6),Z2793⟩,⟨⟨(R u65 Z405 65),Z4058,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1213,(R u107 Z2201 107),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u6 Z635 6),(R u29 Z1487 29),Z2369,Z3317⟩,⟨(R u1 Z808 1),Z1639,(R u122 Z2584 122),Z3816⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3991,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z1952,(R Z2832 u51 51)⟩,⟨⟨(R Z472 u106 106),Z4093,(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1294 u58 58) u154 154),Z2241,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z676 70),(R Z1528 u93 93),Z2411,Z3384⟩,⟨Z884,(R Z1741 u106 106),(R u115 Z2680 115),Z3903⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4013,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R u115 Z2850 115)⟩,⟨⟨(R u107 Z513 107),Z4135,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1373 u123 123),(R (R Z2299 u61 61) u173 173),(R (R Z3237 u61 61) u191 191)⟩,⟨(R u71 Z726 71),(R u29 Z1549 29),Z2436,Z3472⟩,⟨(R u115 Z939 115),(R (R Z1820 u52 52) u164 164),(R (R Z2722 u61 61) u181 181),(R Z3926 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3933,(R u1 Z10 1),(R u1 Z10 1)⟩,Z963,Z1826,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z308 71),Z4019,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z2016,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z550 u28 28) u140 140),(R Z4140 u50 50),(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,Z1406,(R Z2324 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨Z735,Z1566,(R (R Z2456 u64 64) u176 176),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3954,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z999,Z1883,Z2780⟩,⟨⟨Z368,Z4043,Z368,Z368⟩,Z1187,(R u57 (R u42 Z2072 42) 57),Z2910⟩,⟨⟨Z580,Z4163,Z580,Z580⟩,(R (R (R u29 Z1450 29) u61 61) u157 157),(R u42 Z2342 42),Z3305⟩,⟨Z784,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2482,Z3690⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R u6 Z1065 6),(R u6 Z1925 6),Z2804⟩,⟨⟨(R u42 Z431 42),Z4064,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 (R u29 Z1229 29) 57),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u57 Z3000 57)⟩,⟨(R u6 Z647 6),Z1493,Z2382,Z3323⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3854⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4000,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u7 Z1974 7),(R u115 Z2837 115)⟩,⟨⟨Z480,Z4099,Z480,Z480⟩,(R (R Z1344 u28 28) u155 155),(R u107 Z2256 107),Z3198⟩,⟨(R u7 Z694 7),(R u29 Z1535 29),Z2416,Z3417⟩,⟨Z899,Z1746,Z2686,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1839,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z4027,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z2025,Z2889⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,Z1411,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨Z749,Z1578,Z2462,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3963,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,Z1892,Z2785⟩,⟨⟨(R u1 Z377 1),Z4047,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1198,(R u42 Z2124 42),(R u57 Z2922 57)⟩,⟨⟨(R Z602 u5 5),Z4167,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u29 Z1454 29) u61 61) u157 157),(R u42 Z2348 42),Z3309⟩,⟨Z791,Z1623,Z2486,Z3752⟩⟩,⟨⟨⟨Z164,Z3981,Z164,Z164⟩,(R u6 Z1074 6),(R u70 Z1941 70),Z2809⟩,⟨⟨(R u42 Z440 42),(R Z4070 u50 50),(R u42 Z440 42),(R u42 Z440 42)⟩,(R u57 (R u29 Z1235 29) 57),(R u42 Z2234 42),(R u122 Z3090 122)⟩,⟨(R u6 Z653 6),Z1499,Z2390,Z3372⟩,⟨Z856,Z1693,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3896⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4006,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u71 Z1988 71),Z2841⟩,⟨⟨Z501,(R Z4106 u50 50),Z501,Z501⟩,(R Z1348 u155 155),Z2267,Z3211⟩,⟨(R u7 Z703 7),Z1540,(R u107 Z2421 107),Z3427⟩,⟨(R Z924 u51 51),(R u107 Z1777 107),Z2704,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1849,Z2757⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4031,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1170,Z2045,Z2898⟩,⟨⟨Z564,(R Z4150 u50 50),Z564,Z564⟩,Z1415,Z2333,Z3294⟩,⟨Z760,(R Z1583 u93 93),Z2469,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u29 Z1022 29),(R Z1903 u69 69),Z2790⟩,⟨⟨(R Z391 u137 137),Z4054,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1207,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨Z619,(R u29 Z1484 29),Z2359,Z3313⟩,⟨(R u1 Z800 1),Z1636,(R (R Z2511 u50 50) u51 51),Z3757⟩⟩,⟨⟨⟨Z190,Z3986,Z190,Z190⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2820⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u42 Z2238 42),Z3158⟩,⟨(R u70 Z668 70),Z1520,(R Z2404 u43 43),Z3378⟩,⟨Z875,(R Z1716 u50 50),(R u115 Z2677 115),Z3900⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4010,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z2846⟩,⟨⟨(R u107 Z507 107),Z4112,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1370 u89 89) u123 123),Z2280,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u71 Z720 71),(R u29 Z1545 29),(R u107 Z2427 107),Z3446⟩,⟨(R u115 Z931 115),(R u115 (R u107 Z1786 107) 115),Z2712,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,Z1860,Z2768⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4036,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1178,Z2059,Z2906⟩,⟨⟨Z576,Z4159,Z576,Z576⟩,Z1425,Z2337,Z3298⟩,⟨Z772,Z1601,Z2473,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,(R u6 Z1918 6),Z2794⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4059,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),(R u107 Z2205 107),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u6 Z638 6),(R u29 Z1488 29),Z2371,Z3318⟩,⟨(R u1 Z811 1),Z1640,(R Z2590 u113 113),Z3817⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3992,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),Z1958,(R u115 Z2833 115)⟩,⟨⟨(R Z473 u106 106),Z4094,(R Z473 u106 106),(R Z473 u106 106)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2242,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z677 70),(R Z1529 u93 93),Z2412,Z3385⟩,⟨Z886,Z1742,(R u115 Z2681 115),Z3904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4014,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2856⟩,⟨⟨(R u107 Z516 107),Z4136,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2300 u61 61) u173 173),Z3245⟩,⟨(R u71 Z727 71),(R u29 Z1550 29),Z2437,Z3488⟩,⟨(R u115 Z942 115),(R Z1821 u164 164),(R (R Z2724 u61 61) u181 181),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3934,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z972 u28 28) u148 148),Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z309 71),Z4020,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),Z2019,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z4142,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,Z1407,(R (R Z2325 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨Z739,Z1567,(R (R Z2458 u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3955,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,Z1886,Z2781⟩,⟨⟨(R u1 Z370 1),Z4044,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1191,(R u57 (R u42 Z2074 42) 57),Z2911⟩,⟨⟨(R u29 Z590 29),Z4164,(R u29 Z590 29),(R u29 Z590 29)⟩,(R (R (R u29 Z1451 29) u61 61) u157 157),Z2343,Z3306⟩,⟨Z786,Z1617,Z2483,Z3696⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,(R u6 Z1067 6),(R u70 Z1935 70),Z2805⟩,⟨⟨Z433,Z4065,Z433,Z433⟩,(R u57 Z1231 57),(R (R u107 Z2221 107) u123 123),(R u57 Z3003 57)⟩,⟨(R u6 Z648 6),Z1494,Z2384,Z3327⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3866⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4001 u50 50),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),(R u7 Z1976 7),(R u115 Z2838 115)⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,(R (R Z1345 u28 28) u155 155),(R u107 Z2257 107),(R u122 Z3201 122)⟩,⟨(R u7 Z695 7),(R u29 Z1537 29),Z2418,Z3422⟩,⟨Z900,(R (R Z1772 u43 43) u51 51),Z2692,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1846,Z2753⟩,⟨⟨(R u71 Z313 71),Z4028,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2028,Z2890⟩,⟨⟨Z555,Z4146,Z555,Z555⟩,Z1412,(R u42 Z2330 42),Z3291⟩,⟨Z751,Z1579,Z2464,Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3964,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,Z1895,Z2786⟩,⟨⟨(R u1 Z379 1),Z4048,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,(R u42 Z2135 42),(R u57 Z2926 57)⟩,⟨Z607,Z1481,Z2353,Z3310⟩,⟨Z792,Z1627,Z2487,Z3753⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,(R u6 Z1076 6),(R u70 Z1944 70),Z2810⟩,⟨⟨Z442,Z4072,Z442,Z442⟩,Z1269,(R u42 Z2235 42),(R u122 Z3092 122)⟩,⟨(R u70 Z661 70),Z1500,Z2392,Z3373⟩,⟨(R Z868 u50 50),(R u42 Z1695 42),(R u115 Z2674 115),Z3897⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4007,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),(R u71 Z1991 71),(R u115 Z2843 115)⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,Z1353,Z2268,Z3231⟩,⟨(R u7 Z704 7),Z1541,Z2422,Z3441⟩,⟨Z925,(R u115 Z1778 115),Z2706,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,Z1850,Z2761⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4032,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1172,Z2049,Z2901⟩,⟨⟨Z566,(R Z4151 u50 50),Z566,Z566⟩,Z1418,(R u42 Z2334 42),Z3295⟩,⟨Z761,(R Z1584 u93 93),Z2470,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),Z1905,Z2791⟩,⟨⟨(R u65 Z396 65),Z4055,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1210,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 Z1485 29),Z2363,Z3314⟩,⟨(R u1 Z802 1),Z1637,(R u122 Z2578 122),Z3767⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3989,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u70 Z1950 70),Z2821⟩,⟨⟨(R Z469 u106 106),Z4076,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u42 Z2239 42),Z3178⟩,⟨(R u70 Z670 70),Z1522,(R u107 Z2409 107),Z3380⟩,⟨Z876,Z1720,(R u115 Z2678 115),Z3901⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4011,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1130 7),(R u71 Z1999 71),Z2847⟩,⟨⟨(R u107 Z510 107),Z4132,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1371 u89 89) u123 123),Z2283,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u71 Z721 71),(R u29 Z1546 29),Z2432,Z3469⟩,⟨(R u115 Z933 115),(R u115 (R u107 Z1789 107) 115),Z2713,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3949,(R u65 Z33 65),(R u65 Z33 65)⟩,Z995,Z1869,(R Z2776 u50 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4039,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1181,Z2060,Z2907⟩,⟨⟨Z577,Z4160,Z577,Z577⟩,Z1427,Z2339,Z3299⟩,⟨Z775,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2474,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1051 u69 69) u93 93),(R u6 Z1921 6),Z2800⟩,⟨⟨Z421,Z4060,Z421,Z421⟩,(R u57 (R u29 Z1223 29) 57),(R u107 Z2214 107),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u6 Z641 6),(R u29 Z1490 29),(R Z2377 u106 106),Z3319⟩,⟨(R Z814 u145 145),(R u1 Z1644 1),(R u115 Z2627 115),Z3823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3997,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u7 Z1967 7),Z2834⟩,⟨⟨Z474,(R Z4095 u50 50),Z474,Z474⟩,(R u122 Z1315 122),Z2243,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u70 Z679 70),(R Z1530 u93 93),(R u107 Z2413 107),Z3386⟩,⟨Z892,(R Z1743 u106 106),(R u115 Z2682 115),Z3905⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4015,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2859⟩,⟨⟨(R u107 Z519 107),Z4137,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1402,(R (R Z2301 u61 61) u173 173),Z3246⟩,⟨(R u71 Z729 71),Z1552,Z2439,Z3489⟩,⟨Z945,(R (R Z1823 u52 52) u164 164),Z2729,Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458780 ok2458780)
