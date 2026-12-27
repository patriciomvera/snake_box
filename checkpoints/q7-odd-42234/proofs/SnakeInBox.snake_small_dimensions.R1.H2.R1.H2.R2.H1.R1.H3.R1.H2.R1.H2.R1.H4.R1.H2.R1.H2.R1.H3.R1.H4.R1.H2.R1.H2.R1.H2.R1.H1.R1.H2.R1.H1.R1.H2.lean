import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2477936 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 91880723694654925561987088) (lf 16040730831) (lf 130307430383788)) (node (node (lf 139273) (lf 1089660) (lf 139273) (lf 139273)) (lf 1116998273120780456) (lf 52233044189211) (lf 141303956185273)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744829) (lf 9445746397716005126304) (lf 3227925)) (node (node (lf 89464347826477860678582280) (lf 868442) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 44535120453701) (lf 66527500738601) (lf 3162439))) (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (lf 3959840803) (lf 101553901283135817486237712) (lf 16175194319)) (node (node (lf 117110136283283) (lf 16644104312) (lf 117110136283283) (lf 117110136283283)) (lf 35738222026805) (lf 68725718605909) (lf 17248936127)) (node (node (lf 55528088969251) (lf 15033876576) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 13134568226422340206660) (lf 3359011)) (node (node (lf 58827026571307) (lf 131956831289446) (lf 58827026571307) (lf 58827026571307)) (lf 7969930299079227113608) (lf 136905372803301) (lf 3391829))) (node (node (node (lf 368657) (lf 1187845) (lf 368657) (lf 368657)) (lf 101167217803412) (lf 680003) (lf 13577312604388730732592)) (node (node (lf 87421711769747) (lf 737297) (lf 87421711769747) (lf 87421711769747)) (lf 95507501207548606221221916) (lf 123160135041180) (lf 141303419248833)) (node (node (lf 125906229502117) (lf 16643981370) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 65427989127207) (lf 3260715)) (node (lf 12685025453) (lf 7315497035) (lf 61030211084331) (lf 3342687))) (node (node (node (lf 1679533) (lf 14228168788) (lf 1679533) (lf 1679533)) (lf 4362543145) (lf 118761551593620) (lf 974899)) (node (node (lf 14832345237) (lf 98967321215016) (lf 14832345237) (lf 14832345237)) (lf 12953575583) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 130857387475110) (lf 3309887)) (node (lf 7449600047) (lf 15906611405) (lf 59930565189677) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 106114751783081) (lf 16040714439) (lf 62129856929871)) (node (node (lf 1187977) (lf 12080701492) (lf 1187977) (lf 1187977)) (lf 33539064487963) (lf 52232909840411) (lf 140754200363192)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 141300197728433) (lf 7181475939) (lf 3473689)) (node (node (lf 128104447402149) (lf 125359358771296) (lf 128104447402149) (lf 128104447402149)) (lf 12101532530700077023300) (lf 62129453998121) (lf 3424585))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (lf 29140480991253) (lf 123709085573321) (lf 1080995317645164718)) (node (node (lf 954862087519248516) (lf 12080021521) (lf 954862087519248516) (lf 954862087519248516)) (lf 33539064504365) (lf 53332555767885) (lf 1827007)) (node (node (lf 55528894308389) (lf 16107618416) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 13134568226422339960868) (lf 3162407)) (node (node (lf 10994520702001000833058) (lf 16643981418) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443753096) (lf 136904835899561) (lf 3539285))) (node (node (node (lf 630789) (lf 11275378728) (lf 630789) (lf 630789)) (lf 104465954168998) (lf 46734814781461) (lf 132507192074449)) (node (node (lf 2214830101) (lf 15301640209) (lf 2214830101) (lf 2214830101)) (lf 106115557138589) (lf 53332690034767) (lf 3195139)) (node (node (lf 1368103) (lf 12885639232) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 108203214782563847118798886) (lf 3178801)) (node (lf 15906349229) (lf 6241755205) (lf 61030076801067) (lf 3473761))) (node (node (node (lf 148439304618000) (lf 15033475168) (lf 148439304618000) (lf 148439304618000)) (lf 106115288719541) (lf 974943) (lf 1666396739890462770)) (node (node (lf 12819095707) (lf 109962437656616) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 141302345490653) (lf 3178765)) (node (node (lf 6715398561535624495238) (lf 13422788680) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6912811079) (lf 57731273498697) (lf 3440961)) (node (lf 16040468655) (lf 5436465223) (lf 62129722662989) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 53331750412361) (lf 61030076833871)) (node (node (lf 10335977619) (lf 13422878792) (lf 10335977619) (lf 10335977619)) (lf 34638576050203) (lf 12765561280206010400794) (lf 68726792364093)) (node (node (lf 6644080675) (lf 131953475846196) (lf 6644080675) (lf 6644080675)) (lf 9445602264933595480224) (lf 6913024067) (lf 3195163)) (node (node (lf 6789194545579406164104) (lf 136354475212896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532530700077006856) (lf 128108608659657) (lf 3162443))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 11363446580124630417428) (lf 132506252353737) (lf 62129856913489)) (node (node (lf 270345) (lf 475153) (lf 270345) (lf 270345)) (lf 68723570860061) (lf 68725987057693) (lf 17249018081)) (node (node (lf 88255274414894044026257412) (lf 13422362682) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734143692867) (lf 129757943210148) (lf 3375401)) (node (node (lf 3288703013) (lf 16644014200) (lf 3288703013) (lf 3288703013)) (lf 58829979607107) (lf 132506789159081) (lf 3473751))) (node (node (node (lf 1286289) (lf 1491077) (lf 1286289) (lf 1286289)) (lf 12752183462) (lf 1531274456545656852) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 868369) (lf 6241361941) (lf 6241361941)) (lf 103915929829532) (lf 15101321423) (lf 3285391)) (node (node (lf 56628003266595) (lf 12885770304) (lf 56628003266595) (lf 56628003266595)) (lf 125907840311491) (lf 131407277777063) (lf 3424565)) (node (lf 3288719399) (lf 13758980293) (lf 13355929156955920744490) (lf 3375461))) (node (node (node (lf 1302663) (lf 15436128358) (lf 1302663) (lf 1302663)) (lf 136902151184567) (lf 136904298930389) (lf 2039929)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 11806208975238779568176) (lf 123710025113761) (lf 3293453)) (node (node (lf 22542605918217) (lf 126458065109076) (lf 22542605918217) (lf 22542605918217)) (lf 127007083520195) (lf 62129454243881) (lf 3547567)) (node (lf 1450033) (lf 7449731147) (lf 68726792429645) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 8855234388183685070992) (lf 62127843418185) (lf 13503516619794991923246)) (node (node (lf 5704687637) (lf 15301927012) (lf 5704687637) (lf 5704687637)) (lf 11584834534455803985946) (lf 53332555817037) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 12886392896) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 1876069) (lf 3522845)) (node (node (lf 8560118009301034123400) (lf 131956697071716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119311039013061) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 9740205152083120300036) (lf 3383707) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 101716973625493) (lf 696403) (lf 13577312605488510992432)) (node (node (lf 1261038684136964104) (lf 13422362641) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 68723839311917) (lf 123709890928845) (lf 17248821441)) (node (node (lf 125906229436579) (lf 15301640250) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021443) (lf 1062977070777794724) (lf 3506473)) (node (lf 7315234853) (lf 113263389532354) (lf 8855486620552901755048) (lf 3440987))) (node (node (node (lf 1417349) (lf 12885991488) (lf 1417349) (lf 1417349)) (lf 66524816023605) (lf 121510330671253) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 16643981329) (lf 10805813397) (lf 10805813397)) (lf 106115691372719) (lf 53332555735073) (lf 3416479)) (node (node (lf 100616656707747) (lf 116561655005256) (lf 100616656707747) (lf 100616656707747)) (lf 125908377215173) (lf 130857454854310) (lf 3359035)) (node (lf 4228243499) (lf 14832771277) (lf 62129722712141) (lf 3506533))) (node (node (node (lf 1695903) (lf 16107217008) (lf 1695903) (lf 1695903)) (lf 136901614280873) (lf 136354476007636) (lf 1693419988264484920)) (node (node (lf 6510092321) (lf 136350717116456) (lf 6510092321) (lf 6510092321)) (lf 11806208974138999439392) (lf 123709622460577) (lf 3244303)) (node (node (lf 89462576903014139050622984) (lf 14228095060) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1035937878814244998) (lf 66528037642341) (lf 3178821)) (node (lf 35737416605737) (lf 100949364644900102929465414) (lf 132507057823917) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (lf 91882494582086001678942224) (lf 13893198023) (lf 1080994217999302828)) (node (node (lf 270353) (lf 1105937) (lf 270353) (lf 270353)) (lf 1116998273120764072) (lf 51133398278219) (lf 141303956054201)) (node (node (lf 123708011454621) (lf 109963242962996) (lf 123708011454621) (lf 123708011454621)) (lf 106115691389105) (lf 9445746397715736690848) (lf 3277077)) (node (node (lf 89464347826477860678565896) (lf 16107044954) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 44535120453641) (lf 57731139051561) (lf 3342663))) (node (node (node (lf 303109) (lf 3506553) (lf 303109) (lf 303109)) (lf 1482805) (lf 101553901350691461298487312) (lf 16175194287)) (node (node (lf 117110136348821) (lf 1106044) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026797) (lf 51133398294557) (lf 17248805055)) (node (node (lf 55528894275619) (lf 15302312036) (lf 55528894275619) (lf 55528894275619)) (lf 6644359235) (lf 13134568226422340206628) (lf 3178789)) (node (node (lf 58827831877675) (lf 136354877866086) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 132506789388489) (lf 3424597))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 103366241058964) (lf 6107586627) (lf 132507192107241)) (node (node (lf 10604478619) (lf 1187930) (lf 10604478619) (lf 10604478619)) (lf 95509714830349899919622172) (lf 121510263619740) (lf 1157561459784024256)) (node (node (lf 6641602578041397330052) (lf 1015866) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926090784102505085681668) (lf 57731273252903) (lf 3309867)) (node (lf 15906250925) (lf 5436448837) (lf 59930565173323) (lf 3375457))) (node (node (node (lf 918828892453732484) (lf 737285) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524816023593) (lf 120960574849172) (lf 811091)) (node (node (lf 14832607389) (lf 12215189544) (lf 14832607389) (lf 14832607389)) (lf 12819292335) (lf 1585320401457250336) (lf 3383707)) (node (node (lf 127005338427555) (lf 13422641224) (lf 127005338427555) (lf 127005338427555)) (lf 4899528771) (lf 1908841) (lf 3350935)) (node (lf 91277957943850287122169894) (lf 8707854109071898132676) (lf 68726792478797) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 132503030849705) (lf 16040845519) (lf 62129856929839)) (node (node (lf 1319057) (lf 1491079) (lf 1319057) (lf 1319057)) (lf 33539064422427) (lf 12765570287955625001034) (lf 140754200232120)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 7121298999747529801888) (lf 6778806339) (lf 3490073)) (node (node (lf 101716705222823) (lf 126458870415456) (lf 101716705222823) (lf 101716705222823)) (lf 99135754491495030974873608) (lf 66527500509225) (lf 3457353))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (lf 93089501971846011145191444) (lf 132505178595529) (lf 1974385)) (node (node (lf 270357) (lf 12080783412) (lf 270357) (lf 270357)) (lf 33539064504349) (lf 68725987057749) (lf 16040845503)) (node (node (lf 55528894341157) (lf 16644489336) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 128108474179749) (lf 3211559)) (node (node (lf 10994736874783114616866) (lf 1015914) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 128108474212521) (lf 3359063))) (node (node (node (lf 368669) (lf 12080021509) (lf 368669) (lf 368669)) (lf 12752191671) (lf 1531274456545771588) (lf 132507192074417)) (node (node (lf 4093911069) (lf 15302008932) (lf 4093911069) (lf 4093911069)) (lf 105565801316524) (lf 6510338127) (lf 3219847)) (node (node (lf 25841275035683) (lf 123158187999296) (lf 25841275035683) (lf 25841275035683)) (lf 117111478853827) (lf 108202919607636519910162470) (lf 3211569)) (node (lf 8707709976289488486564) (lf 7315497029) (lf 13355938164705535475786) (lf 3490145))) (node (node (node (lf 1302673) (lf 15301640197) (lf 1302673) (lf 1302673)) (lf 101717107974313) (lf 974919) (lf 8121147495)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 35738356260897) (lf 123710025179345) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 14227816532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6912794691) (lf 57731273498665) (lf 3473729)) (node (lf 12819226791) (lf 6376005711) (lf 62129722662957) (lf 3391851)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (lf 132504104607917) (lf 62127843434569) (lf 61030076833839)) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (lf 32439015923739) (lf 12765570287405265141786) (lf 208915598770268)) (node (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (lf 9445602264933327044768) (lf 6913024035) (lf 3277083)) (node (node (lf 8560118009301034123428) (lf 15033401440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 114912455614661) (lf 128108608659625) (lf 3260747))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 11363464594523139899412) (lf 8265082710607389065360) (lf 62129722695729)) (node (node (lf 466977) (lf 1187898) (lf 466977) (lf 466977)) (lf 35738221977645) (lf 68725718556749) (lf 17249018049)) (node (node (lf 99517145063587) (lf 14227767354) (lf 99517145063587) (lf 99517145063587)) (lf 55530236715075) (lf 1062977070777794724) (lf 3408169)) (node (lf 4094042157) (lf 12175256455500821782594) (lf 136904835670185) (lf 3490135))) (node (node (node (lf 1417361) (lf 475141) (lf 1417361) (lf 1417361)) (lf 1515577) (lf 121510599237829) (lf 9445818464107210014896)) (node (node (lf 6241624093) (lf 1187946) (lf 6241624093) (lf 6241624093)) (lf 1564735) (lf 15101321375) (lf 3293443)) (node (node (lf 1324083581899038754) (lf 131954281152576) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 125908377182403) (lf 128108608413863) (lf 3473717)) (node (lf 4228259887) (lf 14832738507) (lf 1941613) (lf 3391845))) (node (node (node (lf 1433735) (lf 868357) (lf 1433735) (lf 1433735)) (lf 136901614297257) (lf 136903762026697) (lf 206716307161192)) (node (node (lf 4362346525) (lf 126455112319016) (lf 4362346525) (lf 4362346525)) (lf 11806208975238779568160) (lf 141302345474265) (lf 3326221)) (node (node (lf 57727649128487) (lf 14227947604) (lf 57727649128487) (lf 57727649128487)) (lf 127007486189767) (lf 66527500755017) (lf 3391811)) (node (lf 35737416622121) (lf 6375989319) (lf 68726792429613) (lf 3162479)))) (node (node (node (node (lf 873787397950718084) (lf 3408249) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827497320592) (lf 62128917192781) (lf 16175194343)) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (lf 11584825526706189451290) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 93469629776035) (lf 13423263816) (lf 93469629776035) (lf 93469629776035)) (lf 5033730115) (lf 59930162520101) (lf 3178785)) (node (node (lf 8560118009301034107016) (lf 136354743648356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906181) (lf 136904835915977) (lf 3260753))) (node (node (node (lf 756683911430455428) (lf 1105925) (lf 756683911430455428) (lf 756683911430455428)) (lf 103915996881045) (lf 6107603027) (lf 111225344864161882050265136)) (node (node (lf 50031738724379) (lf 13422960712) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311901) (lf 123709890928797) (lf 141303956250849)) (node (node (lf 99517413531813) (lf 15435874362) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 1892455) (lf 3522857)) (node (lf 7315365933) (lf 13826097355) (lf 9150666052579047833768) (lf 3473755))) (node (node (node (lf 1679493) (lf 13422362629) (lf 1679493) (lf 1679493)) (lf 3825639465) (lf 120960776315076) (lf 9445818463007429755056)) (node (node (lf 12684894365) (lf 16644186232) (lf 12684894365) (lf 12684894365)) (lf 106115691372703) (lf 1585320401457348688) (lf 3449251)) (node (node (lf 127004935774371) (lf 13422510152) (lf 127004935774371) (lf 127004935774371)) (lf 125908377247941) (lf 1071984270166769830) (lf 3391803)) (node (lf 7449468971) (lf 15906513101) (lf 62129722712109) (lf 3539301))) (node (node (node (lf 1695919) (lf 16643981317) (lf 1695919) (lf 1695919)) (lf 136902151184553) (lf 136354006204616) (lf 1693419988264484920)) (node (node (lf 10625756967207516209168) (lf 11275305000) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 106115691421881) (lf 9445746397716005191888) (lf 3293455)) (node (node (lf 89464347826477860678582308) (lf 15033172058) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1035941177416278150) (lf 62129454227529) (lf 3195205)) (node (lf 62125695672361) (lf 14027448523) (lf 131957302001868) (lf 3342703))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (lf 91882494649641645491191824) (lf 16040714443) (lf 1957999)) (node (node (lf 401425) (lf 1187975) (lf 401425) (lf 401425)) (lf 34638710399027) (lf 51133398278171) (lf 136904835801273)) (node (node (lf 864779649745649808) (lf 116560312827956) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691323553) (lf 9445746396616225063072) (lf 3408153)) (node (node (lf 97318121824421) (lf 16643981402) (lf 97318121824421) (lf 97318121824421)) (lf 44535120437257) (lf 66528037642313) (lf 3375433))) (node (node (node (lf 565253) (lf 3539321) (lf 565253) (lf 565253)) (lf 33538661834789) (lf 123709085573325) (lf 16040911055)) (node (node (lf 810733704834072708) (lf 11274616849) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738222026781) (lf 68725718605901) (lf 1958111)) (node (node (lf 29140078370853) (lf 15436529766) (lf 29140078370853) (lf 29140078370853)) (lf 6644392003) (lf 13134550210374361710628) (lf 3227941)) (node (node (lf 58827831894059) (lf 15436054630) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 132506789388457) (lf 3473749))) (node (node (node (lf 237573) (lf 1187973) (lf 237573) (lf 237573)) (lf 846777897163456660) (lf 1744981) (lf 141303419363565)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 1826911) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 109964048269376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681079912863791333380) (lf 61029808136231) (lf 3457325)) (node (lf 12684992677) (lf 6241787981) (lf 59930565173291) (lf 3408225))) (node (node (node (lf 385041) (lf 1089626) (lf 385041) (lf 385041)) (lf 8120705081) (lf 990910679573102740) (lf 811059)) (node (node (lf 12819112095) (lf 11274764328) (lf 12819112095) (lf 12819112095)) (lf 12819292319) (lf 1585320401323032608) (lf 3178761)) (node (node (lf 127005875298467) (lf 131954818023496) (lf 127005875298467) (lf 127005875298467)) (lf 5302198343) (lf 62129454243941) (lf 3375425)) (node (lf 11879702695) (lf 1695823) (lf 68726792478765) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 132504104607919) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 1450129) (lf 1105978) (lf 1450129) (lf 1450129)) (lf 34638576115755) (lf 12765570287955625000986) (lf 136904768684216)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (lf 9445602264933595545776) (lf 6778806307) (lf 3522841)) (node (node (lf 128104984289447) (lf 15033253984) (lf 128104984289447) (lf 128104984289447)) (lf 12101532526851584983048) (lf 132506789404901) (lf 3490121))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (lf 11363464596172608782372) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 172041) (lf 1490961) (lf 172041) (lf 172041)) (lf 68723570860085) (lf 53332555767837) (lf 140753462083774)) (node (node (lf 88253503491431971867082756) (lf 1491068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 111063963566275) (lf 130307497435301) (lf 3227943)) (node (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 58829979623499) (lf 136905372803273) (lf 3408215))) (node (node (node (lf 630829) (lf 12080685108) (lf 630829) (lf 630829)) (lf 12349530278) (lf 1531274456545771540) (lf 132507191877809)) (node (node (lf 6241394717) (lf 15435874321) (lf 6241394717) (lf 6241394717)) (lf 105565801316508) (lf 6376087631) (lf 3227907)) (node (node (lf 56627600613411) (lf 125357211287616) (lf 56627600613411) (lf 56627600613411)) (lf 125907571876035) (lf 108203214755541699262988326) (lf 3375413)) (node (lf 1433647) (lf 7315628109) (lf 13355938164705535475754) (lf 3514795))) (node (node (node (lf 1433745) (lf 15301910628) (lf 1433745) (lf 1433745)) (lf 136901614297269) (lf 1540295950055653446) (lf 991351)) (node (node (lf 14966841503) (lf 11275026472) (lf 14966841503) (lf 14966841503)) (lf 35738356162593) (lf 123710025179297) (lf 3244301)) (node (node (lf 8486322024707295297670) (lf 123159530176596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6912860231) (lf 66528037642343) (lf 3506497)) (node (lf 16040452263) (lf 7449747535) (lf 68727060930637) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 132504104607913) (lf 62128917192783) (lf 13503521126143666798638)) (node (node (lf 3557007381) (lf 1106010) (lf 3557007381) (lf 3557007381)) (lf 11584834534455804051498) (lf 1810525) (lf 208915598770236)) (node (node (lf 87650737709102135901454371) (lf 12080611380) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9445602263833815416992) (lf 7181459523) (lf 3375389)) (node (node (lf 8560081976655523119240) (lf 126459138850916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502125765) (lf 136905372803303) (lf 3359055))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 11363464596172608667668) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 466953) (lf 12885426193) (lf 466953) (lf 466953)) (lf 35738221977629) (lf 68725718556701) (lf 17248952545)) (node (node (lf 125905424130211) (lf 737338) (lf 125905424130211) (lf 125905424130211)) (lf 46734412128323) (lf 127558718357668) (lf 3424553)) (node (lf 7315267629) (lf 12175328513094859710530) (lf 9150666052579048063176) (lf 3359067))) (node (node (node (lf 1679505) (lf 1089594) (lf 1679505) (lf 1679505)) (lf 35737953542185) (lf 121510599237781) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 16107044881) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356244527) (lf 123160269275294) (lf 3326211)) (node (node (lf 1324114368224616482) (lf 136352327729216) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 117111747322053) (lf 131407143297191) (lf 3506485)) (node (lf 7449485359) (lf 15906480331) (lf 62129722712165) (lf 3424613))) (node (node (node (lf 1695879) (lf 1089642) (lf 1695879) (lf 1695879)) (lf 106115288703145) (lf 136904298930377) (lf 1693419988264484920)) (node (node (lf 6509830173) (lf 11275157544) (lf 6509830173) (lf 6509830173)) (lf 11806208975238779502624) (lf 123709890961569) (lf 3162383)) (node (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 127007486173379) (lf 66527500754985) (lf 3424579)) (node (lf 62125695688745) (lf 7449731143) (lf 110016382146554406048989228) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 62128917192777) (lf 132507192058063)) (node (node (lf 10182981059645553156100) (lf 1106026) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 11584834533905444192282) (lf 53332555816989) (lf 1711436585126035516)) (node (node (lf 1351717) (lf 14228570196) (lf 1351717) (lf 1351717)) (lf 5570601027) (lf 57731139018789) (lf 3211553)) (node (node (lf 1400875) (lf 15301836900) (lf 1400875) (lf 1400875)) (lf 119310502109321) (lf 136904835915945) (lf 3342673))) (node (node (node (lf 900799099506311300) (lf 1106053) (lf 900799099506311300) (lf 900799099506311300)) (lf 103366442524836) (lf 5704933443) (lf 13577312605488510795824)) (node (node (lf 155035032059931) (lf 14227767313) (lf 155035032059931) (lf 155035032059931)) (lf 68723570810925) (lf 123160135106764) (lf 141303956250817)) (node (node (lf 125905692598437) (lf 868410) (lf 125905692598437) (lf 125905692598437)) (lf 55530505183301) (lf 57731273482279) (lf 3162411)) (node (lf 90673421238059478307651620) (lf 13691871426) (lf 9150666052578913616040) (lf 3277149))) (node (node (node (lf 1417373) (lf 13422862408) (lf 1417373) (lf 1417373)) (lf 66524279119913) (lf 990910679573102740) (lf 974947)) (node (node (lf 14832378013) (lf 1015825) (lf 14832378013) (lf 14832378013)) (lf 12953575607) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 100617059377319) (lf 123158724870216) (lf 100617059377319) (lf 100617059377319)) (lf 7822338331541218279556) (lf 127558852591782) (lf 3522875)) (node (lf 4228243495) (lf 14832738501) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 927837191354318982) (lf 16644087928) (lf 927837191354318982) (lf 927837191354318982)) (lf 864792845495992488) (lf 136354476007624) (lf 206716307046456)) (node (node (lf 106113677910173) (lf 12215287860) (lf 106113677910173) (lf 106113677910173)) (lf 106115691421873) (lf 8302034753247350751392) (lf 3326223)) (node (node (lf 89464347790445215167578120) (lf 15301640282) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1035941177349128326) (lf 62129454227497) (lf 3227973)) (node (lf 62126769446957) (lf 14027448519) (lf 131957302001836) (lf 3375473))))) (node (node (node (node (node (lf 141841429446660) (lf 3506545) (lf 141841429446660) (lf 141841429446660)) (lf 132503030849709) (lf 14966972615) (lf 62129856929895)) (node (node (lf 663569) (lf 11275395112) (lf 663569) (lf 663569)) (lf 34638710399003) (lf 51133398212635) (lf 140754200363224)) (node (node (lf 1008894837821505680) (lf 12080332852) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 141300197744817) (lf 6913040483) (lf 3424537)) (node (node (lf 101716168335525) (lf 1015898) (lf 101716168335525) (lf 101716168335525)) (lf 57729796874249) (lf 66528037642281) (lf 3408201))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (lf 33538661834773) (lf 132505178595533) (lf 16040911023)) (node (node (lf 954848892909928580) (lf 11275477032) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723839311931) (lf 68725718605853) (lf 1958079)) (node (node (lf 55528357437477) (lf 1491050) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 13134568224772871192612) (lf 3309861)) (node (node (lf 58827831861283) (lf 16107044970) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769480) (lf 136904835899593) (lf 3490133))) (node (node (node (lf 368645) (lf 11274616837) (lf 368645) (lf 368645)) (lf 105015777091751) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 1946378261) (lf 15033573472) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 6510338139) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681115943859833552900) (lf 108203214782563847118798918) (lf 3522863)) (node (lf 15906218149) (lf 7315529805) (lf 61030076801099) (lf 3440993))) (node (node (node (lf 647185) (lf 15033171973) (lf 647185) (lf 647185)) (lf 8120639529) (lf 778323) (lf 679987)) (node (node (lf 14966595743) (lf 105564391079976) (lf 14966595743) (lf 14966595743)) (lf 864796144030826654) (lf 123710025212113) (lf 3326217)) (node (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 66527500755045) (lf 3408193)) (node (lf 12819243183) (lf 5436465227) (lf 68727060930661) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 106114751766697) (lf 1712209) (lf 62129856897071)) (node (node (lf 1712273) (lf 12886007872) (lf 1712273) (lf 1712273)) (lf 34638576115739) (lf 12765570287955624935450) (lf 1153058409375531192)) (node (node (lf 3422855203) (lf 12080463924) (lf 3422855203) (lf 3422855203)) (lf 9445602264933595545760) (lf 7181492323) (lf 3162395)) (node (node (lf 101716168335497) (lf 131956428636256) (lf 101716168335497) (lf 101716168335497)) (lf 12101532530700077023240) (lf 136904835916005) (lf 3539273))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 11363464596172608782356) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 466965) (lf 1491089) (lf 466965) (lf 466965)) (lf 68723570860077) (lf 68725987057741) (lf 17249018097)) (node (node (lf 88255274378863047984037892) (lf 12885426234) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 129757943210180) (lf 3309863)) (node (node (lf 3020251173) (lf 16107143280) (lf 3020251173) (lf 3020251173)) (lf 58829979639883) (lf 136905372803241) (lf 3424599))) (node (node (node (lf 9887797121271134814212) (lf 1490949) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 104465954168998) (lf 1531270608053633044) (lf 141303419347153)) (node (node (lf 4093878293) (lf 15436226662) (lf 4093878293) (lf 4093878293)) (lf 105565801250972) (lf 1576312652513886286) (lf 3252619)) (node (node (lf 56628003282983) (lf 126456722931776) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 108203214782563847118569510) (lf 3391797)) (node (lf 3288719403) (lf 14027432139) (lf 13355938164705535279146) (lf 3539297))) (node (node (node (lf 1695889) (lf 15435874309) (lf 1695889) (lf 1695889)) (lf 106115288719529) (lf 123709622493385) (lf 974951)) (node (node (lf 999903581619609754) (lf 123156577386536) (lf 999903581619609754) (lf 999903581619609754)) (lf 35738221944865) (lf 141302345490641) (lf 3260685)) (node (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 12027736546106405347394) (lf 62129454243913) (lf 3522881)) (node (lf 16040583343) (lf 5302214727) (lf 68727060930605) (lf 3457387)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 53331750395977) (lf 13503521126143398363182)) (node (node (lf 5704491029) (lf 15033491552) (lf 5704491029) (lf 5704491029)) (lf 11584834534455804051482) (lf 53332555817045) (lf 208915598639164)) (node (node (lf 11208532131) (lf 1491002) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 7181459491) (lf 3490077)) (node (node (lf 8560118005452542083208) (lf 15301689444) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311039013063) (lf 132506789404873) (lf 3178833))) (node (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (lf 103916265447573) (lf 8855446076609906966672) (lf 13577312605488510992464)) (node (node (lf 2214764553) (lf 12886089792) (lf 2214764553) (lf 2214764553)) (lf 68723839311925) (lf 105180088500219139439820828) (lf 17248952513)) (node (node (lf 99517413499043) (lf 15033172026) (lf 99517413499043) (lf 99517413499043)) (lf 55530505150531) (lf 129757741613220) (lf 3457321)) (node (lf 4094009381) (lf 12175328519691929477186) (lf 9150666052579048063144) (lf 3391835))) (node (node (node (lf 1286277) (lf 12885426181) (lf 1286277) (lf 1286277)) (lf 4362543157) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 14832345243) (lf 16107315312) (lf 14832345243) (lf 14832345243)) (lf 174826644299822) (lf 1843297) (lf 3350935)) (node (node (lf 1324114368627269666) (lf 12885917760) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 125907840344261) (lf 130857454854342) (lf 3522869)) (node (lf 3154468903) (lf 14027432133) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 1433759) (lf 16107044869) (lf 1433759) (lf 1433759)) (lf 136902151184565) (lf 123159866671304) (lf 206716307161144)) (node (node (lf 53330676293661) (lf 131952670539816) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238511067168) (lf 123709890896033) (lf 3211535)) (node (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (lf 927851487757353094) (lf 57731273269289) (lf 3490115)) (node (lf 62126769446959) (lf 7449862223) (lf 132507057823949) (lf 3285391)))) (node (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (lf 3557187619) (lf 101553310987325458780586000) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 16107233392) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 51133398294605) (lf 2105535)) (node (node (lf 29139809902627) (lf 1491034) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 59930162274341) (lf 3277089)) (node (node (lf 25841543503907) (lf 15435907174) (lf 25841543503907) (lf 25841543503907)) (lf 8560262142083443769540) (lf 128108608430249) (lf 3375445))) (node (node (node (lf 237585) (lf 139269) (lf 237585) (lf 237585)) (lf 103366442524820) (lf 745555) (lf 13577312605488242360368)) (node (node (lf 155037179543579) (lf 14228267092) (lf 155037179543579) (lf 155037179543579)) (lf 68723570810909) (lf 123160135106716) (lf 141303956119745)) (node (node (lf 125906229469349) (lf 16107044922) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 61029942616135) (lf 3195179)) (node (lf 11879686309) (lf 5167996997) (lf 61030211084363) (lf 3318163))) (node (node (node (lf 1679517) (lf 14227767301) (lf 1679517) (lf 1679517)) (lf 8120639541) (lf 120960776315028) (lf 974931)) (node (node (lf 12684861589) (lf 1187964) (lf 12684861589) (lf 12684861589)) (lf 12953575599) (lf 1585320401457348640) (lf 3514795)) (node (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3277117)) (node (lf 7449468967) (lf 15906480325) (lf 59930565189709) (lf 3408231))) (node (node (node (lf 1187857) (lf 1015813) (lf 1187857) (lf 1187857)) (lf 1116994424628740264) (lf 52233044189259) (lf 141303956185305)) (node (node (lf 123705863954589) (lf 12080070708) (lf 123705863954589) (lf 123705863954589)) (lf 106115691421857) (lf 9445746397716005191840) (lf 3195157)) (node (node (lf 89464347826474012186542088) (lf 15435874394) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1646665) (lf 66527500738633) (lf 3342661)) (node (lf 62126769446953) (lf 14966989007) (lf 131957301805228) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2477936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c127827310f619b40118a4f109608b429ec74f0db2206c33b41558006213c423814914b2000c427884702aa052452a41558166000c528866d0ac6213c4238149008a20fc01180210002293c42582310e9a1b8c3ac87ab101614f40aa886f0e521cac36386cb0e361c4405e80bf087e28ac26684c70da203ec0eb82a1052914f6336853d0cd210fc4314a51909e211c0a48a5114b321ec52bc273049929464278847029219b45288a55949e212c10e885294a3008c0108a4f14a2212a3abc6e10ead294e10a819894a319e440d882f0e9e08c2527c26b0499293636f87a69497113c524c7d7100a1e92523c231148b1e9c521c7cd0ea9290641787a0947f09e43464a3d93d61d4a51dc13f047928e62a38a3194262062513c81d103e200250cc49b0d2d285e1b385468e5b141c29244678f1605ce4028820800702cc0b98003109e1cb443d814908ce214a3cac42d0a01119e510884b08ce08743a686e30eb2285c42b82a10f29285e138824c8f2b1e3414a479388e21a1a3c6c2d304a11cb62b181490b0e15d443b874110dd1bde40c86768da320fc000806902ae1be42afc8170e5908161388688800705cc0a480b30046007c427800310f608140c187330db21d3c42984679442212c1fcc0230042087411842058292213c51881d11442212c02280230042000410286610cde08c40ab874d0e561b8c36587590e2202f45178294840b05244278a3103a228844258045107e081403486f70d961c4405e821d145e289c14a83b78dc61d62102c85307ca081442b82ef05da2884425821d144e20e450b4205908220ec138824f05b60b6403e40038166008c00f866d0006060c024c7370dba119a001c85303a2213c0b9883b108200740b7803b01660124022883f004a008c010801f000601a437a86f70d8e1b2c3cb87110cfa02fc40c881b104210fc37186d90dba1d643d087d30f16081417682ef01f207fc14a886710ee108c3328391089e149442d885f10d610c4237878c840b052451c40038abe000c33682ed05de19f440c86e30eb21eac3ee82950cca199c51140038cda000c37188190cf1011e134824c800707440248047008a20fc00187950f561f7451680bf0e1e1c4438986c70d961b4438d87490e561e4c07d8205143218341db83f88abf0744336884f02920114000886f02ae1cac36587110cfa02fc40c8821087e133437186dd0f561e2c2368a1b06c2216c51c81ff10ee165c30d855e9473215c51bc2dd04a128d6138868a94630b4c176824f04e2215a517c2ad10fd285e0f880f10eb20a5414f82ef10ae09c435983148f1b168c39fc3590751150e11587388a83163c3434467904219e2149c38d04571b7c3c64173829202cc011802103ae285c1488293051605cc39f884f1462158c29e85770aea150c2a0885b10f62884425822b0e9a1d3c37186d90f56202c3b38a2f08ce19a2517c46d0872217c5178a3388e61a1a518c84f142e0a2c14980b30046008400f81830e661cdc36c86dd0e9e2084115884b1442270443d4a2386da11b41fb85468e7f05cc0eb8a1705160a4c148814901660114012802300420004437884f02ae1cac3658711017e10fc39f8563144621ec510884b04561d3c3aa86d90dbe1d9c3d3844f10be28bc344868704e211c442b80f910cd28be35982f110ad288e2b1858710ee1d0630d85588e7f008c010801f03061ccc39b86d90dba1d3c410822b1446212a367c2770d7a1a220b9c1d7142e0a2c14981490166011c022883f000205cc3a080bf109e10fc367866f144e1b8c3d5880b145a01a437b86cb0e7e06ac2878668945b19bc21f84cd06da11b2513c02300421d3440c822b1096288433c887a8d9f213c0eb8149107e00040ab872d0d9e1be403483e5144d28ae2368a2986c21572513c8411076094417282e300f9289621d844e943b16442ae4a1b804a007c50d474182e6075c0a480b3008e20fc00087110e261b2c36886f70e561d0403481ab143a212c4278a190fba1b8c40c8a23944219f443d4a2184da093250fc6bb0d0d28760598023004208ac3a686e30fba286250dc38d07d20e4250cc00102ae19bc1b6850f0c22151a50bc047008a000405e81a90e261fdc3a04a15843a0ab41164a1390721f72508c33f0a49283e2838522941b0d6c22b824305920b1c0314a0b887619a2504c791104e1de2503c5350a620f7c2fc8062940b14d429883df06b927e620489f89407189c204807c940314242ea85cc93ff056c2ce855c93fb14242ee85ca93f720ac3f4c8390fd127e60f7807c93ef181c4c549f58fba20e439849f38fa620bc40d49f1813224223f1c8050fc5272e4e5800693df024c22649ed823a14da4f5c6dd0fad279e4f387aa93b3048c4ec46c98d92001a4f4c6d90f4211324f3c6e30f3d279604c822e93b3001c09589d893c71bdc4f0c04f0dd71b2c37549df8c0e15224eec6c70d8a001a4edc00713b3013c36289d7904e1ba24eac7dd0a8d274e2b6867293a3179c4e7c2b70d2927363378546939701a436488290ded272637b8068938f1a4c4e2c6db1061270e2b689c18cd619d24dfc1610ab926f62bc86748cf719b433d49bb84ca19da1fcc36d099610541fc49b9827e14d24dbc90d0ada24424dac9710ada25d24d9c9b31336268c2b289ac936726cc4ca856d133126ce2b385791341) (ReplayFast.packedGroup 6 0xa4e149870885eb107427142938526299c5108ab10292094c130884702c221bc538887f0cde0b4c33f88411076007442982a71542217c239803d10b60da417a86e30eb21f7414b86650a9a1abc2b7887685eb009400f87650f0a0bd41c681f10ad2066c09f886a85270a4c384c84b04ae2ac2149c2530d1a2884149884704c22ac2149c563004a007c540859d10b621bc337829285df1f7441c87848313213c000818905de1c2442b8a1b109609c4429821d00460084118874d0e9e1d5437186d90dbe1d6439987870f4e29fc0a4824f05a628bc14b4a1b909e062417787090f272b0c42b47098046008438480f910ce11c442f8a6b109629bc3d386df0eaa1f5a384c021003e02e438486dd0e6e1e2c3c98aa68da310fc263848c85df213c3688a1b153a212c0118021003e1a2c34382730ac6211c17781830e661b643a787d795a608d2177c5630046008417781ff046a21dc3a985950b421b74437886b0fae1cb2368c84f0da2286e51a88568da3007c01080b90e121b743c58737109e0094011868b0d0e2ab4139856310b6211c50d838d02fe060c0f983690da10626538884f03121a0c56a8ab1003e008405c87070db61da412582d3155d06260c48ad581f22ac20c4cab1003e008405c87090dba1cdc38386db0ed2213c0c48aa790962a9c569c2b710fd0626011801f14ce288413682d302921a341798563053e05fc11e8189108d2b461698a66959f1e8441787c4959b09b43464acb8bee018a564c82502fe1cee370873a8e6b207c39a4a77957a1a5a143ca4b14210006000884f050e29dc43d472d804a008c3964ac782920942560c3590a5d29de53b8ac110ad2b162fb865a95832b0412f884b15870b740b94ac18cda008400f80b90e161b7c411867694ef008400f82650c6702e438586df104629d2143c001109e18cc1698a6710960a1c53b8856957b27143a8428784ae2a9c14388528c67213c000863304a62af455acab510ae2afe16e824a956b094c012801f04ae0984425884714420584344886f0ac616cc337885b05272ad41b482930fc92af631986b310ae095c4258abb8d3e299a550c4ab154229ba55cc9c50f452ade2838546956b158c0a481610b6616a4437885b10d60da4559c5070a992896537885e8c67008c010801f01721c1c38486db0dba1da439b878b15661e4c4258aa7053e18cc42b827105ba0c3412781f1029228943444a7382c215623c9c0250046007c510826d02921a242b18a7302fe1e4c42d4a6b944205245354ab3955e2ac63598856955f0bcc319c63310fd2ab60128023003e1a2c343827304e2158c2d6859b0b4e211c42b887710de21ac0ff85070306149454a87329557102432c4aa982c2293a553c0230042007c05c8235152e1c12552c1eb00f92a8e36d87c695431e9c34b86df10692a7e2ca8686953b09b43454a9b82922882539c023003e158c2d98a72953309dc3454a97905e1d3a54ac82f0fa52a4e4118a918f9a1c2a547ca130f852a362d6868695170d6429a4a8986aa116a543c9c3150b1b6c40e470f904e1c3a541c81d103e1da2540c5b3147d18ce1538852800302cc0008857109e0b743194a7f804a008c00f8a6f0d121a2c42f856308e605fc42d8847071a0da4530886e94fb11cc3464a7b8bce15945074a79903229d2319c857109e18cc43d8a7784e2092a512c18d14ed18ce427885710a621fc011817310962854176c74f0db20bae40d8a748003213c00080b30c660bb41758a2494ef05e44234a2585a6008c010801f144a29d443d8a67109608d43a786d90e6605e44238273049529d63368676944b0b4c0118021003e206c41086d90dba1d3c39b823502f22894425463381f2219c42780010166008c010863310f621fc5388a6b109629d415b823494eb008c00f874f0eaa1b6436f87330f4e29bc42f84710d161a1c139856314e705fc4234a718d62219a537c025004229a2535c0250046008400f8a2104da1a2c344847108ea158c42f885b0872113c3d086d90e661e1c0bf8793871a211c1b4816110dd18ce3c980f910ce213c00080b3108220ec01180210cda0b8c172885300fa21fc15386771036207441086d90db61b743a7882d0ed21e2c11a869505e2212c2e981f10c6621dc35a8621085a195a319c5d3004a007c53586350bce18cc423839110d6216c09f85ab0a6129b61ad806294d7008c00f81ff0b0e05e4022867c8f2702cc000884f01f21e4c4334a698872113a533c26d04952996153869694b71b7439b47938046007c52d887b0d62092c431887f10a609b4139884b108e28543a787550db21b7c39987a702fe1c6c2b1879310bd298e334874d1072202a52dc66d14ca092c43f88530cee207436d876910361b64416874f00460a9c50a869514c60bc442585d310ee07c413588470092296c2b1886f0c36194a532c6b50cee21dc43f881b103a1b6436d874f0ed2214c531c023054e2854178884b03fe28965128846869f0d3c22d4a618b3a297e13d868894bb12ac2284a5b8cd615d40244a598d2e295640d8a51905e20b2515c6d9105a1a5a512c26b049520fe35f86868e3700940108a248e2309dc344417384d2092a0aac6b706250126011801f009205fa022c1730e6d000e10a8314800302cc0018155109e211c0a4804500020b4c0ee81530e561b2c38880bd051e)) (q (ReplayFast.packedGroup 6 0x2ca62b1808d011215f459488a68f4319ac2b386728dbb05d436c881b0db91e2e457866b119e094c13188a7011a02240b081908e17158c33946dd823a1b72374c2670cf91b7604680890cda1b7445386730ac6066c1298a748dbb1604339454b892a118a0bac8d3105a05d414f8b4482eb152c4538129115604741218b3d11b619b42a588a70b022d5c129867910461b7c38588210dba1e2c3d081291156048409387d311a61424420807f012622bc13488b702ea02e407c80f3118e11bc45d8b4b000e1b1436386e9009e177c5acc33d0a412d2e1998363071905d62a588a7025222ac5ab88d3167a236c3d0866d0b02094c33c8093115e09a445b881d0db61da40908127105a20343e98509108201fc01b8175016222ec23788c716960bdc5ad88df16b219a4374844113b92d7626388c296b70a144594b598a12177415d85210d260f240274b578a96229c09488ab023a08f414f882d16ab234c5a2cb5111bd1e8646987a10a96229c0938121167a1f4c46d858111be22fc5a684390a12210403f85dd0a420ce45a2844d096a276a5a9c495065e118a5a8c5dd0d292d3e21e89da969b14242ef83410a412d2e13380f90cfa207441186db0dbe1da438582f902ea02e259ec54b114e04a445587d30f42047459e8b25169622fc23988bb0b06234c2848b330a412d2e21c844f1693024c1204b47919e2cbc46b4b45908201fc04b89da968719bc4678595165d2cfe56188ae967b152c453851f025222ac416811d115e09b411e829f0d2a237a592c26d115d152e08e808d0112152c4678b3d11b616745924b3d8a96233c3e9811d11a602340448b3d167e2c925a0c5090baa15e42904b3f8a12158c2cc85210baa235a59ec54b119e047404680890a3a22bc0b081950322167c129826f04d622ec33e88b711560cf4199881d024604ac36d8769108201fc00386c50d8e1ba402780f3056a1e341794b3b8c12275a59cc0f905f1278e07b89d793c601a2394c04f13ae1ca2597c08f011a0154029861b0c021952596c1b703620be2592cb150329152e46985090a96235c2ea86070aca1f4c08e8521164a236c335867310321b8c3ee854902162cb2592c32f0aca14ec59288bb067e22fc23888c713ab0da420e86370ffa20e433789d4964b023c046808900de01b444285b3032a066c59283a2965b210433586731032207437186db0fba20042a485470c6e18e418c83e90d92074403f89c88a9720b43d0811d11a62cb42a58b2f11561adc46f88b70bba273a597c8d3165e2cde13588ae965f142404680890322066c0a4867f0b62236c45d866b0ce6206437187dd165d2cd613c819a8a971e844698b2d0a962cce2ee88de966302541174b2d823a023404485630ace15a428e819b11b622ec13c8473115622fc595c09914d1152e3e9811d11a614242908b2b11b6152c4578253011a022c1328af9116d1b2e07c84e28a97234c284811d065e152c45d8b2b11b6270440c86e30fba19ac1998b2d0d962cbe1b4854c8d97184c085816f1082054c39586c98d961b22596c66b0ea92cae04680890b5e2ca60cd8b2784e622ba2a5c53b011e0234044806f00da22142d88659032a0e8c0cd860502920d84129854b0fba1b8c40c89c111b62c96139816d00320df2591c259043a0a841164b21813208d258fc16104a12c76374804e9637097c53a4b19938e207258bc199162b05844574b1388722c4604c844c961f19b43394b0d8b3e2c2e13388a6961315fc583c33f0a412c1612f86769607292c2904b0186d211b257fcaf9115d2bee57d882295fb20d457dca4d08992be616e831295ef0adc34b4af5867e2bce2908a4908952bc60d181a7091a122c05d83b1075a276a577ca3d0a452bb633080990252096c1184791904e1e42166c32b07a20d7a165c2cd00ba0b2a562c42f15892bae1378ae982c20662573c3db07ae14ba572c61f02c61562571c26f04912b861f0860095bf0f741ae4aaf955e2b7c474857d12bd2b7e2c4857b11e12b7630f865895b7186c4674ad980a6015404786010cb52abe557899895af158c015802d10ba160c56ac53510d92b4e12d8ab5806e02e2558c21d122d2abe4b2858311ed2ab655689610b0623ca556c5690ad623a2553c3730aad2a8630d855694ff165c2ac4a7193e619ca535c8050f1529762e9852e945f131c26f4a1b90e6177443549f59482206a3ebc1490ab11ebe0a4824c8f571b8c3d5846c8f271b8c3ee854c8ecb207c3d7474f8a9a27d40bf473790721eaa37ec1ff03051b5e50987d080931b5c4374001800221ec427804904be09943c9884a8daf1cb44354049800221ec024884f10ae29d416e81731096008c010801f1036208441186d90dba1b7c3a787370e1608d405c829f01e2092c128826f0292211c0bc817f03e2161c36b83108093213c000887b0cda008c010801f0cee206c41186d90dbe1d3c3d0882d0e1629bc05c885f01e203e443386fd00921f5c42546fd908220ec17282e310a61bf403e47598cda143c2b6875586d2151a37ec4d10d3e21fc43982a70d2e1a5424a85d70a0210b443b4049908220ec00e824b04a209ac0a48847007601242c3858b0b02158c43b885b10d611bc218873e8daf1adc43b400384ea000a149c025004229720c4c0690dae1bf2000c84f0002062412980b305262ad2384c2ad052d) (q (ReplayFast.packedGroup 6 0x1cfc45d4bdb887e2c0239fc08f01121cfa5ecc80510052f5e1b4841d07112f562638b8297a719cc4fa844a97a316445604bcf8b462b025e6c5a10cb52f2609f8a438b2614d23d3c7a7148608ba5dec5d5147113ce5de805500a213cc46d8471098513ce028805509e6130a36ec8d30baa1b7451cc5090a451be637c806889e72ef4279849508de28e446f4bc38ac62f0a5b4c6050c362e7c5b44a39917619b4047808d179228e432c86570ac6174c5e5cb190ce52f2645d866d11ae2f1c4694a398c0a19b430d8b9f119e15cc1b48a390ce52f1e2c28b7914aa19ca5e2c58d0a5d2f0e32c857315b52f0657f88b6977f0b743564bbd80a201542604bb78b1619f2551c0f909be2a8c33e4b6784ce2d9c45347cb8f9a1f2a5bcc5d70d252cfe2ea85228dc727ec2e646db9036270a36ccb3f11b622bc36c86db0d46299a36dc8af0db22cfc46d8b7900de01ac54e847109a91b6645588b311be2edc45b82b7115e2cfc46d8b790dc6235c262849514ca087441688310db21b6c3b387c50ea22e1c463847109d21a2c1298273045e229c0ff8bbb81560be25dccba509bd2ede59f8bb591b62e844574bab8ba614c25d0c6b3011a022c16e827106252cfe5d088b7167e2eaa575caeb114d2eae24a88ab1756206c36c882d11be22ac5d9cbaf11652ec614f8696975f0ab434b4bab974222dc33686e311ae02340448a7504ba22bc45386730ac615b4575caeb119d2e865d688df092a2d0e53288b28dc7131424a86e309d21abc35b88c711b622dc547c66d16ed1b8e46f8b79098a12545d188b7115e2e8446d8a8f0ac616844658bab0d2e20ac37187dd16852eae5bc88df053e0adc455826d153a115411f4a8f811e023434386890cb211cc23882730c0a186c5cf88bb118e229c46780f906d215dc33784df151e151a5d0c8df011e02345d586050c362e7c46788d31742196c2e98693175b20b436c881b174f099453a4ba18cda158c5d08ba69757023c04686590cae174c58c8ba697531b644168692974f158c5874ba19032206c37186d90fba20b42a3869306d22e825d2c7370f852e8e457808d0116014c02882dd06260c4413482d09743177445d85a311952e7e30d88cf0a1e234a5cec9bd0bce2c625cdc8390ff92a1e543883097331cec0c14b9789be1a5c5caca510f892e4e3038b918a1e151a36fc6df0f952e3e39a87c6971b0cbc2304b8b8252283a5c4c5950cb12e1e07c84de970b02641184b83883a136a3f0c81f0fc12e06094822d147a28425bfc09915f619e236fcb570dbe201a5bec7ad105e20325bdc7c509bd279e337843906d20cfc23689e708952de602a805109852bfe046808b04a62bfa5bbc26501f219dc26f8aa3954620725bac1ff03012dce39b881896e3024c04c823f11552dbe0ff863896db231c5adc4ab0d252d0e2d68b431175295e21c844a8fa7295c46988df0bba1f4a593c4ab11bd295e28c8563164e158c46b857d0aca295a5a3c08d01122cce1398ae8964f1abc5978689119e15ac5ad4a57919e229c5938a56962f11ac4534a57811a022458b446b915e08de0b08a568153024c0ba8519011e023402a805300a2211411b8b3311be18045a388db0fa6158c235865b11ae15ec2be88bb114e11cc0548b6b84f21a22235c8d30a1205d423588c716da12ac5b54b6d8d2620c436d87a30ede2dae45f8473117615ec5b747d391a614240ba846b118e237c29187d10fa61f5437186d90db61f743ff883116a21a4c06984ab095e22fc23988bb16da2dac5b7c6af11ad2dae420807f16d52db6469884100fe2d0c46b8b6b883a2d5c31b81d503662cea363c6c70dea01a25a1c05500a6146430088d30a12023c0468ad90cae2d0c2ca860516d31d544674a7194e2148a5b3c08d0112094c58b4b4791a6142428c8b670ac615e42b38b4696cf023404585230fa61b6440d867d04a6099445788b705ba0c2a5aac5790cfa27cc2914b3d82ca2882599cb3311a51dbe21c844c846f234c5998b3d11b60a7c0498175046e22ac12f82ed046908de14f88d30a1208ec11b876f0a461f5436d883116a92d8e132867a8edf023404485630b02066c45346e18dc21dba59ec29f012605d446985090a32237c2ee846b118e19fc45f847311762d4441886db0faa148c2b1857b0ad22d1a33fc43909562d94226446b88ea11c445d88bf08720cfc525852682eb234c0ba86d90fbe1b7446d846b0cfe2d8c59e4b6595721a6a59ec509023a2cf44538129115604740298051059e08f25b1c6dd11b62d8c592cb2511552d8e0948b5b964e229a33fc6dd11b619fc13d8277114e04a4455467f8dba236c33f8b458d661a2233fc6dd11b60234045867e967b02340448191033605242b185af0b3a235c4ef88ce88d71b7446d811d011a022c044846b116e2ca44558129114e09ec0cd867f8cfe2bfa594c277165127164e287d49653023404588af05ba1acc189446b96521b7446d81750db21ffc3c38767023a234c5a288d70baa2d6c59e88a7025207fc23588ab117611d446380f904c20be4457829f16bf09b411e4b3d967a22ba5adc5d516be22ec23588a70b3a2d6a5b0c41d0c6d2d7e2cd8b5b8cde233a235c1ff16ae231c23888bf067e00dc235838c96af10743204b458dba236c28c8b42967b0234044827303352ca636e88db023a14645948b4311ad) (ReplayFast.packedGroup 6 0x21243df47b790aa1eda3dac8650f6901f6422807c8f6721143d9479b90861e6a017c027005d1d8e00e87628077009c01d403d804e00f201cc081007101f641e807c8027004c03e4011802201f2007c00f00f9006e44f801a903f224c00d4817911e006a40ac88b0035204e451801a9023225c00d480f9142006a406c89d0035202e448801a900b222400d47f79136006a3e6c89900351efe443801a8f6f223400d47b5912a006a3d9c88500351e6e441801a80e701cc00d407180e2006a019c033003500c6018801a805f00bc00d47639076006a03ac0750035013e3b1804e800f1d8c00346e78ec61b9a034c7bf00d11b4e3df86d28dab1fdc36a47778fee1e6a366c8170d991c9640b87248e03205c38046ff90521bfa39ec8270e791c8640f87208e2b207c38a4775905e2032193c82f064d1dce41787b68eb720bc3ad471990721c6208ac83902291dc641c87b483c71dc40f146f38ee21bca3aec7710eb91c363b8870c8df71f3437d46ef8f9a1bba3a3c7cd0f6506f640281bc8cd320543344745902619a2390c80f0cd11c6640586688e2f204433443278ee60c9a38ac775064d1bee3bb832683c71d1c0f141bd8e8a06f208ac7210229035638a80d48de71c6406a46ef8e2e0352034c6fb00d1013e379804e8ddb1bb402746d58dde013a003c6d5000d1b4e36980068d9b1b340034a8b8ada158c2ba88f7027e15cc5458964941714245054a0d805a28325c0c5831701300e2f38c028daf141c36b4af58ad22bd2511c66f14452fd62b78bf496ff097c5bf46c580461b1261bc507186d2b660468ad88eb3181c3ac4c898b52297a5c5c56b1715280e0198a028407021410140fb810603ea04ec0210139080604282008263008c098412d804604b2097c023025d0d160128344868700941a14347804a0d1a20fc087083d108e04384228843021c2104039803e00e2617c08f185d2b7e0168ade968f16745a3437d80660df21bbc03306ed0de6019837886f700cc1bd4433811e10ca21bc08f086d10d60478434814b00a405240a78052029a10cc08d0431085e0468216820b022c082403b805e00ea01ec02f0079041e045810693f300cc4fc4169806205a21aec02d06b9086e046821a82db00c40b6416b806205aa1afc02d06bd051e0158146828b00ac0a241438056050a1dcc3d107710b3601682cc990f16a434646c58a0e14442898007025e1b144138722990b03e412b82f2990711ec27d4c818ca6100432d47ef900a1fba63fcc7d0ced28a60a48a288ea3207c3a847eb905e1faa63ec82d103531ee26886ac97230da45c84c79871e0e4418c834698ef12c463ac2bf0d2d31ce04a82bf045d31c6068822e8de3013c3df86f098df10fc2364c6d8ba614da635c5d70d2931a624d896a89f313e432d4c678ca60f6c32c4803900620143e44c6594a21eb23c4c81f0f120e3a625cc4b0c6d318e24d8b788dd7080402786eb0e951df640b877c8ef720a43bd4c6186c2155a62fc49b0d2520b6417882d0d2931762eb897298b705240c84c5386c2314a62cca310ce5315e24a8b7898ab0cbc629c40f07412e6e2d486888fbb2e6c3ee4c51887e25aa627c6c108621962626c63918971a54624ca510ffd2b2e1ab852e8bfb17e456545fb8bf601842fe46f5840201a437a87488f03209c3c04c478a4614a42858342988b05841244c438afa2dba620c4c7120d30fe41887c709621a5c06584de987b132c2718c3b87d211b261cc41d0c0e15bc2eb8636986f19ac2b386751462153261ac241047a037c0534c33927a0a9c4a84a05940a30c60168534985f0f6c2194af58a0e2bd2616c5af16d52bce21d8af2901b20343344aa580622a92615c20b0c461962614c029005a118229cc5a10a71282e19f8a0b0a4227ac4084c238252308c5c54c278a0e14244cf4c25875e0eb40d289d68deb209c37a4c23947a08b21dcc32b077130864c2847312b51b5e2a386d70a412df63348b7d08d9307e014802d08c51fce41387f2983b08741164bf38cde2fca055c4df01561dba60dc6af0d0d30662ee8692982f20b44178c158f8a2e1a4e3c1ff0c811f5629089c70fa9304e4188692982315942904c0f8f0a303601b838e9817026441a8a4d0edd30260b282508e7f11cc39f4c078bce0cfc602c6931572112a3d1c81f0f45300e2bd8693180327142914bff903e1f52383c81f0e0d2ff6359868a97f71af454c4bf9903e1e225fbc08f011a174c32d858d11a617744654bf58a0e179c5834bf388da151c5f8c7e30f612fb65ec876a97c303e41794bdf81f20bda40ec261114d13ce27986d9011e022c02880550982140c5f08bdf119613cc028805509821b64047808b0a062fb45f888d70af2237c24a85e70d2620c440f881d17c619ca5f8c6c10d7622dc13288da97db1b6404784f30116014402a84c10a062f7c4658bed0d62236c2bc8bef8d6a235a5f6c6d9011e13cc045805100aa130428188df17be232c24a8be30d62236c33a8b9d1036235c41786c1105a2fae5a188b697d32a1433e4be782b615625eec5630ae62f725f2c58f0ab12f7e36c808f09e6022c02880550982140c5ef8be38cda2f8635888da97bf1b6404784f30116014402a84c10a06130c46f84950d621ad435c88db11ae22dc4598bdf14ca20c440f881d04ca19d239fc5a70e7d2f7e2b1858517bb)))) (q (q (ReplayFast.packedGroup 6 0x39c0824e05877e0d0a6eacdd50a4120464638011001e2042701c2bd0be61a52700c50d043e1dd26ffc26d04910fce4f083f28fbb1f7431c4dfd855a12841178a4508990fce1f989c89bf7058413981969bf30adc12b875117fe08d411680950cca087c29185250be217cc6fbc33313b5354e35e8d5294db117c23080e314d9277e28789de9beb160433a4465805200b42324df388e228d26f8c32f08b537be1ad8bc49bdb021c0408391117137ae21d848c9bd3026429e4de7821a06bc0d54de58af223c2097c111025d2eae08e8baa9bc7179c31b4de190561dc42454ddf8eba20da6eeca4d0e89376e0fb82f093cb095c4f24dd98afa2ef60948bbc9baf29142274cd388ea334a6eac9eb0e2d374e04380850c7d374669581291191373e5ff85228db3373c045808f0db214126e7c08b011e140a6e6c50f0ee9372e20f8dc9809e1e726e3c493091602ec6e2c49f13b5370e2ea85209b83097412a89549b7f151c331846c9b7b12c415886969b7707ec3204db9855e36de2f786949b6b174c297832f14ad02ae3d187cb015536ce5ca86929b6307540ef81809b5f06e434a4dad8b1e14c25efc26117bd36ae289814d0a91311e3bd89e1024e311a6d4c6e10f9d369e370883a970b04a45c24da588360f2c31b4da3823a348a6d0c43b0895367e28a86cc9b3b0d8c6c84d9b83a606026ccc6091391365e10e82ad1b2b096c4f24d93957a08ba6c8c44108d9363e0fd85ef0c71363624d8bae9b17021c64b4d89887e1dd26c3c43908d91f0e3b887c29b0b096c5988cf113c133461508cd09b0733fc4eb4d8186b20ea429783a507b60ff421b4d7f88e6352a6bac49d1ae935f64d48509133535ee20e8b83019a138a6bcc4190bb218da6bbc35908f935d605d848c9ae700dc1c64d7189c60f1426f4d6f82ce15826b6c32308d935ae3ad876698e308741558c70966308741558b309ad310441b2838e9acf17cc41c4be1854e2f826b2c8ab001e004c0088804969f34a419f85f102422d3c2254d6388762c42634c4ab18d1358610e8d5f855a12845d788310ea227923dec5070ad6149225bc4b70daa1ef229ec53d045d357600887be9ab700444074d59906a1f2c26f4cfd895e33f26abc0b5071d35564e286949aa716841024d518426196a6a7c41109c535361ac85329a970d6422d4d49983a33c46a3c11f13b535161fe86509a871f8c38b4d418a0e2e0269fcc0b175d0cd63638335139134f658e833913b934ee284890e9a73025c05c4d37812e0cd658e83350d9134d61fa846c9a67143428586c8887b10f43644d31865e14d2697c7a70edd34b638c87d10a4534ae0408085030534a619f85830896198c5084d2783aa077c0bd4d25863e1dd219ac43d066a112a691c32f0a6d348619f85289a3f095c4734d1d813608ba68dc0e706213466009800f0061345e01b818099ef14d4297811719ed345601b83909a2716342984d11825214a257dcafb0ced343e197844e9a1b0974678c21d19e11126118866308921492523c099148e2c42685c43d13b90a2e2e8828b091d342646689d69a0f162c4af4d058a2a340e22187749a031b1c3bc4cff893233f620b84da99f704742984cf98a6a14bc67bc1c7028533d6573843299e707fc1784cf1855233be092822c99db060c0c0810b02ad33ae3c0877899d307fc41d4ce7928a09c448d4ce58042008c1184ccf8b1e1684667841d1341338e1338a748f571eac40c4ce1865e047429a4cdf82d2006408b8a0499bb2e945c14cdb8132125c2264cd983e6275a66bc50f19ab0da45f94cd38b4e1a1a668c1ff04aa0bc2667c58f0b4e2582666c40906ed332e2c78556999307d44eb4cc788da31862c68c60998b0ff42194cc385423212660c1f50c7d32fe2ca8688995f049c15181f9034632ba65ec5630a4532ee38086ec997311cc65bc59b0d0d32d6043808309c532ce0a7814d139532ae4c484c712f9230e4618013001e00443da4007868a001c3bf438186460fa42258381078632aa658c7710fd22bc42e64caf8bc206f2656c5070a1a0fba655c3450ef21e044ee851306dd32a610e8ca78e8a2934589478394822c4a1f7c3ef06de001c3c14ca58952328e1a0844a994325b4263896a993f327c131825911c1327e473825d120121d61508874993b264424d898499370ffc20383a69933239c2be8952992f106c20a89d6992b028c164823e9927099c4714c91924e17744914c8f8bfa018c1ad8536991b058c2b04c8b8b2e155a618c40706f9308e4c6849b1301303630385ca815302a446549f7984e177429049d38a12148244bc897134e17744cc48a3805630c2450c41d1819227e0158029048122764fb898c913715f42c3899a9133098447148978bae179c4cb48959312126c4be48939122130422d489188c2038422d488f8f6a126c408488d975e1a4c2f3890a91170ab42f38885157a1a52444c03300621582443c5870cf522160948a149107090411f81c502892206239859b0d1921d610e886584aa04a4116484588e620f62d3868c907703e413082f89073049c507482f89c2200c32048298ad6308a36ec5790db9209e33589d2803721e400d481f90c2207a40bc859102d2056428881490272204409481190d22042407c87d101d203643a880c901721744054805909a20123fbc8710fed1f3643687cc8f7f) (ReplayFast.packedGroup 6 0x38e43df8ea500b621b42bc867d10422f64428889f06c233bc438824b06e601f244fc00d0016002400d81ff00b621b42bc802d004e0e8c20786410baa203242ac00b0012003444f880510a211444058855049601f603e885090ab0164006800b00123504407802d004e10ac1d1836106e633bc3fb445180b2003400580091a82203c60f886110b23a9402d886d10a2009c015857f067e19f440d8a9514822a5c42a8849032e05843fb850708a22c22677cea500b621b442887af186d2e16216865080b300a40158e971d4a003400580091a82203c2b1867d10362a5c5208a9500b621b460f886110b2016443c8b85109216c42cc885d0fee0cfc283852108a328440dc812301322a5c5208843003a113c22886671a160f3468e8b1c970b158c02d886d10860034005801d001204a442a880b0b2e1fdc3de834106722e1410f86cd013208d415982b50dd92e1602d8b8490ab016c43681291086007419f8a111a523444332850d0a160f3468e8cef13b50166752800d001600246a0880f0ac619f44108a5b00b621b442c80590f7e04a40ff817b0292393a02ccea5001a002c0048d41101e307c430800d0012002c31580590fee19ac42c8855043a0a846f4405990a20164013802b1d313506006800b0012204c75d8869183e218442c8ea500160024006889f100a0adc02d886d0d62215410e8e530d1e350400d888b13a221244188e9f17fe1fdc5fa8eac9d6f12ac75b4ebb80160024006881300160024006889f100a307c43088591d7312ac605cc0b15ed3ade732866716213ac626f8b9515ed307e006800900163ac444f880510b23ad44098869001a002c0048c1f1d6e2ebc3db4eb781f220d43e58ea309bd3ad62388eb38d621a2a758c00d0012002c407805b10da227c40288591d4a29d440d8a5110260adc757cb511019152e263854b16ed3aae57b88129d070adc7414ea5801600240068253113e20147558ea49d5b16cc4054eab90a23aa61298abe9d4f12ac52b4ea584ae2162751c00d00160024750c4c70f693a7e4288027005637ee2ce8dfa9d3b0b746224e9b853e12ac34b4e9982c2311474981909d2f09044264e958a261b32749c1e704353a462558b109d1f026473a4e8990622a1453a407d85c60b9403e4e87820a140a73fc271157d393e1268850831b07ac0b5405b831a21f4016802b00b621e42d0853480b718ac016802b00b614da720c1ff056e313256ac695148729443b3418d805a00ac0c688710a6e14d42c6805b80b2016c2ff48a382ce09420c6ca4310b219ac006800b001206343df88a31cfd290e743800d001600240c687bf0cd6228c5218805005a00ac29b85d31c86204a521c851005200ac13482409147094c12e8e4e831b0034005800914861fdc3358e89102e390400d8ad50ce620843f188a30b5621741b4885104de009c015818d03220524747854e9c83214413785a51c813a3e006800b0012181c406418d90a20634571c2dd15c53a3630386389d13002c004800d1d1a201452187f70cd609647444e8d90a200a40158e8b84d60902744c00d0012002c73fc029005639fc14f82431cc22012743c00d0012002c3db4e7f805a00ac6368e7e9d0307747404e85908600744ed4e838226042c1164e8183a20bc2521c02d0056290a73fc00d0016002463f88129cfb0fa42114e7b8662276a73cc49509f510f6421801d0a9a15241fa89c913c20d043de852102420f3421e844a9cef128434b4e75887612842264e738d762a7a738c1ff083a18fa677c2b319dd39be0d882f09cdb16642ac4d47824a351a68ec2b51a3939ae53a8a8305e539a640c8737104229ac1b48b010712131420784fa9ccf16743464e65856e0264255822f0ea2353e4188af6983f307c43444cb8996353a731c5af04f934be04c8d2e9cc300340058009056e204a72fc5e70d3939760948c029baf04a42c18dd69cb7364c34a4e59853e125434b4db7857a36da72bc41913ad14763a286690eea29343ab881b089e08c428e86789cab0264421801d16fe113c06983c905870b0c3afc6d50ebd394e23a885d067e1e9a17dc24105f6090a1d9c31b07650b0636a875f05812b562b1802d005615e456a46758cea394638c88189c9f227c4264e4d84be37a2725c2f701960bc2724c3c3078a295a723ce4505e60334064876e9c8b034c067876e9c870ab463f424f82ba0b641274c1f801a002c00484950956307c40f4b85970a21b2720c027005638fe10a819a95331afc54c4e3d8aae38ee2ae861f02d138e602c8027005638de0cb819b03ca086a6ebc33f142208c43318dd69c6b07fc0bd4d418b4235044364e3386d2273628789cc9c6310e466e8b009c5f03e45898acf959e137a716c2b709ca2e5434e4e2b8bce006a714c5b30d193506006800b001216542d785ad0fee1efc6a0885c9a7b0d0469e4e278e3220aa580c66f1601273630389cc9c4b17cc15c869c947304ac51c460180be01743004bf197e21532711c66f06d215dc01b854d05df0bbc1c74e2186d60db44e547a7887202643d3844e9c3f10c41d34e1d86520df270dc43f0e41386631b8a270ce9385e09f85309c2b07fc2c3863e9c270adc12a81291c1538466218e0f952a1ffa623c41f188e1e62706c2bb01e60be26e5c6950d260aec15c83c51b95382e5ff87510a463826332822c9c0f)) (q (ReplayFast.packedGroup 6 0x2e72004c01d109a00a40158e530011002e01b8d151cfa0e32004c00d00160024409805910a200744268ea504da203c02d886d04d61efc2c0867d1036294475740578be60ae434a40278b0219f200ec009001a002c00e881f004e204c03e80571062273a02bc05710e201f4752800d0016002454282b314ea203a159c05b10da003400580091d3e1efc7098ad708e630a20b8c5790cf901f602d886d001a002c00485dd101900b62cc8a72804f00340058009102e009c004800d0016204a013cea5001a002c004805910a209c4407805b10da09bc3df85810cfa206c54b8d40803b016c43680591d4a2144006800b0012026400e881704e209bc40787bf0b0204a433e881b152a290454b8aed046208d43328667043a148c22681bb0d22395200ec09900b621b4111805710e20164752802d004e0034005800905d2007415984650ea62a5c5ec8a5b0ece206c0b887bf050607e421c883b0dca21a440584750b360ea420784310a96006a00ec05b10da0034005800900fa00743d4875710ea1eda00ec0990872007422746e58b060cfc5258854803b016c436807d05d20164111816f050600340058009067e202c589801d08ea21a424b87b4803b026402d886d1d4a01f4094805710e20ba402c822302de0a0c006800900160cfc405859b003a1ffc399802d004e0ea4207854b10f210c44348eb71025152e02d886d0252015c4388ea503fe15f431f817b0c0a1f5a15ac4750d0d007602d886d108600745208a97046208d433382b5089e0d046eb407d9d4a21240b8881b10462a4403e4171801a002c004885100b209cc4078ea514e901f604c805b10da290454b807d04623474091817106820ce47424171948229a203ec09900b621b4421801d0cce113c1a0833f067201f43728b1d007203cc05c405780b621b47528d2910b2002c004800d10a2016402b826b100a09cc40787a110362a5c0b888610132119441286e110321cdc41087e314822a542b385071086007421c8a23089e0d0419c854b02463a1415a8e4701e60be436481d31391152e02d886d08ca283c11a8de904611196159812b046910f621f84c708d905c6004800d00161ed402c885100ae34a442c843d10d209cc407866b02e110f602d886d001a002c004885100b2015c139880f0f42206439b88210fc6206c54b8a510cd6159c135880502de34a442c85071d4a10f4232846f10ba0da461b854703be1ed40058009001a201442c8843145a1be42af88131d06054a21ec00d0016002424a8eaa80af19bc006800b00121efc694885900b621b4016802700ae21a421e84450872152c40787a1104220644118a6b0e6e1f2c23c80f90d02202c3de846d18a6138a3dec00d0012002c02b8ea110d1152e21e843900ae21a4337800d001600243df8d2910b20164752885104da201404c80f91d2e1c143d687c515a6202c7518059005a009c23684e306c2103c1d08685074510f602d886d001a002c00487bf0ad634a442c805910a200b4014881f087a09b44028463185204a424a847310ba204c00680090016214402c826d100a016c4368843003a37e46a7443d80120034005881f00ae34a43da800d0016002440788690cde21640b8c02d0052152a02bcd2900b2016c436800d001600243da8057103e05c440787a110362944141800d0016002401680290056090c231829f092a1a5c409417188e230a202bc05b10da003400580090f7e15ac694885900b23a94428817100ae1f6c4f58757104219f443e826d100a04a404c8e61046905c602d886d0ad634a442c80591d4a2144006800b00121ccc52d88210cfa21f4136880501323a5a02bc05b10da10fc337800d001600243df856b1a52216428380591d4a2144421801d00ae04a40938121109a09b440787a11036208440c8823104a29043f1873715221b845118171186e15241b5843d0ede128c6e2443d80b621b42b58843003a38840f981e1030202dc17b417180b621b40908127108600740a7817113921b1c21e80971a6e127c4f04057801a0024005805b10da10fc3df856b1a522164283853b00b23a944288843003a1ef4508833910163a1c43e826d08ea201402b809908623a5c00d87ad0fbe07fc5118cb302f53a1e02d886d001a002c00487bf0f7a0ce41a0856b0a0e10fc3378d2910b23a94421801d0f42206c410881914821f8c39b8a231d3215246188e871a4e1dbc4e484a313c13a6602d886d0f42206439b843f001a002c00487bf0ad6141c41087e31446210c00e8cb29d0f02b40bf4c3183f2049c0bd443d80b621b421c844f067219bc2b585071086007405c80f3196605fc0c0812703e610f2340c56b06d20cfc6b9405780ae00b4013800d07520e84340837d186201e47434e9780b621b40948a95152e2e2c3de8235046206ec6f4c2b51bd1394e14f82429c9f03cc04b86f29c730a8410e88289bd3016c4368843003a0f2c6ebc33900fa2c726a0c05b10da00340058009110a1eda694c05b10da0034005800900b22144138880f0cd609a440287a110361ed402d886d0a0e00340058009087e1dd4677c21d0f6d307e15f80950469016602c8abf10a1227e080831290ab04a46eb86651421142e06789da88a30ccc285852480fb007410f89dc80b300a4015805910ba114474b405990b2003400580091a82203c02c88550036) (q (ReplayFast.packedGroup 6 0x143408585229d7f2b7c30c4b4786ca231c75f88bb09e63b0c46d8ba1168e22dc45380f90b06098401b8ec50c0a186c46b88d3083a07fc284863f10022ffc383873514d202e40c188bf012605d422f4ec59d7e22ec76188db168e229c01b8583174222dc1b288c7029215842ac83610b2a235c20e838f17f2200446f85e7138d3b0e76188b705ba2b1a761cebf11763b042bf8365118e052407c867d104a1b8412882d305e622cc15388de9d83094c1338265114e3a7445b4ebf82923aee45786039d76236c3018365118e29fc46b8ebb11b605c441286e104a20b4c16e88b3116e330c07c82f7115607fc52788a69d7729fc46b8365118e2e845a3859b116e229c2ac81ff0afa181446985d50c722024370878d17bd3aae19783a89beb15e428485d514e129fe30d8a7e9baf0e9c194835e8a3f160c01b826101f207fc20e84e30f8e1f2439a8bf917b2060c68a851f16ad35060da81bb05f12fde1e683c709c92fae283854897c7095c75b4bc3828a045c5104bc18bba14245a8852317470a7c08e823c961b126c60c49bb84c637d236cc5eb1639180e5868b6686cb237c30188b3054e1b6446d82650cda0d9463f47c1819a0bca1b2c8df06ca1ad446b85d711a51b6635883648d5711fc2e546038f820d964dd88bf0db211c446d866d08de22ec047808b09e61404262807f00da01ac420806f118610fc30188d71d561614410881914b61cdc580846d1b3a22bc46783650d5605240b088a704ce00dc0bf8ba3030222dc0fa8ac31392359408f86c88d5726ec45f86d9011e022c279850100de01ac03688c3087e131423888db0cda180c46b8eab10321cdc457846d06c211bc45d8b01119e15843558250974705240b088a7006e2dd2301c9bb117e1b64035806d00de230c21f88df011e022c279850108e2236c336846f11761314046807f00a6210402a8bc10ce6206c410881914a2296c39b8ba3160211b46ce88b7119e0d84132861b17ee195c32c85610d261a54301858d0292034c25288a7119600dc6a04bc1811e02345e14b89857612d434b433b89660cec22541fd83ee07f25b8cd53115d2d0e047808d0c362e224ddc8df17c61b644dd866d0cde236c46788af08ea2e8445d88b71bae2dc43d1883116852dc621c8ebe93772f8c75d8b7111b626ec5e08a7496e32f8c36c843911be023c045806d00d601bc27984750a0222ec2628dd711862dc43d68b01119e22bc5f588310f463afe2258b13067e22ac465826d1d7b163c3444beb97422faa5b8c43914822944226844b1cee1a4c197833f053e174c465852f0d0a2dc275dc81b115e294452088df1bae2c4c4558ac317d53aae33985631d551f0635c88b6899f06243e084ce97c7237c6eb8be29d5f0ae42f78c7e9d5b09bc6224aeb811a02242b1856d0b0e2baa69ac3f71a693a8e28886cc97df04e41214be397de2f8c75186b90d6222dc4dd88da9d5729d43398b670ada233a752c5890dfb00dc13086fc9d4710e446f881b104229045288a5b089a112c5898693065e22ac2e985e7119614dc297811d027e158c45386b9116e09840ff80ad03052f2e2f3857917952976349832f14b93a8604c8e9f95ee3a6655c8e749d2f0a9c34a4e8785720bc2742c3eb07ee18da741c5850ce526fe2c989be9cc307fc17c4e558af62c0a3d3c25b0f4d335e2b78cd69ca7161c5b74c59836a0bc24f9c67313e614923acc66b18b21d62723c47d08c138762ee85229bf30cfc45d4df388fa116a6e4cdc9084137a63cc84209baf01b4035806f0942230a6e2c8311b7f2a1458747d58bce1f52602c5d718092cfe4698175167d364652182f29ad712ac5bc4a698af629a26a7c5dd11a5350615a817e9a6f0cbc2974d298842138a693c5250cca08c268ec3a71c3a0ea268cc269047d323e153891698a7085432946038b26180a577c58302522bbc43a4c378b5e30d61398688985317542e54b9d8dc20bc20c6c24d031a092a053c017014d2dde6b58294960f090411e80df160d2d66120823d0a6214d406f83df160f07240314adf83121fea56bc59d147d29b650987371b7d29a62ea8b0694970f8407180628887110c3664a11887619d2503c43108de13ea4ecc59902be15624dec5f116b122263598a6090fb22bc008800f0026205243cc56d0b0e24945e488e290e3085432d46038b32180a436c4310d821412294c025004614a2434c04f0fe217d2430c51b1c1121764de89f316811e06303890e87370e6c56f41fd83fa275a2a5c32f14ea208c3e58a9110321cdc41087e314b6206c54a866d01f2111426b8671011e022403f806d00d62104037846308b6024c23e80b906fe230c21f84c708da30f45bb831906c20f2424e834307461de43bf85630f021b9c1b7854b00710c6618c8d908013002453648598012346242ac009191d01ce004807280e300240384075801201d2018c009006100ce004803290a3002444445fd801217f2426c009186921260048a0680c7002403148439ca22c3a407c1c1043520162f38a0e8faf036418847bd87d627223dac1ff17bd1a7615b869c8dcb0d0419c89d88a97141c15a82b308ca152a159ca0f10720aca2a5ccb3139205ec0da89e088cb053c6938548856b049c159c12113b501f62d682b480b711d465b405993ea113a015c0990dc900a62d7868e803b1afc6f9400d8cda) (ReplayFast.packedGroup 6 0x1adc3498831150a2bfc02940ab906202ac41a45bd81522ca402841558b421b3a029c08d011619f4457826915d60b740aa88d680a3180c2de8831150a014453a88da80a316f441887a306ca231c0548017117e12ac0298051115e09b421c844d01260b3c11f4703898e2e1a301c365118e02a400b88bf09561a4c12988b700aa232c046808910622a1430188db04c6229c09f878b0e16066a301c8b706fa2072054c0a90f4620c42dec017117e0d945b640a980de01b40358d65002e22fc1b288c709562c4a03fc2ad1cb5005e1b288c700aa232c05488db0e7e22ec03f806f00da01ac1be8d65002e233c46188b311a619bc1b4843f098e08742a5c50f16f90df602a88cb0b520234044854a8153005c4678365118e01b4035806f0cd60df46b280a916090e866bb845e86fb0154465807f027e0df400b88cf17ba19ac339881b14a21a5414f8b3704790df61b28055119619c46bb836500aa232c03f813f0ce214d42d5847c802f01fc02a88cb06ca0df42de801706a62f241d08e4700a202922dec37d00fe2c5402a88cb0b2601bc1bb855c8a9704fc59a44f3855a1a52235c13f04ea08f21d0c055119601bc27983a108c60d4c3d9837713fd0e8602a88cb00a20e8422b8bc901490e8602a88cb0b26014451f80a486fb01fc02a88cb0b2601b4035806f0e7e0d6446d8535179204746b2866d16ce2c1440d8a9703bb2854459407f86ca231c036806b00de229c03f88db19c602a640d8a51015101fe453807f03ba233c02a88cb0e7e22ec2c48ec483bb015446585750aee236c39f88ba836706dc0d9817a80ff01fc46d88a706ca231c036806b00de230c24d869310622a14374407f914e077446788af00aa232c39f88bb16862e8446b88b704c201fa0eec365118e0154465873f117600dc1b4837d11ae10743c481dc86fb0154465837d16e222da1bec0551196168439f88bb06d219bc047808d0d5e1a2432c8605173e151c3ef8a51139e2c920eec80103b90b162c7868c83bb0d944638c3911a501fe1b288c7083a00dc03f884101f207fc4e38801100e202439a8bf90f961b840c081831a2a0e3c27284e305f20bdc70681dd036e0f241f942038ebe0b120bac2b71c2620c434a405591be353c1b288c700aa27ac419806d00d601bc054cb4f0d25015602a88cf0a0e11ac46b88df015205d435788db0cd6159c6a78a7082eb237c6a78cbd0b79030e17982f903a6080a054c17509e6237c46985dd0a9611ac46b8055119e141c28c808f011201bc05488bb162e030c2de856306fa1482061c8df0bba11ac46b8055119e141c35786b711b622dc33585670ce6148440d80c3175102a646f88d30bba14642a58055119e141c2b48521065e02a21bec32f06fa0e822a5c8bf08d6235c02a88cf0a0e237c2a586af1a9e16f42b185ad1bf214822dec51915b1152e45f88db1a9e0d944638055119e1e8440d8a5116b511ae02a88cf0a0e237c2f385650a420cbc4028365118e01fc036806b108201bc45988d3167e230c279860708b6126c45f8693106220cc3d18bd90fde39d431c86371402025c0d881a5192d030e1328365118e1254255854b117d01562de88bb018611ac46d80550b3e165c45388d704ce05c440d8a950fa6236c30187028fa716f445d80550aa63aea381c365011e022423c83a08dbb005408b884c8c07235c1978b4111a5015623588db018616f445d8519011e02245b380550c36235c469817110362a5436e8eab168111ae23585bd1176030c3e980930e0622ac28c88af0c060594136888280ab0d94047808900aa155c1b8847906be0ea2381c0c3117e02642de88bb0a32023c04488d30a121f4c46d825f0e06229c2cf8b2f11ae15e40b885d510362a5429086dd1d551f4e28c808f011201542cd87d31bae0ea2381c25b018622fc2de88bb0b022d1c3ed89eb0eae20845768678818716f445d84f300da01ac037870311b6234c45786031d8205940b088a70b02030c6b28ecd168f04a4284808f011a2ef429188d70ba6186c2cb8654818714640358051162e1ecc05080c301212c5e1a580a88e0716f445d859b08e6237c047808907520cbc5a188d706ca231c036806b00de234c284846b114e15f45a787d48b7b2d1c763870311ae16f446d8bb5116e3b3c58b40a988b602a42314ecf86ca231c07c841d00fe2104130803703fe147c0c0873914b61cd4548822b0ed6200405c8d15071e20ec5ef86410c7e033c19e81bb03c20fca5dacbb50b7b0d94463870311ae1074763806d00d601bc46f85bd116e03e4132867d10461f2c2728b4f8936230a2dec5190ce20dfc3818b4f0b7a3b2e4578ec985ba3ab25a7c70311ae237c2f38365118e10747638b670cfa20845ec8a6b0c6e18142ab8361071e00dc5a788a68e07186c38188a70b322d3e53988ae8e073b1c7648b4311b61adc45b82650cfa208c548882114b6206c5288a41152a0d9446380f911be2d1c01b8c31017205fc0948b4f0e063064469470386ca231c03f8841095e12c436a870301392d3e1b288c700fe210404b84ab169e1a4a764cb4311b6186c763808f011a19642cc88a704ce3b34046808f0c36195c2e98b4311b63b1c76585230a422c241978ec9117d3b364f588210cf93b2e28488d29d9313cc0ba845a9d8f15fc2bd88db1d8b235c5a1c6af16852d1e5a388ae9d87))))) (q (q (q (ReplayFast.packedGroup 6 0xac415789da94c721d42838a62977b1564666855c8cd719ac2878bbc9a1316440474cd7875a275a65ec281047932b62848b510bba1b8a64bc36916f931660dd8c5898d306dc7374c47988e23c42ba8994988f159c2c088f2949726742c088fa802f005c5254b07802e2c1a5acc01716b1002600b800890ab005c42a4011802e0042007c017001d004e00b80128bfb005c2fe4a0d802e2832501c0171405212600b88488077005c01d403d802e00f24fcc01713f1018e00b8062987306ec1604c298b2e1874609c3730ab5304600b8053001e004c00880330ab5303e30d8a7f0aae0dcc02a4bdd8a0e159c2904bcd887e131c5804bbd9ca2270a5dac5091c392ece0e2814690cb19844324ba9802e004c6ad4ba1802e04fc70b853507be2c1a5cfc4ff0a060f6421a4b71838a2db607182ce96d312ac60c4b67802e004c6ae4b5d989218da5adc36708220e3a5a7c1ed02d12d1e00b84b90976018a5a1c0170022003c00987b69683299c48f4b3f802e0d646a5852f0a6a22441f081c700c500a613d86bd00512cde06c8104966b175c4874b2f8b1a1562594c5910ab12c9e1328900964b0a9c73b4b17817a124258ac5b10cb5081e103865693eb27d433c4b0b90621e8c52b4b058872301a57fc43509f52bb65ec863895d7059c2ac4adb8956306441987ef14022f644188bff0bba14243ea85230c6e18e419c810d082a073c4e54ad985c623f236bc33f06d215a436b4acf88722bd2553c5ad08ea0e7a552c4c709b52a8e713869294db24e409488e494d324fc2f38938948b29144b84a598a0e3042522c90d13162f8c4a7478192221e044864a3998d225b4250897a87f70fec1e7843693b3131c71748df9a862e4a46dc0f9159e2c4246bc15d0491234e5318874919f005c0088013001e204a465c32f0749231e0f68053802e014a45fcc690d250e063318380915f10ec45744bf8bc228e225ec4bd00be12fa45dc087188d22de21d8dc69167179c62642b580460ad2372c0230dc922be10e8dfc9157181c66b47598ae61d62453c86f1a1121661328aa2909b1424614484184aa38e241cc2571cc920762fb8dee900b15ac41c43ef86420fba192c32519591fde2b58d668f7b15bc71947898a1229a2385c61f13b119de04387bc849f09bc12745bd863638121b2c0170022003c00987f68617005c008800f0026205a047caa700d901be172825080db005c007801300222142035c8f902c2268a02ac0171549014e008885880a3296433e401786ca231c02880551196023c45d80170b4e236c2d188d70b22233c2d588a703fe01bc036806b00a635941748c9f13862094370883b056e237a00bc8df00aa232c00b85d3061614c445f811d00a201bc036806b00a6359415b8365118e095c04c8235148a3ada028c8af116e01445d088da80a3023c45d80551196014445385ab0cee22fc2de830a8cef22dc02888a711be0d9446384ab0cee206c528870a8e7f047419785328e1701bc036806b00a62ecc6b2467780de01b403580531aca097c33b866b0e15014602888df0e7e206c52087888e7f01bc036806b00a635941bec25d14e90c2e04788bb00aa2b04465405180aa232c04788bb0b460142046c51106d6151a044c35908c5014e18588db00a62c2c0298253011e22ec02a88cb011a022409f85ab03350c2e02a88cb011e22ec029825306fa229c2d3868904c21acc45b405380aa232c04788bb0e7e22dc02985a7011709dc5a240538e7e22dc02988db0ac619f440d8a51100a22fc4578365118e0234045826905ba0c2c74d88de900b1cfc45b805300aa232c04788bb0b2216ac036835911be005c2e98537027205ac02388ae8fa70b74124405391b61cfc45b88df0f1227d4029478b853e024c11f4789802e174c04788bb00aa232c29787d306b222fa39fc0551196023c45d873f06b2237c00b85d30a5e168c46b878b11a51cfe39f88db117e0d944638a7510461f2c07c87888e7f0154465808f11760d94463873f0b4e22fc07c87890f8e1e8c46f87d380aa232c1b288c7002e12ac6da4015802a04e4426478986ca231c3c48b2709bd1e261b28b5d118d023e02885bd011e236c357878883bb1cd43d7817e811f19b43e9867310421f8c02a88cb00a202342de808f100a19542d288a70b1a233c53581dd065e0da46b9480596d201423e9c0510b7a023c04685630ae62b6c32a47b38b4a385a3c5c5d7002d1e2602a88cb011e02345e6475f8c6e289c33e470b9d96233a37bc03704c2060a0eec055119607742de852e83bb077446d856300aa232c2d088d70b1e233c3858365118e0154465858f119e0da42b185a111ae16a4453841d181d077602a88cb03ba1634028c8d711a601442eb88de83bb158c46781dd11ae1bdc385ca131c66234a37bc365118e10741b488190f0a180e6ab867c83bb22bc2de805511961694336856300da01ac0378b0b0c06359433c881b152e14dc08e81dd11bd180e2b188cf06ca231c02a88cb0b4a16f4585866d00da01ac0378537027205ac46184c70dee16f41b4808f011a29b430286570d3e0942052c015014916f62e980508153213400a818c80a3237c00bc017117e0d9446384ab015216f446d805111ae304c336805511961e8c5428a570ce6209c1978587119e2f2445340518b7a236c1b288c7002e22fc02880a90956) (ReplayFast.packedGroup 6 0x3e844b74f9792e23ea44ac4f0b80f201ec31082e70d592da67aa8f831e163e5c2ee8e97128e2da44a54ff1820614027f7ced90d293fb626f8fec902f1edc53288169fdb252c532893683a31f8c5ec860f17d6074431c4feb84be23fa7f4c1c5038206427f3c4f312693f9606c80db047d346e0768d1a9fc7087438c413780c23c5c09b818c9023004c4084449952a2a5c22487749fc302644874fdf926e08744844fdd810e020c2724fdb810e02041b4838e9c0712fc4e28e029fb324ec532894e9faf1b0408080029fab020c04282f696cf003c5b34fd387d2151a7e8c8230f96206c54a80f917ee13941e18bdc9cb339642804fcf879a14823e0c8250dc2206c52882bb0f821a5a743c1f91d0d2f0654a8a5117813f360948bb49f973b040b94fc9827206327e3c42d1d82092a7e2cb071e5e3df27e1c0a108c53f0613082f09f7f20c454288269ccb0a9c73249ed952e29442798a150ba627b27dec931127624fc3ac893c9f7306243ce8fb89f770ab410e82949b37053c6cd4fb9871a0e3c1e184229f6f03cc4eb4fb598ca2bda7d9c36912d13ec6310865686f70dec1964ba9801e2ea27d7c55f19d93eb608f821f029a04527d5c955056e244a7d4c5070ea93e9e00d880b178e2032103c623040d3cee79d89509f2f3e5c4c64d119a22274c4874d1193a6344447a4fa592c623d44878973087200aa7d1ca9d12593e8621c8b009f3f085c32b4f598c461adc7ac46e38bae1b8c6354f5b9eb623ea7cecd9f0df1320e3608c829f370adc6354e61934e254473088f49f3325342ee89509f2f12ac4b94f9593ee27145a84f938c0e39927c8c9c50a413e3e0ff88b29f1b1a5c76c88ff15ee24ba7bbced91eee23fa7c5c6970d2630cc2eb893f14ca254a7c4c03719d902b6056838c9f0f175c31c4b35966a24427c2c22b100d3e0e4a18937095624ca7c0c82114d634527bfc4f106213df6135823c9ef7262c3aa895c836b18fc0da86369ef323ac674894683570a6c14b81d903553dde15b892e9eeb246c49489250eb2249a7b9c91b160224924efc98d13be262a3ebc0df0fad3cae65a88c49e4f3c9c47f4eb79d6e04b2339c67301a22f4a646cf2b11e121460368c8d10a13dc64bc8b2b12293dbe2af81529edb24fc5d789109ed7189c0af85609ed304ec11e4f6789e62422436c10110d93d96156829a9ec7269458089689ec32ac447e4f5f8252238a7aec923124e32444e94f5b825224527acc20d0cad3d5e13f83129eab3b1434b8c1918653d4e49385d712513d463038e409e9f2de4493439b88a60e6a7a6c941175e244a7a5c26d01513d265d78f4792222de44874f4596f224f27a1c9ab12d226943de89ae9bdf09946f74f4191f226b44898ee512a93b6615682a712013b1649c8a65129909166e3824483df07bc7624ddf9b8e08fa3eec1ff0c0e175c3ee43d1928226a44d889ad1db2244a1aec21d1bbd0cae1e8832b06b93cfe6e382429e7b027c0484edf9dbe25a279dc945129e1ef44a943f987f2214a79cc07b05cd29b653688fe9e6f1af451a4f3586520dda799c00f00353c264bb89b108723c226e1c99d1356370c4d74f31912e1a52797c05f00c20b3a796c94d056e242a78ec919122e249c47182a71e393cae0ff894c9e53225c4ce89ab0baa26ba4f9c50913e53c9e4a08e4d12653c961538c6a93e719b44f94f23880a195a384c21d0e113c86486890f0f7a240a78fcb3704853c760ff86070bae3132339c0590ce53c6e28785489e3325cc28789709e2f371c78ac26904793c4e21c89329e2319b433789a29e173c2c4b74f0f993e19f2786c2790479309e61389970a1e2652784c9ad135225dc78489909e1712ac4c44f0989563012783c66f12493c16336892a9e070f5c1ae4f01934a12844bf4aa18b2a2a8277fc05f00c20b421e0c3c11a9105fe094825502fd19e6336825f0ae619e277ec14f1df7184c2a448df8a1e237a77cc20905b20c4a29ec2150b3206621e7c66d08c6024c29e434986920e8c1e7832c9def11bc771487990f223f276ac32f1da93bd624d891e9de712846024ef1826a2812777c13b04891b0e36186ac8ec33a1416bc0690ec20b5a776c5930ab13bae05d89da9dd3098c6794ee783d605a2166c2cd07453b962eb8e409dc7164459f4ee19bb217547084a439486334276fc8fb135e22844c94ddf855a13cc6ef82969dbb2c7476dc70f01793b661568c6a9daf05741284ed5892a116a769c59f18253b4652a8e96982718946094e6d8c3639b2767c099125e22bc4ab4ecd856e0bca765c8c70ab93b1e2f386929d8b079c32b4d3981e634e2760c2db00aa011a75dc6590ca2070c10b4eb78e4a1bb2755ca551ced3a6e30d86b70d5939f61358c449cdf0a9c2eb8e6583fe3132728c0db020931ee0b380530c4a31ea576c8210bae2bb2723c621118d38e61528d8a9bdf161c6f787b49c3b0a9c5f0876714a228621c8c38d1cfa0e4210dc199032e06fc10d48d784d6235a70cca390d2d384e133803715932b2433e4e07837e0862702c3fd06ed37f652a8a649bf3059c17182489bdf2a0c33e4dd782c209326e3c2c9058e018a6dac273007535de2d9847304e61a32583c26b160d359e13289189abb09944a84d5b8a0a381c27d4d5788e616b460d4d4f9bb228f44424ccd8b0e386214ec2771d690a6614e82990442)) (q (ReplayFast.packedGroup 6 0x29ea841c41d0f8a1ffc26584e521062d5a86dc57d0fa943662398a80974b2e9427150d79cca23ca86ac4730b661a1a519c5a7146522862b888a09823165460850d386ee231a772c92f127e239449e89431dca23fa868c931127e162447250cf8ba614bc7944c118c363042866c95711f625a428f8992a19731244e34f7992da3de44ba50c98c4a0dd42ab50c78d7a0812862c477153d430e3d6846ca183174c68950bf880e102c2ab50bd83d207942ac50bb89d613bc3434ee19dc22672293cbff0a4e08a439050b7976a42da02ac8c700aa27e42ac4031806200cc2ae50b79a42258a765cecb10a127fe1398c44918f15744638556880b16741bb89ff216d100e20284030aad42e62ac84090ab942de1bb80310ab942d601d83a8a167143c2e6502f8ae22dba556caad205e257a7d2cfa5132d0c562d7803d062940be8178994a1631f645268a5689f325e44ce8969122a13e447d50af928e253c4a286d7129942b600c8cf8a157071c29783d500c542a63de891a838f14d40e3852e9edb3ca47c98998911b22347b64107841a0b6408350a790e623444eb50a590d623244eb50a384f61af42d786889fdb12ac07c8fec94570a7c51550a18cb619440f48216a13f17744874437874e0e941eb843693cb24dc4b6894b13ca242284eca2100aa299a84dc2731c51412682489a111e616244b0509984e62e6a770c9ab122a255c4d78ee111f53d2e08e8f4a9fdf3fbc48850979246249c2ea8928a12b00c4126410786260c3406d81069b27364c34b50938f462c42848c13f1e19423e3578c2c9cc3254480b8e609f2726544a688f1133a265c2b88f92a11b15942bd8960959717dc565508b80be01742ff508980ba050442450438b52410a820c5a12081421e15b8ce8811b19bc04648a186d22282842c6af186e24b2841c4b1095e07f25f6c63917da0be207ac0f509bd38467088b8a9d4f07dc31c4a5d895629045288a5d1d4d42062d58ba0a0ff066c0cb81e502d941f6533892ca0f7299c4924bb1948229443ba8bb113dd41e62559077982e299283ac27b0b661a3a4f2c2a113c90c5613d8315005141ce32c8c2f985e194a405c00f0026004440550718c0e25ca837c5b3186941b6150821d13c941ae1ed84368e7f11041b58b7c84670264595873f04650fde1fb83eb0c790ace2b582b2a0d3162c7094fa98ad23ea2833c62715d50ace29482b2917714a445d4dcb810e372a28ec66d0a390c56360831498b719bc62d4fa78cda3e9a508c66d142141963368674a033159480c41d18aca07424fac66d13e919ce3368672999b19b46664eaf8cda3aba538c66d14e1390e3368e4298ff19b463f4afb8cda2bea5e9c66d17a538ae0098e2a972319bc5c84fa98cde3ea277ec50f1df91d5633787549d0719b47414aa5892e2a92607c597181d01fe10e807e9beb19b46fa485d8cda21725e5c66d179539363368e4c978f19b45e34b7f8cda2dfa7d6c5131f593d9610e8f64a0c719b421e50618876336a77cc26f1df127062b389c0a0bf0f842ff4aa788622a9a4ddc66d1375400635b9000a0bb101c1bb43b3877e0eca00bc1c9002d41564f08b1d139241544ee505b843a12ac82cce27175d415e041808505f1415630781510a91414e30689c8a0a3389c7c6504f848204fc0c6489991322462826c22f20973f8c3a643098612066a824d0490aee15bc47b504992ca15c44745047827e3df2822c3dd0a5d410e09f827916b1202639d8808a08311dc60d503f8a1e249a502c13914092ae655c88fea07b3f8c4155035a06a1a3281dc26d0d110e7e1b0840f073d2ece102891689f310e4015c25b00550c5610a81990336045c5d98147062a071c27c503984ae34ba81bc26d124140d6136892ca067071403150318ad62ed24f7c66713de08fa55ccf8d15722f8a1ecc3e107b2196a817c57711e140a681889a0a01f23dc49f891112a6403c12a821d205d3fbe4858f858baa243a6eecddd0895317662e90289b4f369c41b4d439f0a0e3a62dcd430ea9054e33785e70a0e05bc7f7883110662ffc3f081d10a5229ec62d821d02461c8422086cd0d921cac0a9854d0a920da41fa88b90df1316e4188bff14f604744198bd90fc22fe433785e70a0e2424481841d16ae0da41c781f10a9a00d462d46d78cde1b5a818c97513322b3c4b2502f9a5e25d25fec27717f93cce0088f3285df0bbc2a3502d802a0632815c1bf0382090a5aecb5d0d2540a64758e65128d3fde0078ff6969304745a450278b42248a143c33f047e08f4049811d050d4096054811d17692e0610e82a11701408e5338914a04306fc0e2831093eb27d43b7501f86d2237a80ec2a716de312434c46e5843a237a04dc09b0dc9406e16f82e1175140660fb860f1165405e07c898ca02b04fc7454f3980f23ce25c9c36d17252d0e6b2830b16462d0a588c91d162223f27e7c3c91f9d404e48585071219404609d8f7ca01f254c15089108c5301e403b8628a01b143c7f1500b958621f27a4cb79133d30362878c0c9e8b3d247a28f6ca0133b14349869714d2179c15389529c57003c0088e2b0f99377e13a8ddea00f0b7c17088cea00b24fc74b8952a00725e45898914a003188c16f86ac9fff24b456189149ffb18143564ffb84ba22127fcc8cd1fb622e27fbc01100261f32402c5e110093fd64af8ff3932a) (q (ReplayFast.packedGroup 6 0x44009800f1e66207a529c47514a53cce0298a211aca0c2c12b80130022003c46187b71ac2204a70fd09d10f9294e2d68e1e86fb29d41be91bd06150df6587856304a6004c008800f005e014c1be8365104e15d47998a530f7d0df612980130022003c1be87bf1bae20521bec0130022003c1be91bf9aca3f2c40a51bd802600440078a7504c609647d388148883110428a8774a37709e487151b981c6130a8dbc3d707ba1402219d07308663aea617cadd217a187c6174dbb8bb636ea8dac09708992d3e5a7855ca16b04fc29690b49937347403c8c9b236713ec28191b181ba0412643c273190d46ae1d786110b954646263891e914346444504397a1c609b40f5892123561314871827904da07ac2ca86cf0d5e306c30d86ad15423ce402a80771d760e5c83984338866018410b51af983226028d5d0e304da1654367891921c609b48d580f909be1f145289140a2770a9489d5017a02e2542762c94d182e3b128d5d1ab235b09b487151ab83d624b477a8920a35300645de4e3d80320ca471e51a7867e246a8d2c43912d907ae2ca86bb20762dac8d280190d76165430d855903d605a2647c919191e24b28d2c5950d761a1c23a8b6b0d9e2a848ccc3771c0a01ec8cc4b03a3422c0a8d1cc91125946864be89870bba26028cfce75089e46764b4833f13392c0e628897d12d623b44c0895b0a120cfc2c18b02806300c48cdc61b229d00c63578595006204e429a904315ca00643678687072a38141bb91998c3a3aea018c6af0061314621c8c509c770d341b88bc91c7515562318017047d00c601885950d9e40ec5b586871c760dc41ba855508e233d456e861b1d751d0621f891e8aab16543a080310b2a2dac81d8e3b06e21a1c23b81690aaa07ae0f58add21761ab279ec9570942251a018c59520861abc81d86871c763cf4239847500613cf6702837715ba05a485c40318b2a00c482186af207638ec343908908ee2b2c0318373072e2b7479e800e95bb42f456e4e3b9c76453a8cbc2a70d313cf60608f3ca32b2b3449051938c0e26aa36ccf6900c517a62f486d8a3231e148c7c737179946360a08062a31704a42be85e71c15462656981f9012a27828c3c6bd151903d624e80f4a30b28e44c38993092e25e27dbce01043e17d428b87749a43167434448cb86c2232a5a4c33f152a29046908b49089d083e1ca837683330bc417981f31f6d051e0cc8197041e051a4fcca73137e0b6c4fc518392f2261c24b8a2e9ab3356462f51818a0e29c2104c439230211320afc15f04120662001c6b70005460651c8497130d3bbe6e38eef00c535562f38d5514f50d261b88348a2ff07cc16a8bde857f2a545da8123097e29442848c1916a23f3c11282bf0eea1bb422184b6a2fb164429743998802102c28141e9a2f614bc03d81e9073219428bdc52f1902196c1ccc39919e945e612b82b7094234ba8bbc93509e6241a8bac91722e713cc47e5171928201fc489516f835217428b6ce971cca20c447a88f111d22ffc3c44c5d98ba25d2799c0131e653e9e0298fa6a2d7164c70b4fc183fe3f028b4cbd922cf103c4e351658bc61794376480d8026003c008880ca2c7099c473516183ea1b1a8afce85187618da8aec5d703fa1b1c3058f870c7a16146e5515b9b96271a8acc11d0ded455e76c88fea2a7454c49c51558b3a2daa62ecc5d12f1454e62188e4a2a317e432a514f8b1a155a8a6cd3f12253c6e33689ab135e15b478d4dc59e5226cc6e286929ad735ac49348438cda14242bc8842943b004c50e514b8a5e071c82f4b778542087416a81a516ee3342660c60b198145260b08eec9da705847695145a28a2542888c5850b0e23a26f2c89b135a44444cc489b9136379447c5147a1de26b4878c9990afe2592877d0f121de259a878c57921e145164a287891299450e4988789127145065328916a27f1e84491513d931615b44c743fb909204f403142cd87f60b3289dc2a313c1231e2c788c6a25b08748964fa79aca293c5b34beb8c1e2faa50ec00f002200cc029862b17963e9c50e8ff685db0bb41165139843a39324f2cfdf13c944de74b893285a30c341898dc70392036c16851358d8e0ae458e513384b23a2457b5131a1ea2584897c57f132944b61508e4c993332644a6512b9c1e2d5a894c26d1bf1449e2848fe2a24b26344c489091bb223ba891cf3519f1448687c89610b0a2682719c97512b238cc4b8511f931625b47d0895ca23b1dbc4b64a318ace06540cd814904a6152451889c0a237311c33d5119837e195288bc161182544560b38a7e9ba322a46e888a4a227159c49151118b0223da887c5e7122144364cc898911e2323441d894c967324dc59c892e956f267455b89a4a217097c47e51098b22071a883c1390a6d27ee2e589fb1e6144164d78911055a24fa201c4031275440e1e483c309b544064d58509133943fe1b8832ca1fb243c4888c6b122943ee4988fa912711cfe288873e958f2b1c2a650f98ada15cc4b250f7842204ec0cd50f58ace15cc4af4403921a0ab44d243b988060ee4297908b215543ce6b38a74a1e316144af50ef8af6266a876c9af0af22672875c9af11f62dbc4ab4f679ece24da874c9a9133617744d850e78afe160447450e582be3bb243ac875147a3762871c6af197d43860b0821aa1bf222c47350dd97fe) (ReplayFast.packedGroup 6 0x2782414c2ad10512fa65f4883096430adc590417b83fe15f40bd4d5999ba2f32681c2d313fd33fe3e387651799200e40184da80231074008433b887639d4225833b012e39ea677c49b1bc2317a66cc6c11fe1334e2888d02999b0b8416f87b699933ef44a042ff85fe3942660d17113613266298852f02820d6c0314c55814612ec22f4ba98b262e82184c30912f92d96401863c8a5314a443543e19cea12845b243098af2260a0afc97d130237d44c1407380ea0f7c1f08fc3179209d4039815b026617ec2cc8215032501ce039829f00ea0f7c5e483d504ea01c487f832d17520dd411d803d0db20c240af85991c7d057e2e9815e861309d42ce83090e211b667608e7c82bf24ac62a8b0f1036294434a892c80e701d41ef8bc904ea08fc11e80a1026601c40af85990bf501c6038807282bf01d41ef8bc904ea0f5487f83e108b60cb401e815f06ea003c36c85fa98ab43bc87846d984ea438c7eb847c80eb09d464a8dc70db101ce03a8073001d2ea613a823f1bbe005c1ef846296cf25dc25089848c3f187c30e800e89ff140427f843108f52cee7948f4522ee126c7b34b0d86e6322a1e2c3c5138d293e3598204811f158c539808f1586239a047c06f0ac6155c52785890b0e023c4b3895506e6406c0b9408f84da2d144a28d0905ca299a037c56314e6293c557808f00de0b941258a6704e2326459d805b16192cee64c86b1161b2b8c59d8b4316ce126c5864b67931215f44774b4392fa15f44764b0d898e305c5864b3b933a15f447d4b0d805e3cb434b4ae3930624444c789af098e03e424d8eb094c7260c5a2895301f23ca46ac89ae80df298c877889b02c23b4c037800e94c726b44cc858114c623dc007816100dd298e2c0857f11ee3b4c4b24a4f8ac62baa514c96f0af225d21aac45b08be0d540518062943b11bc6a548d39fca0412467d1b109f5230e08b816890fb10ec551485185c60b9488b800e902715fc58745c38b86122a21ec66f0879202e2d48b448f7f16ac560479b883a126c5ae4763887e316a209c58914b629ac5ba8a290719101647a8273124d0df631782f886cb0b94007430ba0e225d2036c26d047d014e21f848c8067426c48c402f8bce317a009c6f71b463452008c0f909c9003e0088013001e204c00dc30b1fee1edc1b28013001e00440198ecb0b22202c428860500da006c3df880d00a610145b3802f17521e6c3b1837d0bae28746668c7f1042034c1e2841317b2363c6648f8686170044007801300da006c3df88c3101a014c2028b67005e2ea43cd87630a12175433d881b10422a545288bd91bb2148c6b28127119e2c3460c8b5101a63f3c58e887d20160c2a43ecb511832034c2ea8c430c124572036c7b706ca186c036481f8b023f32161c231045a033c0dd82c2902f440c22547d3806e3ee2029c40516ce00bc5d480130022014c00782630fa60c2a40ac607205d1ede467802f17520df441286e110321cdc461840516ce004c008800f0f361d8c02987b7102a10fc5168817094a129c40f830b04c60a9c12882d305e23a1c66c481f9186205c25384a50026003c00887b7005e2ea41be881b152e10145b3866d0f361d8c02987d3158635946778cf1142a1dd4376811f1d45205e009800f00221edc0178ba906fa206c5288baf102e2b0c6b247d384a61f4c40a47cd8aea2dfa362c12308861dd2202c0130022003c40988c3087e1014185816f005e2ea433680130022003c029837d1036294454b87b710fa3a5c5278fa7168633bc0dc87750f9a1b141b240598cf2026402c4811903619ea202c05308091f360088013001e00cc029855d101a164c28487cc8f7f00bc5d480110026003c01980530ac615b42ae8364886f08542d88c4e805f3154185802f1022004c008800f118610dc238881f0f7e33bc8bc88128f7f387c6b24437805e204435880130022003c21b87bf19821a2a21bc8c3087e00bc40886b118aa0c2c008800f0026234c00d8053086e0d943378571102a28843db8d65043a223c7fb8cd310160da446f880c911f0874531443798aa0c2c0098011001e00cc46387cd00a62034469801b102a28843db88751ac91016571887c805f0044009800f0066014c202880b005e0d942cd855c805f101440584d711a60044009800f006600bc447843716760c2c73f8814911f223c59d830b18ab39fc43e4b3b91860044009800f080a202c239881f092e131c21f80531675223e0098011001e101440585a70f9a141c2b18cff09ae234c40980130022003c3e6801b006600bc4478e2b16ba31543ea4cff8022003c00988d30036181c4064b3b91b620545108d64880b0044007801311a6006c202836511862f343d887e30f7a2032202c011001e004c1bf8b3b080a1efa660c27310f92cee008800f0026234c00d8033118e1f342bd841d0f361d8c461880d087e131c2ea851f06161edc79987b90f8e20046ba8cff0c6e36ec6608b3a9e670044007801311a6006c5ff8dd9237d304619886cd22c9234e469887c953f11cc8c348d38026004400788d304e24252469c053144235940088013001e0c2c7998c110d7611c461b8687153e2d9c2d083650f9a19bc28380130022003c67788c30f6e10fc4694c11801e00440098f3300a628846b28811182233bc6ab880d11860d94405850f087e131c3378c969e67)))) (q (q (ReplayFast.packedGroup 6 0x1c4a553caa706c219bc2364c258b5a131c49b847518352eee137830c95e312d404b8afa93f3164c4fc8eac9407026457d489b9fd62502224c6630cce11221edcd330a46148409183368773173c2e8860b0c123e72047c9ad136226a42eb8985128221ec46c83b916ce1a4c41987ef011e268c30380a1181a42cc1d88f32811f26c41dc8941241226c41dc8b6712ee25048a689ad11f216244b389b11352175c1dc8b670d2620dc37088310f4625dc44d8985087e158c4a08c050ede0cbc8be81c720be023c4aa81ff04c20a9c5dd408f85d226b447c858912ce26c44d483b916ce25dc44d8985087e158c01d8c05065e071c29a85ff07b642d41d184790d72023c3528a0302021402047c9ad011e24aa318c0731c2d0ee631889a3077224aa318c89b130a10fc4d689b11352175c2b1894110f62364303856f0ae2143c4b388f9167e0d6423785351322327409f84c7196220ac1e843b9913626b44d889a90bae26142b1894110f623641dc8c2511f216244b3835915823bdc0e3853521fe17fc82f8991193a00ec1ed846307460d8431883d1027201c2318c4c7087e20c4419882b106a1d943f787710f9611b457884db0cba18c42e64c25913626c42b1894114e626fc6eb8ec90c4a094c1358f7712260f444188751183a047429a83591e69226e4d689b11352175c4c28563128221ec46c899b1366226c284892b14e6375c764860504a609ac7bb8cc1122627ec656809503463092904c985125625dc6eb825304d6358448940c181820242903c79f1056113434d8978a40b141c5f85203932610744d74ccf8b1e333c4c551ab9d4a00444774e19804238620ccc261033128c62838a3093d3025c4f44209888a082237ed0490df92fc63378bf09acb141c6b2511782de445a285c0210a1538ee00c8e3a93ab15bc4ea473f8cde1cfa7a8c5711ea11eae33687aa9de300647784b2184ae2c82050c50f235501c605080708183030403846fd91e625844d086fd129d48064b88933061631728fdc9af23f623ea8ffc8fb20d225a271ac2611c6947f64d788fb12ae47ee37e8968a3f323b425088eaa3ef3e2c8fa82a7126a128449951f59e7a252209ac1350322064c2d5803ca3e710ec24f83c317a547c62638c16a3df261c2638992a3db131c20e8bd509c6126c8f451eb90621e8c7474c4998922d5a8f4c99301f2255a8f3c6b3146947965e68934a3c72d845b7894495c72b8c4a951e191de39044a551df8b4e387a70ec97912d624cc4a38e1d12d913f627e86830a0147762b889c6a3b7128448e4f019e0225c2506c52d141a117a8ecd1d910611eae21c87ab14e947665428b1a9a5335c469440cb8196034c26f51d780e645aa807c6051f513866246848b018e0c6c4ed4a7794ee08b2076c0ed00a91e2e3c5866f13411e2e70c866d135a22244a9892923ae35dc83784750f15386633689ad1c3211cc8eb4e198cda26b42cd898312ea24a4527895323ae11d44c784970f1640ec807478b9306263c2638975092e03e433689ad0d062b8c26f89af0f8e1f143d18a511cea1e2c70c51d78cda26b42cd8929149e254c7588acd15c52bce24b833f0b062bca6fdc11d1bf546a607b84e2860f2ba41838e7c828f46a40a351d591fa095c48c5191a32224828e9c029062a11da8e8c4751ce5473e2ac818b0cb1472647f8f831e26329a733c2731ccd44ae2c481ff0baa44ac6ec518b84aa274415b918b10613bc62d48ef09d3f28e474f517b926624c4472802b1271455e8bd8970919f25e48e589688803260c4888d61127d0e661cc8401119d3e3e8e480e5173d34e6488915711c23e3c48549e99a72128c4f4870495fb026457e8af6a39b1e8c2264d1fa39a096c68f51cd9202098447051cb922a23ec015899ca3932e7c06e8104970325c45c089609cc71a1c731868aa38f26bc4ab8993002225a28e2d1c513193b3e4a389011d9e25228e2d1c512e5004e20e81ff1ce2200439a8bf9002547164c09061121d336e4bf898b19b624328e1c9351266418447f4cd7875e335a8e0c747160146fe3378994a37b19bc48651b1843a1d125f8c36917e22c028bdc99522f625825c0c90d132a253c479893b04aa2e028c3ca9d123545ee486802b11e545de6138774a0db257c481893111d225144478960a097412c836515d91ca087447051178ea204a460e8e0b11ca160c4984091812201c269dcd3b121543c61708310a1df249457a891aa15b07b40f2865283d345ec0f485309b9f373c4004aff91ee23a447888eb11da23ec47a833f1de503765cf805f01ba2bfa083c077020d2b2e2d18acaa12b083416f8312a0e323d42ee88f0a05f097c470500b8a261dd4089854c9c730b541518e38969f2d3c2ab4ff786ae00f236fc6df00213fc66c584da9c63131c7184e3784f204fc8b5819b038604fc71b4a05803228127f2c0f912893f5e26389829fa716a45b54fc3a07624a20f4c1e91f7b06fc10b41e3829e07cc0f14fa7842e195204fc09f00e13c0e1c98f029d4713447514e718b1239c2799c1a7034a272a769c5a120753b2e00880f908fe138a758c6b10d0d3a8e269800e9cf7163c8554aab86ee38145554e5188e2287a71fcc5f1c572e545ea4e1f88e62cfa04ec09d0171378685c855d177a3cd48564ddf88de31426d1c0e504a135962b2860d1fa618da19bc6c9066e) (q (ReplayFast.packedGroup 6 0x137c4988417231219da28fc3e7074a147c2c78c1a90cb11c473943a587ce147c1d2893710ca0d646bf9109168d219629388e5028e24bc49f83e70a3e163c0a288ff1286193c57b8e1910650e9649f8527007623941f3851f0b1e051c497864f09ae0e94498883f8022104c3e44527828e24bc0a288ff0c9e250c700893701f22bdc41a87cb09be131c49a451f8a3e245c139851f07ce375c48b451f828a29b447289390a3e20dc0a3892f028a23fc3278af71285147e0a288ff028e24bc12b864f0eae250c7bb8235045a382443280930cce24f42ee869b1062445c29384731719051e1f381470b1e293c48b43a58b1e11cc1ac83a507520dcc64344c188e220fa0a3c3e7028e24fc2ca832da18e245a0a3c14507ce0cb413d859d110200f40a38161122d0cb648b814514da24e44a1864f07ce09c44408931038a300a0a2c9170c9e0f9c13690e3127e0cb4197814508ae2b5c16288e51272250c86d81c58a1224f20a2c3e704da220401e832d21c6193c11f8241038a13042388b3d028a16748aa8e7d15d20c1c7494145926224fc49b841d023a071419788e521a2051468a835b0f1e29ac6e3873b0f9246ac49744c184da090411f81c515ae0b1459e8144865b0f9c136888112621304238893711222cf423180a300e2288453383e702c2239417283e704da438c49f909d06ea24d419684c71cf624e428f82dd125d22461f3826d110224c4871893f08e224dc20e864f08aa08fc14f89351286131c26d87c514a21a642eb893c89830f9c23084c1167a01c2260c3e704da0b1422d8acd1286193c8718a690d2620c439a8891110224c456b88e5006e434449f8a210292154c19683d3098200744978ce184c22dd2327cce10c9e24cc23889171e661ac454e4f3387ce193c4998ce108e2245c73388e50c9e24cc6708917003a250c1f384711ce623fc497893f231624e42c78eb09c33104c4984ce1926e24d424d8942973316244e34afd822e050a4ddcb990fb5104e130803714b6104c6708ea48eef049c4eb464f9286128449a43e78c9e24cc49a8afd07ce26ec32789351266146479989371c321f1c3e287a314a2470c26387769c3324d479989371c321c0e381892e9e670f9c4dd84750b4e3ac270cce191def09c448b4e1987ce26ec2d38b4498173bf470b49bb8c9e24d449989bb15fb12844a149bb981624fc498864f126a24cc49d89bb1c3224da4ddc64f126a24cc57e89bb1dee0a7c73b89429def245c57e826d07ce2d7c8488fc89377245c1368c0b127e26ec49789310c9e0f9c41887350d623f4c05488e5023a3a9257ec9bb125e193c4998935087623fc57e89429817245c4dd892f0c9e24d449983e70b42250c2508ef7126e1aec81d8c0b11fd3bde1f385a1122e3bdc327893309ae24d44a189bb125e23fc718c0991d3d033e24b8b830f8e1f143d18a510ee6033a70cc4971c6126ee73f89168c9f0f9c49d89bb11ca245c327801d04e2354c49b8845127e38644984ee58b4e2b02327c64f0d6224ec4dd88e507ce245c3278471143e24fc2b88a9d127a181c7724a1f8b42287a77bc6af2075193e497864f126224dc49d894301f2307c49a464f93760f9c2398a3306b2169c01d83a9074a0ff4643864f158133fe1d483a507fa321e8358ac09377245c1f38c871aee11c44dd8930983f126c5dc49bb926e0f9c139893b10162fd449a893f19fe47b21f3c93b07ce26ec60f89169dbb126c759c02f172b2e540084c1f97ea24fc6bb893104e63ad449b8935087e131c455893c97eb1abc61b49bb87ce26ec49b8bf5125e007448b4bf592720f9c4dd893712863ad449d88e50ad624f42ee817517e926ee49a89bb1286126c1f38d571262307c497893b1c2303e45dcc4c717722f324ddcc1f125e24ec47289bb122d307e1f38c1f126211cc7084c1f92760f9c60f893f11ca38664508934983f24e46ab8943126224d424d8bcd0f5a294460c893c88a315ac2838a95137a114460f4e1786d21e1c3d68a2d1f71307e54a8a970fee307c4ed4af589423e348f588fe87cf2bd449a893b1272141c1f38e110cde385c23a89369c2f250c49984d7187224fc2d68a4f0d9e3d848e44c39898e1284055802e87cf24d4499894309422bd449783e7187224dc70c86af1c2d386649786890b5a385e8f89008987311d47594bf5987223fa1f3c939187224bc4a189351266128449d88ff1f1a0f9c5fa4c3984da245a57ac939126a24cc4a184a1126210ec49d8af50bba24f25fac93f128627448c5883111ca1e8c5fa8c39126e088c8e18d77122d30e62d986b108ea30e43474bf59276250c49f89d110622ffc3b2893117ea24cc8f289371c0330e475a4449824611247004e11a3ce245a660c5b1185530e61398916984b14644989143067e42c2553c41d16c2190474281d50d8d26ee49c893f0aca05bc0ff8aa7184a23fc4a18a6922a63134400829f17fe2a1453d89bb023a2d7c4a04c25927e24e47088a6912852a9e49f86071279033e429843b092e113434b80cf08961a4c1e588b1091a06ec76e4777928610ec49b849b089639d41bf822310a622c434b86930376033c1e5804f18721dfc1748345000a3fb43e18e1887cf24cc250843b0c5620c441588350f461d943b887cb1cea112c197833f068224c4612848d0916031c553893709b602f41f384210eee) (ReplayFast.packedGroup 6 0x2bda00ec51f21d2007409b82fd10e211c454f89e290e3147c87488970d7a28d48d14137a346147c8748277112e1af42e98c37026d007651b889b1456276428f90e9003a09dc59c91a1087612844388c25184e3fcc3378890946f147c874801d112e1af42d68b7a945727648d084a110e2279c612401d8a3e43a400e851f21d20bf45d989d890e3147c8748871003b00744f14871898e468228fc51f13c621c461290f51592286c59c8c27161e032c8d048718a3e278c6128b39184e286c56488970ba61adc8d0849b098e032c5878a75188e21c41298215081e10ac26d8ccd0f8a28ac18640cb898e126c40d882314a21f2c34b81bb0ee619b421f80cb1fba1dd42468b1d05123b6a28fc8970ba628dc5ed84310a3d2f6e51b866d1136309487a8b0f10321cdc5c2c4c5184a2f6c8d04a37912e1b046128b39184e174c5c2889b21ea2c3c41087e3146e2f0c6668d450d5928de6128b8521ea226c587882114b6225c0f8821520e20bec01b8181029228dc8d14b85a342225c3608b390ba610c44388e1905f619ec40d8a511c8e084c6fd89d9094210ec5c24e47a0021b045e1800f020239643274e198d82085458a4dfb968e281a6a2c6050ea92c562188b1498eb129c63a4c2596723092697c66d087e19d25e1c42d17851a3e13a821505ba093c3478853049204047234cfd88ee2ff25d9cbb3019d30fe17e8b7ba076468a59cc38323452c862698b20959317c42f189968f83034455a438387060b742e988971c320b8c172800f159243a41f282d31a5e00b483882fb0f812b262ca86af1a8a2a821c1ce1916f60dfc44b85d31bf60e0c2ca86af154219443298407217642f40168b3887072dec874866d1bf613148d0843f1c32225c016907105f6162c33d881b1032208c5428a510e6e1f2c6ce846d06c200042b08d6f02923a8c4f18f2b093630fc67e8f5509b605cc1c182fd1a8e2b226fdd1a11c32225c3568e9b0d6a1abc4f190e909363bdc69747c1904a1b8440d8a511f323d543e08691079a37ea2adc59902c2156a77bc81b14a23d52760c61d16192dee44d8b7b112e39ee30d8c8a9bf70bc40f98ab896f70d8444d8dfb05f639ec4f18ec121d229d440c873716f53b064f18897235a2a7c17e4e93887e126c7da846c953f2a7c0674e7b912e10c42cb85d31c321ad43284e198c36225a6fdc8970c3637ea700c2d3163d37ee01688969a5f29d41298dd705f5321e87a912e97871adc7d84bb3953e43a41569138953f2f0c17d90710446135c5d98a9f234130964ca85dd133d2f0e44b8bf523452a7e4f1849b05fa0ab410e8897087e2f0c612889b153e34bc4ec4c25843a30942ee8885133e463c3a64c25887e265c4ca8bcd0cde37343d64bc3984e0bf453b9051025246fa5d9c8970d5e278c8d0849b05fa0ab410e82fb0ba6165430d86510ca6155c2ac81e507fa34bc4ec91a31aae2ce68638432803b007459c91a29763158c81d4b8d94820cea00ec01d23452ce64ec88971586428c17e8b39019d21c62b18871188d2e165bf82fd1586468a5bdd06323412be6360861f170a2be259cc2fb1ac24682590c2e11d352be630f801b041a194a4f1c9e313112ae653689970be6429a536c5e50bba42924f1c5dd131927664b985dd12dd226e4b185dd12bd0b6e35e8cbe85b30b6416d800e91232ec43d642fb85f641c41308f9923460bec838825b05fa099c87482531e52174c09bc13714cd0bf684f890a826f0b6416d800f0d7a32fc09b8f3685f7468c1298f290ba623ec12d826104ce24544ab90e921c61af454e88911d8204de09b8bc316be0bec78b80a905fa109c22a84571e460f8a09bd0e3026d22468d188fb04ce43a412d902290a73a8c35647a98b2e10ac32847038c36163468986b70d7f2cbc85688c28d1f1ae457c464f820243c228fcf591d450f9e1088b14874b136c26f83c713c50cb62528692862b043c09641459136033e1f380cf0b36245c0a3864f062a250c5348693106a1f2c49a8145126e293c3814145828a250c3278315028e29a434988310ea20f9c48b80cf0b3624cc23a805b0d7e426c566892f11fe29b45904315819e0f9c18a86b100b50c5649b83e7019e166c48b8a4f125e24d44a181451266193c1d240cf9262245c0a3893f028a24cc32783e7019e1ac449e8943184a24e42c79099149e23944978f8b082620ca067c9351262051c49f8145126624dc0678942838b0c540e28938862b245c18a83e70b1e293c4978935028a24cc327832d0d6224dc4a183a581f2131c52e8b7a865b245c0a289330c9e0f9c81d805b11fe276449b4315922e0f9c2c78a4f12620c5481d88ff125e24d43328145126645e44a143158d6224dc0a3893f028a24cc4a18935019f131c0674147865a24bc18a83e71ce6051a196c31507ce165435e8ef70d1d0c5618a847507ce16540a3832d125d0c564a181451266193c1f3803d074a07ac47f8f1316261ea43ab851f22f60c544978b211bf6245a28fc3e7074a07ac47f864f028a24cc58987a310621ea43ab89430a3e24bc7bb8b210d36149e08e90c08a3f0e9435d83e70b2a2eca1d2c14508ed051e49b8943028a24cc32783e705d20e5c55c41458c9e0f9c42988b1028a23fc0a3892f04ae149c47283a512863ddc432893701f22bdc4188835106e1c1c3e586e1167207cc28f847309ca))) (q (ReplayFast.packedGroup 6 0x20c4882869a880325d475e858f04a63f0c2004a49867e177452b8a4913a528de23a898308e225d429d8a37135e3ca42509028946f269c287866f08ea259446a8877130611c44ba8c510d6228dc43889ae946f259429d87ad0fbe2c0426289290d5a426430290490ea921c62508a4114a23734110833b055e179434d451f819e11d423886b110e2147c4d5899f1302258c4b984a10f82168434482531ac2243c81d89268f83265c00e8ace8a3f21c4067847508e21ac428f897f0f8241ec4864a2b932a309419f8b0b0d351f064b889a5044608746b087c104b6253c4798c8923a521c6358861b10a61ab42ca84eb15b91f064d2917912e1147e067847118a211d435884d70cde143c28f87c110e2094c13682711d9e27a410e8fe305421d343c2822f14fa28ac2bb8a3712d128ae29d8ff9145629cc4b44a7d813225aa539ca2b146f45e44ac4a2b8a1e19bc50dc7750fe527a6337884b1152241c48a8905120612847bb85770fe629045288dcd0d3608842f2833a90e319bc28784d70d6211c423a851f0f8205bc0678c5110e2158c2d0889b14ce278e4678907120a240c48589d9803a1284567489b8a1e05bc337853b044608747f188cf0eea1f443c28fcd1ff225f4448c7f312bd21c635886888f83033c2388c5117ea23ec47591f91952299c470473d84a609b413882731d9e238447d915d11da45e4475451f8a1e033c628851f0f821cf41298685105324b448f891d11c635845b588fc8f833d8484788e28e7b19bc29d87450e8e3dcc26286ad0c0a1a242b185af18b623a228fc51f0cde24b448d88ad123e24742bb84a10fe6290452b833f204e1a2228fc50f0cde033c62882530a3e09dc7b087190f3e247449688fd1d1e247a28fc92d123219bc153891b115a213c48f891d0aee00dc3f984a113d229045288dcd14ae1a6c1108c108a171ac43458eb10b7203745cf827b02090f6e7518ad9114623f2159c4750b663ac214ec59d14e5051e73f8029803a248c49383db056611c401488e310ca249414e81471d690ace35e82b30b2a298465f8cb90e22238c129891b11fa160c7e687db0eae221406742b38d7a249415985690ad6246c471847320e90ace15990a311c50ace49289211aae246c15987ad179a247a0a3c1471ec223f41298828856724946ab82b312350f6e4918927003a2464285851f07b609f439e892101f20e5c49287c11aae246a3e0c7c112410ace4908509115a2a545288521137a1a4c19984b105651cf639e88e28fe700dc3f9473d90ca11c472885ad123600dc49284d70a1222b43158f07123e1cf43f9c7df18151cf654a8a510a423b5434943db8a3e094c2858919109e22b449389230c5600740b785af04f223f41ed8e5112410f6e15b850901f2380c4e78831106620dc5ff87511c161fbc37085210246321406182f90e921d2c0e9873d13ba0f6c18d8b3122dd147e871851f0fe63ad449047f39236249448c80f90f83307c48f451f8b5a29f2285c919124600746ab891b0ad224944328921123e03e424d8c5f07e320d43e5919109bd04de4af88e9128a05d4481401d87e243a444b801d13b204dc6ab889a88a30fc48748897026e226c2398a8c803b4684250801d1f323a841f890e9112e1abc09b889b0b5a30fa1f8c137003a3e646128b39184e286c56488970c5619b48d084510f8241c417d8c470a3e206c4108a510ee6296c3f1889110e22764250843b1cee29945e98afb0eea06ec58e804f0e1e1fcc3bf8b170636142c1a2810f1b56177423283f10c2921c659c87c10a3e206439b8451234204dc44d8c251592225c43889e308621ad42378a2b092a13ec75181cd145a2ae2515cb39003a1f0477b851e91232b24032806715711f063e089e310e3468424d8451003a3e6409b8a1b1592225c315826501f22a3c53a84c91046209455c87cb0dc201942728d411b911f0644b8137113616c48d0801d1f32174c21886b518560f9c7518dfb13b2128477b8ba688a3468400e8f990576129c34b8831150a114228fc2fb2235114600e8ba71f3104de228837f167204dc8748c87003a3e643368c25184e2b2444b851f13c61ad45878369104220643f187370eaa288c3a78b850c0a1ab455c82d3057603cc1328e6a8e9f15340ef854688a310fc8d043eb81e61f0217ecd910d2d017e02f842f07ba356a09bd1a3184a00747cc813708a2278a09bc13705fa09b461283690cde0dfc00e8f991672309c56488970d7630dc54e907105f62ab4238803713b2314405491a1023a27a41f584cd1572053c3a743eb89422ce46138c251436279c7d08bf1132e23243d6814d0bca2e320bfc4c71d2504de09b889707d630da09bcc250cde0dfc59c8c27112e18ac83882fb155a04dc0a7814d006e05fc464851f234210fc70b8775043a033a28fc01d1f323094228c0f9183e46821f5c6af112d05fe01b8c2506d22ce46138a1b112e174c2ee812911a2114439987870fbe060c1c7875503e2103c30286af0cad04de09b8b3906fe2ab417d9071184a0da43378c270a9a1f9c39d82231ba21f9411587df14a200747cc8ac9112e18ac01b8e2302fe06041f5899703e629b43e984b115ed04de59c837f155a0bec8388c2506d219bc613854d0fce1cec1118dd10fca1d1c3ef8a9714a200747cc82b714362b245f88d9d0cce08b41178d4701a2) (q (ReplayFast.packedGroup 6 0x1ccc670433fa33e1e943d189eb10620cfc1c1d10113990cfe59280ce82c71ac4238847518a20cec1698287005607ac8aa80551132246479480cf123a24b41538a730e7a2bfc3b38cf280ab0a1c01581eb067611d423886b11d7a163c136827714fa3ce402a80ed0d023cd4072914b09f900ae14380cf067611d423886b100560b7417182e5001e189414e8d1f1d9e058c75e824717c9058e62888cf1f4a0e0c4638ad902c625bc585897c82c714242c18aef120a2c5c483402b850e0cfc87182530b2a058c067847118a211d4358891d123623f4414802b12450cfe0b1847108ea3144494891d1236425c49388fd1246026419f85091ca9058e143833b08e211d43588ebd0d0a3ce413e86f7125a058c20046f78b1e186c7368ccb030e3cd429a46858b1e0b7c5308a368d032b9c21a44cf928a240c201c21d054240e2185c97112b225ac78c8905043a1d8a143c33b0ea60b8c172800f1d461ac416e80cf05a611c4628847509ae0c2c201862b085a188475d85630b421a146138287099e25c44b98959117a25ac4b788eb0cde1fcc44d89e9152a4092267c4cf003a309c4ad896112be23a44a28963094221044f482a701521a6c08e8c00899f007461384cf067e14843ec8a4d0456295c780868123f1133e4ca897d119221ac4cb88f10cde21c43f9428792f225a44ce91cb050e234c79791b90a01100e0678c512092480420189a512ae25a44d589af1e8623ec33783690dca1f9c0ff89150e763d2c37b44038f8229045288a6f099e19bc51582a7080627644c188d510e2269a515c9451292254445a887093b32c9444bcc6b13011f0682487670f0e1f7c7fc8f3b054e147c3e08fc111e51f063e0903b04da40b42dc451fa09226844c18965134e23dc33787f286170f940678c51213209cc6138bf51e52225c3c387ad0fbe0c2c7a18f3b1fea147c4d08b0112c9147e28f8e97106220ac5ff87a314de42347fc8521067e256c4b089630942181c65848979e52309c0678a9514a2133c3379177043a1a242b188970e7a25e44e6d19d1b85225e4ba896513322d24488473d94a22a5474b9145128d133e4d2873d13410c2e3c387df1e763d0c153830b12c225c47808a2a86170a9c185896510b622e44af89630aca40644e68607195a1be41b581a70d990c2e3378c2706d2225c7d4856906163fe43a789d9099d225e4cb87bd13311d4e067847118a211d43588f070ea6225c3c387ad0fbe3dcc48e891b123e22b4427892506d2133454f88e30aee00dc1c68331196640fc2a64a9f82de3f4c2d48c8923aa20a244bcf07019e11c46288475123a246c4928927123e213c456887112591d4e491847108ea2494493891b0ad2247c48e8a9f12591cf64cf8f0116f1147e4b8897312b215bc719440392c631ac4b2433b88e2314423a86b1019e147c3a9833b0e7a225c5ed87c1121a25844b88f010806096c515909911e51f063378b390f82243c790884b115224145d989028f8319bc59c821d055a1f044b189590a1e175c25080990e32481a3e0c66f16722e141b488df18162ae425090990f812ce6483895b043a2e1459c4bdb95b22e145cd866f06d2302c5ed8907043a2ce2605c9730dca24125edcd61121e3c8442588a9176721c43ef4b858c5641242bd856f2132265244bc0cf18a23c1c7b0889715b22e142b78b9b921a2e344bf4b8595b22ce45c2890d171b35844b84b85a03e249a59cc97f203e260244bcf611e0e18ac0678c5104a647545bd8b391736309c44b892322ee1c643d687df10563dcc79084c5055a1ab434d8a5f0c0a3c042b18f9718b612844ad4b398c5623cc8248ab9203e23a239ec33b0ea6147c067847108ea1ac439e81630d123af4690856315722ce45bd88e911e247e452488ea96f7096c47e4b399672231a0b1c0cf04a61a140b18828918f23844768d6111d5058e0b78ab91672378451b807b00ee058c86988c716d70ca467c4b3995b2162448f8b1712de353c4824b1789422924585cd61121528de66f8de08e7b0cec3a9851f019e11c423a86b1146e094c34282711d9e1cf4564860515b209cc2c48e6f15712b664ad89031ac22562564caeb10a528de3588689049237e451b4ab9930225cc48788f504b63582546d1a712390cee5338927151a1ac42388a6706761d4c28f862b08ea175c492915515721c4448e8ac9123e238c64789190942104c419869a95932abc4918a490942247a55cc47114ce1d4c2b1858f123e24744918a9f8942292210cc101061e0c4c1638218951b0cec23a86b112c2246c8948dff207628de2a8885286771d4c28f80cf08e2314423a86b10a7619bc5338a371ee613143568605124e0cec3ef90a886771fac520850f0bae37342e682210346247c48d88ad109e2474250833a946f1ec43f190a90f621f8c3d68a51148219bc46888731302258c4b984a106d215bc805833b055e17bc34d47538a3e18ac067847118a211d43a98a370cde3d0c4d587df1b9a087483e8914946f26943a9c51f08e2314423a86b112d228dc3568753125929f68aa8a05169d1d4e3a986890aa209223a9c979019e094c342827304da09c439e91cb122a3b3c10e80990542104c3a9822e946f3a8c451892c8a3f033c23884750d62147c51b89a1135e10064ba840114e7260c2508965134e2ce44cc833f1492295c55787a322aa) (ReplayFast.packedGroup 6 0x240a06ec0cf00fa035402a802b1d6216a42d385630d62150450f84d701ba10940f58fa3122907ae06a836909ae1ac40158055143e150475885630b4e16a406e81eb0cde1b920f5c02b00aa287c4d740dd86d203740e28911153a24a20e2c7dd0f79037610e80dd1306058e2eb8f5081bb19bc21f88df1b9a235428f40d58cde01540158eb10b4e158c358868b143e23444398981134e258c21f8369006e249c136890f019e08744d587170e321d8c535882b0e9a04641c68baf0792361203ec07d01aa143c4d540d580fa1ac401580550a82269203ec6b1005601543458eb10b52158c2a08a1f038a199403e826d1db2037428785110a2623444398981134e23d44a8890f0d921b4c4ee8743023239042f685ef1dd62c740d580f3012a129c1db80d48233183c82940dd90de23344cf89a1121a253c47985150a2e175c72086c916ee366203ed03f1249016e4d090d7129d015601586b100b6181403e811915322a74758868b0ac609e402a81eb0c4e18940678ea31e520c2c06e8f29019e058c62e8f2923ea12848b6898281bb0374159806102c610d473c430b8d6204640158fa28567018c5a384fb07ae116a0b1c91912524074471405582321ac4015868b04f23ac42b18a9d153201f402d860500aa16e431186491d46309c27d8495019e24b400e8029215e0a9c34d883117fe2a34290411980fa016c302805500561ac43528eb1019e158c0b18c270566188c31085af0c861924325800f09f6140c08084951cc60b2c6d1816b0232045c0e58b4709f22e04185801d0dae133a159c1630d6200ac3458eb100b61a9403e85b90c5209ec1cc850a82c71ac4015868b1d62016c352807d0c36189c31285510b3a2e7c0078da3020209f203ec02b0d6201f454c8cb723ce3d840b1407d80aa00ac3588eb10d1601f465b82b3019e158c129833b153a0e0a19dc3db043a0cea02dc40500b61ac4015868b04f2094c7588563153a2a640678055123622b442788e3123200dc4968451123a249c01485090b7210a4494853b1d4607fc19f81cd106220cc41b8bff0e6a32bc37089bd19da383439444519236247c2508a49124d109621f8986880b1ac4015805b15322a7475885630d1609e403e859b070724b44928f1d12510cfe2f38e9680b7016c19f838312490cfe20286b100561a2c758856307060cfc02d8055084a09ec2dc8f071236247c49689272346051c505891c884b015420286b100563ac41c1833f00b610942d78429098a1d047838507192e246a214c6ad1e723e3a212c6b100561a2c1c1827c880b0e0c19f805b02c70acc0158eb10b5a1ac434582530ac6033c02a88fd02c63c1c7948c27087e1c643e88f5f0a450f6e7948c2708090e0e19f805b0d62033c02a802b09ae309c758868b146a158c129827307060b8c35684c507b616b47948405880a0cee19d8914880b101421f816382c623b2202c405084a267c4d28d4f11e5109633787190fa220ac2918b8b1eb62744473440592a623dc3c5888f13410f6e0678a3504e6158c61385b90c560f6c212843f080910964ad894923422bbc4764405946a309c067840522ae26944a788f312c211445774405946a19bc3a291c120d90f6e486890f1152241c8de88e1120610fc50d43839d46214c172800f236610b421485b8867f3d84330866700b6015401586b109ae033c10e890d121e22a448389151d621a2c51a85dd1eee158c13988e1067618ac03e906d13c61fcc54a8a5113ee3b5434d433b92021e0469c405b80561ac4067805b043a3d8451a8e671ce6240468f88e11e520f6a02dc05500561ac419f8e73070628d402d890f13560cec4d3405b8d6200ac1c18a350d16094c02d8e7300aa0cfc0678f29080a24044a98d4f12ad101628480cf07b621d4577896487b7033c3588911122a0f6c0ff8f771d2e1ab441b82d317390e0e358802b0d16094c7398055067e033c47e89271252353c496433f80561ac4758868b1ce6016c2b1859d04a6101447b88e911c628d447380cf11c20a842ea8509114a211c47d8e971062396c7018bff1c16025468889bd024637da19dd18b12a1058e4c389831a9e260202ac0550056058a143c101001d058e8f3892280ab0154485802b0d6225344918997019e058c16982e305ca3a8c007899d0d1609cc4788287133210b48d9428794863e6a0b1c94d00aa242c49180cf05420874358899712fa232401584d702c6214c4ce801d1d621a2c21f856304e623c41438167132a309c7c98f6d0cde01f43ba8890850f094449141638c0a01544858923019e0874358894d12fa00ac758868b133a158c139801d11e239944cc861b00fa2654613876312bd015601586b1153a248a015c33b08e2058c16e891d0d620a1c19d816305be3a8c170800f005609dc16e805503d63ca423a9155155e0e0c049823f04820a7c17f8dc7023a10942808495125a1a6c4188bff067d0e0e143802b03d611d4358915500aa2abc2388c511606467c3d289eb070601542388c51050e11d4358802b22aa2c0c8cf87a310621e944f5833b02c609dc16e81eb1e522abc250869b053e08f4200c11d067f42dc4914163850e00ac0f584750d62455402a8aaf08e231440b1826d167a220c510809302920cfc4a28947129a25448fa8a4912ad0cfe5818f29155e033c19f897912b225d447580370e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca40948aaf099e1074228840509360fcc2848c02880b26ac3058609080911464c3825b1116033a208c4510821142e07c8e2c85170e3c2a18b7484030ed40ba82010a3e293c4924201899e181c015850b040222741459017145e2602145c175149e249a100c4cf0056142c0ba87c514a2080404580cf175e1e02100c4cf0056227430389810f8a294401782010f9e1b843e48bd90c1e142c0ba828b202e13e43c085410c5e30cc1be883b04a62e8447a454190e61a6414f82b90576424447a8d8b23b9147e14584cf00562274285899f12fe175c07c84c709be1f1452891971275142e44e8c230936181c4bf44f995ee3e6c61144cf82ea133c0158ae3149e24a2267c9830056263c0ba89a7135e126c045895301f2131c21f84df0f8a29443b9848b0b7e465c49f4429856e095c57b8d931062199c8e6428b92a62544303894e840326544cb8607133105d6100858f1e5205d414589ab07e7269c4b189810056308c71f898c85170fcc100858f0b3a05d42b1828b130e26bc4b486090c1600ac901840587ea1f1c400802b132623ec46e887f1b76131c6bd8d8287eb23ec4ce8bff1bb23ffa145c3f305d208042c78f290b3a05d42b1802b0516211c45288f711da23a447888ef0a1210a2145c02b0402163c794828b0cc614242e3897d1312131c677428b87e600ac100858f02ea0a2c4b2895b12ba257c017883117fe37644818ac312350a2e1f982010b1e3ca4067858f0ac60a2c202897d07ea241c212cac3123d10464c483f512111016067802b0b1e11444c483f5121200ac561892087eb096c6a7428b806e033c015853b1332260c4c7828b080a06940f083f512223f347dd83b70fa10fd656189288517126c20884c9075e0fd41c7878714a21dcc3f5828b0d35101646a8adf0c2d0fce01582010b1e3ca42ce81750ac60fcc4d389ab132e258c47a898112a22634017841d21950fce100858f1e5216740ba8563080a0fcc09b899311de26244a5918b121104de09b88fb11da23a421288e6826f133c27e84f9026e126c4be912b120d13f64a4849b12ad133e267894d12ae251448085091cb9133e0ff84cf09f326744b4912b1229133e09b8c4916f110164d7898312a6263c07c8c5f093620d43e58fd709bd0fce100858f02ea16742b186090c16015c4c9895d12961674477858f131225ec43388c50ac60f5c25384a507b644d45a843db90622ffc3bb8bb487af09840ff850921b6306419e8831106e2ffc3708bb51c1a1dda02bc05711f623b447488f11dba239a02bcf2900ae21fc46e8987133a25a44ab841d17322004403873517f21f2c8668ea5238e049c24e849907e63b7a02bc22307ae126c25884af09562304431894912b625f420e8b9904c203e401b88010ffe1c1c5288057197602721ebc3d7129a25244a28e2b005d0f5e0ff82610dbe256c42d895f005e20c4419883717fe2f643708bb5138e38340938d8a840308040ba83d7080a0ed41ed899f12fe00ac44e8451893638ac5bc43db8b52181c4c0802b113a181c47a88a1080908060ba83d7080a0ed42b18f29184e16e40b783db05d21144303887311a2265c4c0802b113a308c100445185d2309c202899510de23344bf802b113a10a624d8201805e1f54601833d04010f6e7948405076a0f6c4bf894f00562274212cc5f09362e521edc60700560f6c44e440592c2181c4b143db932e308c4c08eb312a10f5e4948e7f02ea25941da802b131e260c24d89a11c22254a177c2ef04da24420bac3d712520f5c2cd802b131e0ed44c1849b0b6623dc2d389a713323ca42b18e7f12a61a4c0ba80f904c220c441b891117fe1b841368bb5023a08f414f8ad105e50f5e2d38f290b360ed461385b30ac60f5c4cb899f11ea00ac4c0889d005e20c441b8bff0dc2148c5c5811d121e249c5618b5f053e16cc47a8ce912a10f5e2d38f290b360ed461385b30ac6181c304860b132a23cc015897f113a126c01787d510622ffc7e68bb50f020474492859b04da09040498b5f053e25fc466837f098e10fc33f8cef1a0216f21dac9a5232626ba1ccc58f0a5d0e0e50483b4857b0af46d78e08867743e45808b73161d0c7e33685751b9a2042185c58b0dd10bbe015822315c500261208141001208fa159c4c71291080620e8833106a2f643e586370c8206c40ea86eb040235ec5538748815b0d8c18f80ac83d7133437c419586b2169c2398cfe824b252c4a48953083a239c01b8ccb06c20e3c53587c923d903763d7906881ab0d4c29b407d91c6246c738891880b7260c830891080ab04f40ca402b8d6200ac02a868b00b6479c54c8f6105d23ac42d385630a82287c4948925124e181c287874118b6339a02dc6b1005601542a0807d133e249402a802b1d6216a4358854111e6253c50f89a103fe169c4b088cd10de1a2c129856304da243406780d50e661d9c3ff86fd024a26942eb805b17322ddc70686091cad0356358802b00aa1504345826d121a287c4d08a511f36269203ec07d00aa00ac75885a90b4e158c3588541143e03544a9894512922544473860706d210fc337803717e60bbc262840f123246cc03b862905ca214a06ac05500563ac42d485a70d621a2c50f80d511ee23a447a87bd0fbe2944471826d11c23e6c47d40d580fa01540158eb10b4e1ac450f80d501ba25944b48163230e) (ReplayFast.packedGroup 6 0x2c8c6728c71037210fc25b4453887e2612195cf1106550f3e43d89ca8657268c1e78984860b0e840f4851b0eb62a5c52882ad043a0c144d4801d130221cc4cb832b0cda3fec34d8a1511ea1294253812b0dda1a8c8bb859907372c8457c430583d22a5c1568305023a3074195c25f13510c161d086b508a60b8416f800f1d462f0c216862104260c1432885010a062d1c2d1853707360cac194840c88a70e8435a84eb20021ab4310880d0a6e14c435a8101236e192c324864f0a02140c22991b889d7344c1d086b51d46188c7ac820d0862139c27584f10626194c12985630a6e0e840f4832f135226044cf8963087e39a433d45dd83d221ec28d875b1f761c240d280bb13ad0f3e21f8dcc874317740f48a9714a20ab410e8697092a461444a8c9d04be08bc04983a1079d198e3ad8d050b8a198a351c485088604347b24681834e1742331ceeb0535177628c85dc8c8719b454b82ad043a096459188610d8907a60f485dd94a2007427943c1803a1a6a0f4c1e90782247a076d0bf01d90f0601581e90bba126c49041e994a20ab401581e90cc61a5a0f4c02b0a361dcc54b8a51055a08740f48d5304e21acc405898f10ee260c75e88f70936268412d869b166210fc7eb848b0e7e0f020f4c02b0c86146c54b8a51055a087411186810b421abc5fa868904a6339450a811d0d4627944bd88ef131a28cc598895d087e07a42e9869b094a35241d8851506c634c419346a3952e285408e821d19ca146c52882ad0cfe239c27e89510d36178c59885d31a92344c22086858cde253a33fca97142a0474156821d19ca146c5288d8d15ee23b44c084f318ee0f342e98d491a261104337897e8c87294401586430b4219fc340c98f1b1a260a33fca51055a1a5c015866398d6308a321ca9714a21a3412984f317562852317c2371241146e528851b11b223040158d8d1189146e12f851a8b8f179c2a0451b94a2230454b8043007e019403380410b8e4294336821d142a362428d84f28c53166462945c794a213cc2e9825f0b8e22f454b8a1513da047419783590a62158c33d882114d637b22eeca51175d171e3c184a1118104be28d812e8b7b0d642378460863b0c7469243c987960f2434d45b9834e3eb21b7c34519d60dba2a1cbe90d2511661538050801311642298008882b105426484da8a832c3c51386408a1b143428fc2210e3106a628486f10dda1d0c366831b109a174430581a8899f2604250897288cb295c19784db073e361a202c405005d1046283856b0e6a1d943f0843d06d6272c15a8464880b437441843db8bfa32621afcea5080a1ce2036c09300d90b3629b835300e1017e21886bb0b5a11d401d8a5307520ca402f82cd06be219464d42cd88ea287a100c405100d015e0158411059a0f5c02b8201099e05d444483f31232247c24d83da88a3424c4184411859a015c100817512420fce42889fe859b0f5c02b820102ea0b3420883f3129623bc359808b149e25ec0678cb912122dec6b0896c8823080426781750c0a174c2eb8f2912a2332c8be86b3072a1a1a1f9c175099e080402b83d7059a0fcc2288411149e2542208c411149e13f445f82b30156251a208c881024a09c4136894d1202376420889eb1066317a228c3d7059a015c10081750822126c48c86b30116033c65c88fd1a7e2472208c9490d66022c0678cb9120e28e469f896a87e7104447342cd87ae015c10084cf059a23d447785d711da131c24d80f909be1f14528802f117e049447842cd859a0f5c2288ef507e51146166892087e7133c1eb892107b7249c8c88c1716f10b361eb84cf05d2015c10081750c0a00ec1ed82e305ca003c6848373182601bc794824711021a245b482cd0d4620cc8b4840c87b7080402b83d7099e033c1538a6707b6049459d8831106e2ffc3708ce922490f6e1eb80cf054e133c1748a391e8a20c441b87510dc233a44f243d780ae08042678175125a26ac527895723d20a744408d7704da36d447d8915032a267443a80ce853b264c8f78979230a460c71787c70f9e24543d186e10ede024c036829f19d223ec09bc8511cf904962398ee280af015c4968057123e133c1f980571236049409b849b1e9d04de02b8920824b20d43e5891f23da248202bc3f30402133c302829d00ae25744b1894510b622e4474895b12d2182c07c81ff04c2131c21f85d70936137c3e287cf14a21dcc37086990916383415c8cd680af0fcc302817504020a742678057132626344a588ef0c1618240928419026e104c4198f9b121209b481d869f049504de477858912f6219c462898907ae129c1ed833f019d049622888ee80af1814100829d0a3e133c1f988e70b12254430582010c0a049402b8f29026d147e267841d0c0a080414e80f90a3e23d447684c709c61f1452888ed18c623ea28fc4cf083a08040ba860508a300dc130828a880b098401b858901f21074548822b0f9602e468a801101262d4a145c5890aae15641b0814905150fce100888902ea080426783f3080a09c4490827704e2094c1748ce70c0a033c66588e3083a18142ac814906c2162401b838f0f0e1e3c528873b030218bc8b9892c880b05d45a243f3880a05d41f98411949e238a202c175149e246a1f9c17507e6022c52788fc87e7133c11183f3132e25f4067841113390fce0ba8a4f1242)) (q (ReplayFast.packedGroup 6 0x2c3c4108a5b0491137645e88d5010a020c0438057005623044628497098e13743e387c90f462f6452b832f22fa174c31e44c18982049446c44c197a2174c22988d506e60c0408e8085010e161c124873510021902124c085010234ac0be825304c6052445682491169114e1b88591060205bc22988d90062049430d855919ee045c2968f032232050a229c30115960dc408e80850102114c45481410272018c04f84ed14ea208452d817902921302276c25304c608fc16488b489830dc459780c10c3d114e180811d010a020412e8b1b1042296c0bc814914fd0c0622988d9060222a446e8b1b09d6206a229c8dd060222a426088c50082019c0218065007e429c22985c70b2a166c27688b88b8f22a402080670086019401f90a708a6133c45a84c1118a146c45e8085010e171c852814711aa015c31e8e0f1bb1171e45484c1118a0104033804300ca00fc8538453099e22d428d88bd0a6a0d6445c84ed0a83431c45644ed91aa015c2c4879b1181130602080670086019401f90a708a6096c26788b5010a021c27688d500ae18f44008bff0f463764464858f0a6a13041978b2b1179146e2558db31fb913b6040808310ca22f404c80b90e0a13ae28d88b0899f0adc12a8ad520ad114e0338065008600fc2e98dad14d90c0622988d906020904121825304ee0a7c45a90570ed623745ec8397099e2352180c45311b20c0426788d5072e2372267c04100ce010c032803f214e18ac02b84ce8603024c22988d90082019c0218065007e429c040808310021ffc3838a510172094c130823d115a22d40b9829f0602237475e8b512149133e04280870c7a374c2e985d50ac614c446444538082019c0218065007e114c04984cf214a160413384eb152619ea275c0810106099c05c44cf91ba114c049804100ce010c032803f214e020404184eb099e2d62275c085010e158c2c688d50bae1502267c2530c65121682b88b488a723741338a751036294402080670086019401f90a704860a7c63f8c6b0ba6007468988d4888f021404385c6808b011433d424985b20922022c0451a5510d651088ac8657021404385c711b90c8e0408087071e119c33d431d8c72457c8b04305815a097440842bd857a129c25286f0857b1a5c34982bb0be21bc20ecc063168e2a220d7c7d11056148c34a811d053e3c32097c1b10de902fe2d48ba0816f3e0418540ad8a361d6c54b8a51055a087400d84f30d2e0f340d7825f19ca285463881b90daa1bc43898743015a02dc635812f060a02fa05bc9831cee25d2056ca97043a29441d0801b015a06bc12f8ce5055a1a5c638851b09e60f3450a81b9009e1fc4376866d09ae111425b80b712a60af432185f4816f29441568697152e06bc12f8c710a36087467284f3079a28540dc86f10e861d6c63580b7025f0ab410e82971eca07646f340b794a213cc54b83a1035e097c50a81b9055a1a5c638821d19ca0f3428d844509ae12dc33684850eea044477582ad152e29441d080ad035e097c2798a1503721a5c638821d19ca0f3428d86f1045e0c8c393812f0b0e29d441286e1104229ac52d85e713c21cac049866d0a220c746b9832b03fe334417c82d5016e33b2195c94d0b7a2512191ca5109e62a5c0d7825f142a06e4156869718e20f3428d821d19ca1bc4393812f06463522182c2ad152e29440d7825f0d2e31c427983cd0a3608746728a1503721bc43a187270cda1d6c21f8a750eea206409781110e6e06ac2408d6d1a9106be528801b03d2088c1e840ad83d202b410e81af13520cac129825b12563a7447c41af952e0ab410e822f012628540f4801b015a26b44c283a10d721d6c5288223060a175c195869b092a12945b3845f08c611bc21a844700f60f9442982d31f7606bc2ee44478d72406c79a88530d5a35bc2b08f6b09da07947ab44358d72189c3528625001e040428091b708690c1605681e9135102b61d08a97055a0874528801b060a097c1178093142a3394336851b0eb6269c4c08f3109e61a5c6db83cd18e2133c37685bd0d46258c3ba858514ea044441086cd14d602b2182c25f00360ab45288c6b130621dc3368a97142a0af628d8a51055a13cc34b84a70cc5006e1d0851b152e2944156821d0c5613cc34b85d3079a0af418285e5003a114c336801b19ca28541178c7122ca013c3f886b10d760874275896b088e367c3ba46bb8bca0f347db84eb088e25aa358c3a114a213cc2e982bd060a007422986b100371ad4111825304ba40bc10a85a51786194c311801b05c2227a358ca5109e6111433685e5055a1a5c1e684d70a362a5c10e8ce5142a31c425b8663a2ca13ae1e6851b0eb60ab410e84eb0d461dd2229ca5109e6174c15e8305003a0e840f4821d12561ad416e86b106550af6331825714a207a415e84f3003a26a42e98a97043a285408e8d1306550af6331845314a20ab434b84f3079a18ac28d8a97043a19b412c8b230eea339463882bd10c204443768d9f10d11ac630d858d1591198e2298a51055a1a5c27983cd03d2146c10e895510ae2524336877512a213ae28b85e50cc5114e229843f1291114e52882ad0d2e13cc1e683a109ae07a428d875b152e08742298b6704b22c8c672822f18e206e422384b70d461bb2229c4450742135c0f4845314a20ab434b84f3079a146c54b821d04b2) (q (ReplayFast.packedGroup 6 0xfc75b457d807e45922aec03f2105156601f89da8a8300fc82a41fd807e07f204dc03f01350b0601f82c08a7b00fc7dc42d7807e0b5a29cc03f0ec10a6601f82988a5b00fc775451b807e2b6a101c03f04050ad601f82b489db00fc45b44eb807e3882270c03f1a9112de01f84b6866b00fc19a44dd807e2722267c03f0df1130601f86c6831300fc0c44069807e01a2242c03f0da9114e01f86f0809f00fc0274447807e1bb221bc03f13c110d601f8b1c871700fc65942b38566252a1aac5770ea90d2e8738d0711e10c8e03d8621085a3e7a0f7c65703de085a182cae10a010c065a3846f06a90b4648f89231242238c579891a840b1adc84a4087930612844ba40838876125c57d406d9a36140a004c141001214da033c7c509b5019613a8a3b04ea169409f82150336371c2fb8ff70a65017e2cb8adc808b31044844043a0e60ff432c40418966328a00fc03f003e275a01fc8c111ba01940208067007e010c10288a700be236402288a50106021c16888c5060a126c27088ad0f8e1f145dc87a314a222e46bb88bd0d2e4184104829f00da22a2168c05f00562362102c045114a08146eb88ac840b0114452805f11b209cc4564085885a003a040c5b1086230ac75184371c320854310800f0202193c00b850080bf22b404088b5010a22a402f8a75104a1b8482b82a111610206180834b010a22a402f808101060c8c102867b10462a4405c8093013216f445e4205808a22941a583230b5609bc10288d5042a1b045628e1905ba0b42191c34b008a2294137805f117200f41c588cd02c226fc29e836111aa0814191438b80be15cc1b4832286970104021806500ce00fc8528045114a09bc04288a900be019c0328043007e010416e8c451162229c46e80ad0657206c4e04085810a0c06462830110461f2c65a8305898e2302180c05f14e9021602288a504d60214180908111910c0602288a504d6017c040806700ca010c041803f00822aa445389c110462a4405c8093047e017c4e088250dc2159c14f832b11aa0c1424241ed84d64202042c045114a2aa445c805f008a2294040806700ca010c041803f0082229c2b98ff90f1e29ac38688210172270404990151191017e0f688dd06960114452830111aa0214462838b119204fc129805f0ac62d6202fc05f11810e2e2bc844686030c041a5c25f1151017e24d805f161d0c0602288a5042a094c4568301119a058436c859915d230a401e4301810a2374462830109362302180c085118a094c02288a51fba1f1c3e28a8514a21e8434b88c9053e28ea042c8ad04be099445488b506020c1446a820511aa0214043863f1b7e2002182c045114a1b043474301808a229430282558d720b741278852840b011445285790ada23244fc88cc83db099445a405f90461f2c7ee404591ba017c46c80650082019c01f8043008a229c2ba86e900be236413381ed11522094370882114b601940208067007e010c02288a700be23642ba80850102020c0c08149115a011c45a878d05ed07b6032804100ce00fc0218045114e017c46c8575060a22c202fc8dd00ca0104033803f00860114453805f11aa15c40f6802b11aa231446080850106021c24d84c7105e13842e985e70f8a23242d38ee514ba22f20f6c0650082019c01f8043008a229c04188b90056231460f88c082fb0264569405f80be22d4032804100ce00fc0218045114e07b445c85771ff205f445484eb0f0d07b62d6854082fb22b402f88b50d7a01940208067007e010c02288a7040a354c2b185ad214a22e42838a9b1fb619bc1b487930f09017e130817d1152017c7ea82d314ce22b202fc17d11520ba4032804100ce00fc0218045114e05bc3b4876d0f9607b42b185771172017c12a8acd115909564628083010e11cc8c284e4849309b45ac41ed8e6a22a404280810302052421a417d91a20adc12a90570ece29443b48bf90e6a0ba4032804100ce00fc0218045114e05bc0408087099e174c5368af702fa22e42bb8d2b023a14e41978369071505f624a805f1afe46120bcc34b08b50116022817911b20c0408e804100860194033803f214a160412441798082010c0328067007e01148528301023a429c0bc817d0afa160c46a88b923a2231446e8a6d03da237435e8397116a133c45441ed9972146c45e417d8082019c0218065007e429c6958733152a07b20bcc04100ce010c032803f214e0114852850906020474042808702f2158c2ca88d500ae17546e7863a82f30104021806500ce00fc02290a50602047485381790e662a540be81ed976a23720bec25302f905e6129804100860194033803f008a42940bc817d8afa438c46a417986020474042808102fa052485c825b04c222a44568fcb11690116180811d010a020404381ed1172011446c858f02f2235402b858908a605f40a4855d06c2350c6e94179808a2364180811d11ba02140408083010e00ac30d90e3118223145f28253093605240bc84e4808b099c0f688b90b160c0408e80448493099c02241ed84920c0473d81ec828740840a141ed8b2204740b780850102021c26088d9199615740f68149024a230c45e8a4f005622d446088c504c22a940bccb8f02f1130646a85910b0e0214040855d0aae0524302817d08a720246e94249860204741b9845311aa130426e88d90b0e) (ReplayFast.packedGroup 6 0x1fac21a89d31ad2172c3c883b283cf07744c08983002625f42f3801111da37644f588331fcd07760ee8907002223b412d81dd120e261c0cb801111da004c4be8935130207964428a3d1f99077642b81e512fe004c4be89870d5e065c015897b002223b4431894903ce16b44ad80cf123e09b407c8261054e0c1c25784b103ba1da43e382f922fe132c0fc831c83bb19bc1b4803704c2141c5fc87e103ba35a45a5874f06bf04843514307854e29945cb82fd1062131416987e1201e1ab20f3c6af2076247a0f2c397130d065e00888ed002625f45a1856b130625fc4c38197072e241a0cbc01300222d0c4c188ed12fa160c4ad85630ad625fc87182531aae3144015918512d6261c0948399148e293c558415398861ffc1af8bc08023054c008802b2309054e009897d0cfe25fc283815321aa256c0cb891f186e260c02b89d5002625f42f3898682a7054c483827921b200f448f81e52376167473e830715d2079c87041e58d5e25fc0cb8153120e09e420b842882a7054c33f897e82a7065c11184d7002625f435789830aca1acc4c3891f04e635dc0a98934832f00ac4bd401183ca25ac008819712f611c423a868a832f07944b5801121aa256c2ae859d12fe065c20bc4d7082d1576008868908eb09cc48f4197802230dc48f40118d5e261c4c1801312fa179c0cb890703ca25ac35989490d3a20d43e5801112b635dc48f4011930600ac008897a885319c44ad8c211c51065e21486af0056261c21481971306004c4be85e703ca25ac4bd90d912b615ec43180f90aba29448d7442983ca25ac86c895b04f234843458c2d12fe11c420bc987002625f44bd89830a0e179c02b89d483cb261c0f2890704f2004c4be841712b616cc540847512f62d148478949130610a44bf85650bce03e443185ff0f8e200441884e50dae397c71282bb1b1517fe2b285e717fe1e8c507876f023a024c745891e88530794483841712b616cc09b891e882f07944838417211e260a20bc013160a25f21ccc099085225220f2c98716261e8c41881e521462bdc4a441e5802625f476389828027105c00981978d662522009c4170ce200ac35781e512b6169c0cb803b002630846c0435f84da247a0e3c1c70a5e0ea457385fe802700ac4bd81e512b625ac2d3898714ba00ac4bd8013120e105c0cb88ed0d5e260c3b387b505a62d020cbc013120e07944ad85a7082e1abc1748a8104f204fc86c8015032e0e7429a41e58026241c82184170d5e260c0f2897f0ade261c47681c513010926124811d06bd0796015897b0026241c1bf803d082e1abc4c1841d05d2163c71b88ed006e098414586a11681066e778803d032d004e48f81e5033625ac009835912b60cbc20b86af130600ac4bd898712fe15bc5eb878714a213e20f2c4170d5e260c015823710c223b2009c4170d5e260c015897b130e004c1cc85d3139e095c07c88370dc2421c7668d0311d9004e0cd896b082e1abc338897f00ae004c4ad8c211005004e20b86af130615bc20b86af130600ac4bd841d130e0adc62585d30a5e004c2d488ec8337261c0158864832f04fc2d48279032e066c0f28e37101e2d7c83f48659d7225ea41cc0f9172d19fe11b891e882f215c4a48865130e24d4153802b12f603e42d0868904a6306c4c0867110c6247c84c87dd11da241c10e88390cfe25ac38287670f8a3084569883b22fe132c04a81f9098210d436984af082e38b2432c91f005625ec42b894901f224d44c382a7130626042eb8057213223b40ff826110c22fb45d8890690c325ec49a898707421d9c843485b93ba1b4a42bce7f123d21064c0897b1306015c2c485d716c120be5d28b00905301ec03b84d4901b3dbc267480b8ee61eb23e1cd750f8603d2362c6c519d920260d281a30cc5200e2d38b3e8fe7186c357802b15422bac6628eba8fe309ec40547dd8d5e3b4a3ecc5d70eed1bd659b80e504950e0e18d83bf07061bd23e9c04f0efd1f064ad84c712b91ebe6da81948f4307442604793883a3b2a3c6c07b0c423e9a3c1c07108bd1dde20e880316c11d860fe8bec847708ec231475396ca138a3a4c74911cd1bae1ad86ea8e7f1cfc4ae4749928a16244a9474592ba23bc2c4898e8e7f15dc4c540558386015237bd0e30d5e186c37b914f07fa473a39ec05d22a206fc4244457827e2b5c13c8bc908ae090239cc99323de3d8c831861b18c11cce1358ba08e57463478b47298b1a46648a7436585c60d9200bc01708c51c5e09f85ab1a991c4e1318bb68e1b168c6a6470783fa0be237cc1fd05ee38e417c46cb881e1b2a37ac3bf068d1bc626087968ddb240c27989308dd717dc29946e9836e034c25b46e584ca253a36fcc470a851b6600e8692814b029423146d78c1e3a9a176c25f05d91b5635b8bbe8da717942f184348d8f264426389848927124c2478443093a111a0abc1570d8b157c26746bb92fe2c044ad46b1887e241a18ec4c1086900fe01f831c857b00fc15e412f807e04ba1e7c03f079d1a9601f8868835300fc0d441eb807e07aa351c03f1395104601f8410874b00fc1d2468f807e1fca08cc03f02310ee601f83b88cc700fc66b464f807e385a321c03f227517a601f85e8866f00fc19b4633807e351a2fac03f1d7d17c601f8d3c833300fc0cc42bf807e0afa161c03f0585177601f87d28b8f)))) (q (q (ReplayFast.packedGroup 6 0x46143f889570b521bdc0cd88db122906863f885a9005607a40fa86f7219e26bc1eb81a083eb004421f802b23de25a43f881f483d3004421f802b23de25a43f8835303d207d67b187650f8e07d484c892c83eb00ac4c980110d5e47b44d741e98b522ef40b0892c834300ac4c98969083a00f48f491ef0ea607c4599892c82ef05dc4708e65120105de05687ff060e47820aac5f72089051e0d08155038e051c1cc81770fe228e465080cf06062de4418875103d2365c02241e982ee1acc0d0815504ee1c4475e85a706b906861cc8155038e175c02b814702ee17ec3598011147212f46508cab16f21424418883317fe1e8c3f785cb0756068413b87110ac6295c73a8b5d0a460cbc049840f023a0f8c12241a182ee05540678399038e175c02b8cab0a12051c51c8b7910661fbc2e681a50022172c24483af10560edc174804505ae1c220aac1770d7a051c1cc84c518a20b6c51c83b3019e143c0d081551aa601147b08f0720b106860a38ca102ee13141cc86bd21460c0c16d83b3147200446288cab0db215ac4188bff0f463f348188045023a09dc36782410b5a024c8cf414782ee07a40d08155028d06861cc81c70bae015c0f4817717fa022c00884730ac60d74444858f060632ac18a81f5098e13343e0886706be1fb441881a086bf00dc5ff8bf9176a2d2c1af435d80220e640e383b3073a1f843de87c083d301140bb86b3019e07a43ff82ad00220e6417483f7003a32ac2798509106220cc5ff87ef082e071c02b8a011bb227ec0d283030912297c1ae85630a71105e0a3817687ef05dc1fb8d5323210fde0bb804500220fdc138919087ef05dc35980cf055a0e640e38c6b10560edc41987ef0bae015c3f8830303d21ffc1748b451d7a158c1d98c4d181a07d429c84890e110c56008862b00ae0c5431c41a18d2611fc4fe417782ee068441882b302c61abc0e384f9008905de0d08831056605dc177869482ef05dc18182b307ee09840d0876902c61abc0e381ff0d220bc41698a6723210fde0d0883105660bbc34b41a182c61abc0e381770606004415980570732175c0d08cab18860c5628487ff14a21fac3558692838f3f5c4c741a18022068451c849b02c61abc0bb803b038e158c0d78744838f05dc18182b30732175c0ff81630d5e015c1778c4c83430e642eb82b302ee0c0c0ff81630d5e015c5bc883317b218f47c381d702ee0c0c2c487a302c61abc3a2817706060acc2eb8b7910662f6440a8ccf03fe0fdc41b86e102c61abc01d82611c1a06840d7c35908e6071a0d0c8671942295c724832f083e14d43cb8799023a130421b82b9034206f20bbc01102c61abc0bb83b3035e32ac263898f062a011413c813f07320e743d187e10f7a1f041208845012628e488e439d8bae1fb44188c0d08fe1a4a18ac2b30446058c3578011098e263c0bb83b30cde10fc1cc84f90a1e20ac7ef8718835f05dc1d9816f02c61abc1598507035e2b8c02285e70aca274415b8831106640645ff8bd914f61cb474281230fc219bc40684eb0a9906be0bb83b30022058c35782b3035e047417784c71aaa263a177c2a7019d06be0bb83b30022058c35782b3098e10fc266866f131e46442b285e70446141c0b78b5f1d1606bc14f80df0e321a5480c8831099e2ffc3928a7b062a06b4167419b827e167451f8e370a6a115c1ce819a82ef058c8c881758b3a1abc139906707e600f48704163873246440ba903b008a05d481d8f77019e004420b82ef1a3e058c15981e9043a00040eb84cd02ee307453b874d0ea2120425383b710620a5c74b82d509821b4a0bbc68708e6257418180370fbe1d9c008903b1a3e1a2431582b3023a04a465586eb08520b4c1b2824705e218840f98177165e193c1d9442992ba0c0c26286ad0fe618141d9873f1721105e0ba903b14723e34418875103ae2792177c163186e46420b1c17502c60c0c61a919082c70bbc1d9839902ea058c81d919082c70acc571816300890ece0eb898a8607075c47742ef819e0c0c0ba82b30d120ecc74b9191106208dc81d82ef17fe075c89243b3a322033c18182b302ea3a5c41887510d12004402b903b05de131c4f291df207609cc48488ef0e8a39021ccc1d713190c0e0eb898f0bae26320bac17503af131c00841758566033c1538011087e075c4c583990cde05d418189091fbe2b8c38c882b09f10e664c5850f1319075e2b185950b3a163c4c788ef195607fc02b88b282eb0acc181898f0a76004421f82a710ce158c1cc8ca1164a20c43f08721044205d44c689df0dc6151c0eb84ea87330acc4c6853b054e31ac2eb8607106239943f088ef21b23dea181c011054e158c31585ad0b5e16844c6895d11de32ac5a88a510d1d0b6e74d82df05c2003c2ca8aa1181e0b6c86483031555010e10a85990086155a183d1e316c223a20f3d18f103107761b9842b074d065e15c8d4118fd054e2cb861b00be3aea008c011130d004e1308b87002638345ef82b9086e078433b40139b4e1a52008c1dd1306004c4be85e7032e0044476898100ae079c483830702a62522183c1dd00ae26044c1801312fa00ac0cb897b10c60c1c28d896a860f079c48380cf17fa004c4be89810a12077402b89830bce00ac0cb897b002223b4338886318421074420803718962d7440087ff05620abc2578bff17f2) (q (ReplayFast.packedGroup 6 0x51c0de84ab019e41dc767401386060b8c222805b08ee39fc83786890b4e16b400980a903f60932181c44500b611dc73f906f0d12169c2d68a6700250bbe52883c085af0b5c0a381bd095639fc41c868485af0bbc16b91bc85df0bbc561868480b7051c00881bd0956479c02d8e77060620d43e58b870d09016e8f3805b037a0c947bb835d853e00441778b5f023a0102192d1e7028e06f425583070f8a0c545c180cf1eee0a9c136883d12890c1e5288f8a8607016c8f38147002206f42558e77106220d43d187650f960c545c1830706ba0c94136883d06050d76008906103790c9648185a708c90c1e0de84ab028e016c8f380111cee20d43e58307062b2e1c4a943078022051c0de805b23ce0c1c18a826d087612ac73b88310f4611340498241023a305c02043159872242a183c011028e10ec0de84ab00b6479c73b882b0ee2122c41a87cb10621d943d1822315c62e0c183905b019d0c1e6c38a6f154a0c941c0405b9e6e1abc54e8f77028e06f42228bf51a3e0c1c767404192a62534202894e802700440de801312a625344a7890111ce04a42024013802210ec0de84ab062a20c44198835106e1e8c5ec87cb0dc2016c66d8be309562384425890b01f215c40ff85e7008213940098638862b317c34b8af7221e3cb2183c4ab10710c0e5c38944858b23f457b891884ef30e4491424994762f241ab8dc6837b248400881bd1212092416285a7088a293c4f88e9f129506f6490844504920b1413691a5028e169c13b8519131e0dfc433808b002228e44a582ef1cee20c4419882b106e1e8c3b886e114ae4474245848d06360efc04980c7068a090480a87790efe0474477870f009e07fc13085ef1d0e06f414880bc858b09dc4c7824913120b142b185b30b3623bc18189211586252c17781ff113a22ca181c44504920b142cd80111312262c51c8302858b2624162898b002210ec13b898f0aca141c2228a390bce219c181808b12961a4c3ea866f05de20c419c872120322ffc3b28a7b145a043c3514303921210ec13b898f0cde2c4c28385e70f3e1e943d1871913d620c453d82250d350b1613b898f1312179c2228a39058a242458987a310621a6c16bc2ad019d0b1613b898f1312179c2228a39049224841368b3d0d2620c43d1911d01260fcc44142778d5e004412485ad0d1209dc4a5892104da24247ef917884ef431c490424984ee0b141248909088a11dc5fd424984460922162c94b058a242412b80111ac2033a13bc277131d0b161628277131e1684222847723290b164ae844513120b144c58a39028e279a162c44504ee263c35790c4853b09cc490427792f610ec2228a3912ba301c4c4824904ee252c23b8147124209b417782c50d2e319488f4277888a33f2124c97b088a2424718847712961acc51a8920848b1fa438c85cb0b9a0884104c3b1075a068c2ac41f38682127c52b41e9886e07cc26e41a1883e013c3ce419b88e638a2029c92d00a607a40cd8e1f0056264c0f481a1002210fc8f7819b149e47a44ab918512f2460c46d87c7122a1e8c1368209002a024c82741e9834226944ce85070336014c0158993002221fc0f4847323de46144bc8c510cde24b4527895723d22e1c46d87c7122a1e8c3b28721207609b41048ca5145a27bc3578a63012e02bc14f80571e5215943b041e983361a340f48273125907a60cd86870d66306c02b90351dc106860cd8053034207a4239903483d300ac029819b03d21abc35991e912ae26bc14e892c834300ac0f486b323d2255c35789af0336014c49683f3053a00ec0ca81a083d3066c029802b132632e48c2897923de24b481d89151c5e07a20cdc92d1cfe066a0fdc11702d5068602b8ee08337014c2cd89a50cde00ac4c98011087e47bc4ab85b311f609848f485ad135e07fc2d3899d0a0e158c43f89ab00ae3ca40678bf30ea620543e1836d083620043fe850d0821014e015801112d2014c8f7843f019e06842b185a10b2a267488089a51ec648143378747029246c40cd892c8343068406789ab0056004421f91ef00a61abc496903b122a08740fa89a51f6619bc2a541f5949e1abc015861b15422bac21981cf86ea46620d0d08500a5066e510891480a7066c4ce80530a0e26bc4b4857b005600448f7843f00ae3352029c053134a26bc4b4819b133a15ec0158993240600440d089571356015c79486370ffe201c3f587cb0f2621320d0c9ab111200ac4d7899d2406015c0d081cf140106864ce888911f6068442681cf87ea1fb20d0c5d50056264c0088499093a15ec43f83b1039e2a543ff81a10c75073e2ea8509056a148a0d0c1fb039e198a029c9af12d2066c4ce857b0056264c02b8f2900a62f645b0405380ae26ac015819b135e1eec3e491c7134a22244ce802b002221fc1fa80cf0fda280442681a703460eb41d8852d23de014a0cdc02b132625a40cd88fb135e00440d088a1134906860cd88fb12d226bc2c4802b2406068448a858f1bc2052467b832f006e096c68a878f0e762dd449681e9949e255a0d0c58f033623ec4b4802b1326022c0188957135e0684124892c834300c44d7858f0116255c0cd88fb12d200ac4c99185107d066e00881a112f210ec4b4802b132646148f7819b1ec61eb43b28a410f8e2e0c4d7908f2005066e01591ef002206844bc843b1326) (ReplayFast.packedGroup 6 0x1a8a16dc7411236247c014892b05b6284c3f483b704f6249430d8917125a068c014892b0cda179415785cd0b9e1994284829b1246122466342db923600a4495828b124a143c13d87df0fd624b42f285cd0346245a00dc91f00fa00a449582010c56135c48d884f009e1e7400d88190f0a0a2c492857306d228b421186028517206435a891b005224ac30d830b11c616641458c53058a01cc885867a851700a4879892a8037213c0278201003601f213dc5731721006e014892b125a284c35a874109ae246c4938917051609ec6b390f318fe206c2e98c91003623f43d988e30756162c5c8892484f7245c014892b0e82135c48d82c5161e09ec40d801b11f90b1635a891b005224ac2b185730b162494471861b16420854385855707322aaa145c917125a00a44958c8f055a23f413d857f0ae6162c491892523ae238a13dc917005224ac509862b124e247c336884f17222c3c492882114d609ec12285d3192245ac381427b8f3a1dfc22285090a2a248c1a391d7072200dc47142018e82246c493891f005224ac336884f125216144968bc70bae3dd458784a5094e206c410881914a22f6439b8c6b122e323c8ba8db9086e10d40d7803f11c6475c13a8bc1124506be69a860b09b9066e40d877314a2126c62f85c3019504962e987be80fb00a423e40318a0e2acc3a7880c80530f8c092892d006211cc48d802900f900c649681250056248448f8031124a248c1f1819b11c606bc5fe88fd025210140148928835f247c0158921125a126c0928031124a066c471892312320efc07c8bb9123504961f1812523be246a092c92d0056248448f849b0a320f8c2228031124a066c471884f006e15dc783874123220da45e687ad0f621dcc535848b1ad235cc1c18577006e0da45e687b114d635a43f1850f17e21d3c0a683b10d4501f60cd88e3006224940158921123e22844944031805600c4315812500fa24b2092c031124246441f1862b0d66015c48f819b11c632e448d8589125a126c7a98776806324a44968007123a186c018802880fb24840cd8899123224a401d88e3000e2474092858f035e246c01b841d05161814100807c824b2484494892307820f12018c92d000e24742ca819b006204946658b2f19ee38f482e803104f61af416d427b833609f4871419b858a00ac4909191033624a48dd90a3125a23f448c82b701f20fbc5cb419b925a00ac49082c507ee248c0cd88890789066e003891d033609ec1e043f7800e2474162859d07ee387c48d43f7800e2474162845711fa18ac0158921083a00ac49082c51112247c7a989190936142a1fac6c91a660fce1998520858b0b141f8c02b12410b16162892d07df126c00842c587de246407c8741125a135c1f1919109be1f1c3e2876514a23dcc86c82c487df1d0426b83e304f6428c0cd89292322246c66e8f7287c72474003892c87af122c1d883ad0c650f1648d80111dba24621e0c9190056248407c891f0936001c48e89231aae24a41f8802e877f247c0158921000e24746ab8929005e20cc5ec85e71232015c62143b3924a209c89f806512510eae2c68d130c361afa1cecdf907334324007438184a62e840e9c26522c5021e04384a50942217c21b408790c625ac25984368027004c26081cd104a1b8400385d7010e1a448c284950d6a3a8c1ba82f303a60be21bac0f109fd004e00984a1096a218c369401390be004c4b5435f8bda0f12192c62d07da1a5426082b908690c561338d1685af253c015898b12fe269424d89a50056262c07c82d70607051c26f42d793421f145288f4885a3386423d42939586249213bc43108de3d647518dfb0a06084c0808bc3001d09c61f7848a837b168c1ac846f086202f41d4813d007504be24a8a1c817b11bc5a38d4a815726944c591d918bd022e1348fc680b7159c62c8c69230100ce00389470082355c0194041805625144a7894b00222f343d683a1019d00ce4a7802b1296254c00884fd0116016c4a68041005e179c2b281291066239c5ec8033128a1e6c5ab860f0c1a04ba02dc02b000e251c48c805b0f5e211202dc02b129e254c008894b09fa251402d894a8117001c4a3894b08e6251402dc1471ab1004e25386d2800f00ac00981bd000e051c02d4013817a2ff404581bd0022001c0098929088a11dc2d38276802702f400981470b5a022c00381bd00b7033c83c8918802711148208007002602f48478c27003a0b42009c05b000e00740558445002210ec0de84ab002502ae22280ab01162ff42cd84768157016c0a38007037a12ac055405b8b1e02f40458031028e001c008843b037a12ac02d832f089629043d187c5106235ac18a405b8956433c02d8692817b001c00881bd095623f405e87a310622ebc06740bd888a10ec2558b1081571b6402dcc171231004e22888be800f001c0de84ab088a004c05e8f8b072e3e32009c27123ce11dc2cd8b44800f06f425581470156001c00986af1cfe06f42559008800f016c0098683002211140038015017a39dc14f9091031902f60a381bd095602aa003c51900b6111423b8e7f06fe0b5c0a38011037a12ac0038f8c815334dc22540138152004a003c43b09561114418882b0f461dc4149844d089629148e2848b091a0efc18d83450a1e031c00387790e421c3c11080bc815309b412984451cfe))) (q (ReplayFast.packedGroup 6 0x1b0c169801312f600444c281d5120e18ac07c87b505e623b414f91491efa04740af40c3904a1b844108bd9002625ec008898503aa241c43186050c4a0d9473e88ed1c2a37bc71c8ce8810f04745aa4013930e00444c280e9072a004c1628a75103629443158445130247dc6354013802226140748445077e0e544a48983130e0b1435a893513020a9c21c82991036208440c882518fe29443f187370dc217945c48a65010e1d2c1ba80c305e60b4c35680130c3625fc287857514450dd64c18987072a252400880e90532206c5288445126a299435a8495077e0dd2184c01d1d2d03a61ca894901d2075448340e987d6260c4c38011130a0c244ad858501d10fae1ca8949053224d44118a911036294416283ef12fa261c184895b072a252426b886314ca3a5c2e983cd0f66260447685e507d612da1f7c011130a261c162830912b60e544a485190afe19ec40d8a51126a468474b43c5899e157c7c443c1854a03cc1794281848608fc09f828086130c244bf8011130a0f144c1856d07810f164b5846f078a25f42d18d4b168e06f42fc8d4c878b135c0088987130a0c244bf85670a0e00444c282c50cf6206c5288a950a32218c4c086d9176a2d447e786e8861325ac1ca894900222614052891f130e0b1418491a11d12273c554890686130c241ca8152861325ac0528011130a260c18483c1930e03a6074893482a710c435a815282f305e43c143bf923e0efc35a8ea3078a0f042628395129200444c28987126a0b1415381d5120e235c47683ef12d6314453a87ab18fe20641b085d3003a1cdc8a783990d750fbe1ca8949054e0b14008898513020efc1e084d710c611141a4867b00a2206c4118a5115223a5c2e983cd0bca00741cc84b707d6256a1dfc3bf130503a61ca80e912910efe0088985072a252449a898713020a9c1df43e38ca613bc32a43c59d460b8c48f43c18c0a0e544a484d70022261433688631d46188c313898312fe26042b68987058a175c3ac867b0ebe206c4108a510fc62e4c6e543bf8bae0b1463f43b3815a0baa1ccc4310b4619421cac425120e0e464c38935015a206c0088b1b13090e0e16282e0869f1b04216842f001e371c80082df041a3dfa1a4c011130a162c2ba858112b625fc052897c849309d412442e1802229d44c242db869e1e0a162c2c500222614132842512910b16008898504be241a14cc011130a29d4008826513090a2e84490a0851316ac59f41d58022261412c81d514e9076e3158011130a15b42c2830912fe256c0528e4d12d5075649a881b015a261a089c8190e6e20845ec866d1a6a3a1461d875e81d300444c280e910362d8a074c2a714a2225a05ac6a721ca342407280e90b22155c1b88eed02b6029462880ed016a26e409f832f1e060e545ac809120861a7c1298093123a473c2818f09230a2bea05ad0e51a12029417082d3016a00ac782891d125a47547b08f7712563c9c53a881b14a202b473b8906816b475470e80b501fb001c02940b5a3aa3b3c8c2892d125644cc47e40a5814a164459f801710a2006a052c591167e005c58f801a802f16441ac8535014a005c08b8a7e802f005c052859106b233e456085fd0146118c06b8e3b0121005e2c88ac1014a17f41ac80b5002e186c88a8cf9229e2c3400780a306e2030200bc591158202942fe8b3f08e60d6429a813902ca2b941418b2f1852003c16c80fd0c8a191c3eb801706210296052859106b214d409c91091582417c8458463215643fc03840a58b220d648848ac119f2417c84580a4816b09341ac91090b2214d4560816102ca2bf401d8555014601c41a48062816709d45d040af8c62359a00dc0291256247c00d846f124201f44158819163623f4496849b18be338c36c85d30e2e238a03ec921124e01f4494891f124e00a4495892d0936318c5e5883112462a141ac8b0f163621e203ec92d124200a4495891f0ee246443a0884f09362a3c2458919075a1adc0cd8b0f19c62c6c2b188e311fa08541d980750c36319a00dc91f124e00a4495866d109e246c03e84d70e820804315801b0c0a02bc3f483b70e6e24b405a871900d2184c0ef81d503c2076c08989251246468c2bf85d1122e0ec41d68299090e1224144846d0d360d8441885570e6a166418a88e280d319b439b8d35142601a43fc86170ae60da4059854c8227181435a81cd0c263a8c4298925103a16348a78f6121122d1c03180a308c60d4c79a8e0519b23ce205ac92d005224ac33687411a6a181448d884f0cca142428b85150a1e172449189250b1a2cbc0a489170d4627740f08723052a3eec64782af11fa0b1431881311c26238a059c66d0e32044c406830b08ce1772057c62b09ae246c014892b10321e1414589250ae60da430986110cf602d429e401b840201f448d8927005224ac00d87b10e6e1f8c145827b1249006e03e82010d6a1d0448d8927123e00a4495884f05b60e0c00d80af14260edc3b8827b124a186c48b892d0176129c1588491091a0ec41d784c50d5a0b4c14b82990442069435140af9236247c014892b10320a2c492857304f61f9449684a70cf602cc057891701760ac437743838e82246c48f802912560eb41c1828b124a143c13d87df0fd624b42f185ca8707247c1d6884f0fd21dc448b892d094a178c24585cf0b9613340d381a50a2a) (q (ReplayFast.packedGroup 6 0xac8c28017000e014a00bc0bf002e35dc02b80cf120603f405f804112221074015804512021ac4202411786d210fc5be40cf808202fc0158ae3002e35dc07e802b019e00440298147093602b41df4057802e010411b82d6806714b41394017802e02fc02b89010066014a02bc0fd017e015c07c80411222238400b890d0ae246f442581d71a3e033c00881630d621f0c8ef890b2026045c3b4876d0e6a1d943f087cb145a10f46b8836b0a820e2c618411783fe0fbc07e405781fa075c05f8d1f002e0104067821d054200440b18057087e477c42388f311ee23c433780f90a0e46c43908b7d0f861f2c3b4836d1ae21c1a02bc0bf002e0104067801102c610fc8ef8057134226643c5888e80af03f406782a119d21d9c0568052802f010405f80fd0056033c0088057002e347c0298ae31eee051c24d888d105620dc21f87710dc235d4886811721be240208bc0cf008202fc44688370dc23ddc07e8117005602fc7bb8041019e223441b86e1221a20d43e588310ea2347c07e821d14ee3394661812b05aa3fc202bc04100ae004405f80fd0056033c0298ae31eee051c24d83e9074a1f143e780ad0dc2045e67488e080830a740208d5700522fd40fa4041853a355c05f80fd081e010205fc11704f20c0c0ba80fd0056004484782b300a6051c24d80bf1e520e4460a426d887e1c843f68194822f00a4029827d0fba00740ba8303155a03f4008849b0056001c136818d1442045c5af829f0d3620c45ff852910561dc417787c50482028c16781ad0212051c06784df1d8a136c21f90171f2a0f0c245848d063614b213ec17505ae0044029827d06070c0c014826d108a0a72181c01102ea309c07e802b00520c0c14e8473159a158c2d680531e52126c1ae8699106220dc5ff86e1221a148c290811d065e2d7c79788928607436414ec02b00a64614003c02b000e033c4a38a65106a1f2c07e80f9060509f607e849b0056051c13e8965128a23a41d28da907ed09f607e849b1ab2307c07c895284e7124c24c848e832b173440485ca82eb00ac067819500a646140038397128e0a9c53288370dc23de40ba891c832b0044014826d032a2aec75e4195a35a015c1368881019e03f40eb802b00a63ca424d9077075905de1a9853481fb0a741f580cf0056252c48482a104e609f44c788ef04c200ec1f884110b1e03f40ca895d0e8a104c3b5817700a51046015894b04e623bc13e898f07e2033c008843f121200ec4c581630cde06544f2898d201a1d321f8c0cf1212262443a898c84fb00ac14e90370056014c003896d1aae0a74139894b04fa058c0fac59503e90a76208802b129609cc4778261053a438c440898f0e8a25740ff803707e205245ba87351002014c4c680571f0d0fc61268028853b00ac208829d04e623bc4a5886713160fc4422895d0e7e00dc1b4802902c61f744c78a9b0cde09845ba873114261cdc2a6854f1a6a144c288860f0d450fc6015898b0cde1044067829d129609cc47789890ad6141c447890900a6051c0148a210292105c34586af07e1105e2398bf112b9104601580fd81fa25b21f8c98f019e263402b8e6e853b10fc008427384e600ac14e427384e616bc357868884e700ac208898b1296263c1f88011087e014c13980cf000e051c4b68d7712ba2c043d68a51015a0cfc48480bf131105d613981751a411046015862e82c700ac207898b12ba2424337836902c6263c208814700a51046008843f115626320b1c011087e00ac06786af00a6058c05690c2881f004426380cf00a60a9c24d8838880b03e44174041920201040294177819e00ac02b81770bae39821fbc1ff07df033c41d82a700a50fae136802885670acc4a8894f12a6251421f88aa87d31d244a289510fb2254a1dfc7c507490eb64a689451296254c2bd879a874b136c26f841d1fc90e5609183488723294462f43838aa6094211ac021004608d21bac0cf12810d261d883ad0ab10b863058ea6858b136c8d48fcf0869065e12686dd0319030e21b8de88027136c23683e9074900460088985002625ec1ca89490cda218c1c8890705c225f44c382c5123e030c4bf8383103620844128a510fc61b8449a8a651b7a3a5c8c284af0ba60d240518c9901f22f842b1819705a60b544c0843504a2130428781490c2215221a4c01312f6261c1ca8949002226141c8890705c225f448f80c312fe0e0c40d8a51126a29948c28495095e36f441286e1104229ac1628863202a118c47683590692256c07c917f006e065c5ad831c85e7161c0c142e1802226144c382c50a320b848d08c7e85c30e544a48987054e24d214cd1030685076e2f281b718fd075625785e30a85057e2f282af18fd03a605686da818724d400889850026261c1628a75104a1b8440d897b0742241c561894901860b4c5f040c38026261c008898501860b1453a881b0742241c5618a51105239f407440c3858a00444c282eb0026261c061816702c224d452883a1120e2b0c074c013130e25245328e97230a174c4c091a10bae02944c1861b103a344c2c6914f028233147d340c3926a030c4c1861b0daa2cbc4c3894912fa0b1415382e1103629445a88980818724d40088985018625240238987120e0b1415680ad043a206c0ed867a818700444c2826505c224d4009801105d218ac41286e10186) (ReplayFast.packedGroup 6 0x18fc01a836701f213945fb849d03f900d620e863f03ee06d41c783891b4a03e417a84e50992127400f4013819e09cc26b842512022444219890d0cda212c00880f5006a022405c88e103fe011421f867d104220644118bd914b61cdc3e5818105e6418c0a785451c2a2dbc0dc8013093a362a05cc011039a033c1398425120216ac07c867d1032208c39b87cb09ae09cc0229063073e138a044c0f5006a00442198273019e240426b84250cfa208c54887cb01f202e404982ef145e125404440f5802210cc13980cf12020734212867d01ea16ac41187cb10321cdc26b8273008a418c1b086cb074503d62198273019e240448884d7084a19f441286e110461f2c40c87371042296c486884b002223840ff804520c628b41b580f91bde20ec42c80f509c635c471c838b093606cc10141cd84e60cbc1ac89050876125c5e940cf91fa09cc0678ea914e9033e00880cf121e24544848273109601140cd40cf84e619b4425801111fa0b7448780cf1222245459a81cd11fe3ab4470858704ce19ec2a1843f1032146c25284a702be1cdc69d8437035e09120e6c8fd121e243428780cf0f0210cc488801104e619b4425891511fe2cd421f8b0f1032146c12284a707e1033e35c88fd05ba073403b88530c0a0ffc12788e104e6099c590890d0202134c143891505d2243c33d80cf1042240c3f1827a839b0a1c35c88fd05ba0ffc12788e111fe243c139866d1096004400781cd2002188c21f84c504ce19ec40d88190e6e11b41b08d6f121a373411084ea850f1ae447e82dd07fe093c47082730b1615d4481890d14fe2c8463d424f84de085412782870625146e48a881b14a236e4425801118d62de41588495094212940c58435086e241450e88210fc6004448a8273120616142eb82dd10321cdc5ec866d1e4210fc75688e10a2306bc01f450b84e613fe2128253157e442a1ffc2dd0d6e243c139884b002201ec31084fd10a613141ff8407121224540cd8b0f14ea158c32c82150aae10a42ba890c833710fc40d819b0bc60e4227ec6210da913e610e904c878f18e41e3863e89df20ac27944df8cde137a270c43b233d12de23384b6815f164c05743d780420f5a26fc5770d1d08d611a84e0828f051c14e421980ee086219dc37f0675136e8cc8378899701ec61744b7a202370a057c733015d0c8e35a8322838b15dc0e244b5a3fe0a72107c329041d12ce78d829c83b311bc0ec43fb8b4a0fea18ac58b062912c61338ab4816f162c05b44af80021a8a19bc025066d124e0118632891f00942f844898046171a243cb0f053902d623d80b483bb165c0ee41378b3e04da040c6b7010111f630e87a888f7167c428447984ea3bba23bc61b165d11d61bf8c8688e728a413c4471a27a0c6a233d0ed053911966ae82d688af292c14e4451936a09e2219c9b704e510ae1948f0285ff039417f4429a05e0d72212c25f164d108664f82d1a3aa094c6eb4259922a0a7412c8956800f001c1684281800e0a0220dc0071bc9105e00386c6879f001c1e74413800e35f2047c007011d104600384fe881f001c8a34405800e33221fbc00722e10fc60038dc487df001c87443eb800e3eaa1f4c0071be50f660038c8287a3001c78443bf800e0f421d6c0071e990e960038cbc8743001c7824397800e3c42035c00700d50db60038dc08507001c141435d800e23e218dc00713210c16003887a8607001c4aa42ef800e11e216bc007135109fe003827e8567001c4d6429d800e26c213ec00712cd09e6003897684e7001c489424b800e16ea11bc007134507d600385b483af001c4cd419f800e16da0c7c0071365062e48a849b1211051e7d98146807300e449641879c4a27143fb411586d6045404641759316269424d8fd882c729440088f77143224dc1d0890882a33a5c62f8936828f264c4b490630e8e208c409899c822b1d3c30a40ff800e359c49540fd800e259c4bb8acf133503be003892a81af001c008843f0d8e26c464e848a819f004421880570a0612542378ddf019e24f4487897304be3582067c0071e220044067884b121a23fc48089050a1e020447082670aea0c7c33d89f50442208440c80970fc60914046885a819f097c7678081019e239449d87cd1265033e12f821d1d9e2e6c040831f118d030e00389b1135232b44cd40bf800e3d044d440578d6a1402029c99323d234a201cc007136205bc315895704ca19b443f8011087e014c4c991e923de29d454788191046209424e8499092e1cdc54887cb0dc230f483184e306c2015c4d28b0106d6030c2108b2d0f2e1e643ce84c113ba1bfc373851302a2067c08a8039043e027202bc61b0ab5014e0038011136218ac4ab826509ae1ad402089a51356014c2d88431017e015c66086210f6d02fe00389b10cda1ad402089a500ee0b9442986050b6202fc35a84310b62134c281850108de0b94125825101de062c06b83d9098502fe00389b101fe368c12581870316063c4248a311339015e4ab8265125a26ac2878943002219b421f80530862330432c86511d46214c10882e51bf625e402b904b1229015e135908111a60c12029c43f0a1e19b44b48fb30ae619ec41088190fc609ec3a780688083186c016402b8896113404b85f08053001c43d8941135202ec1a440178f5a2c02003c0071cfe00a2003c029002e))))) (q (q (q (ReplayFast.packedGroup 6 0x31404f86d3062e27720ccc1a7079d062e25691b48303110c2234163970e0c6a0a5c257045904b628c83ee816f1dcc05b83b1091502de3b987751bd6088429640338ba600640968e7d02c6052c03c807b07ca18940198d09008a06a40c08561031626bc4b488fb02922c3c4108a5b016d062e0a481a900222c3c40d882114a2296c0c589a710ee23dc4b285e50bc60c545618f8b12a6129c0f4418b83522c3c4108a5b0bae23d44b180b78ba641a418a811d0c6a14dc19780b6830301e403d86251a12174c0228e7d0ba62b0c12881490aa633ec0cc40458c4a01148a740338c4a01ec33680111e5200744ce845705f63b040d589ab10fe250c2f085df0cf625a44c9843f1036206426380328297006409681631cfa00440a58f29003a2674880845705f6186c4d5894311f617842ef818112d234bc33d8221103620843b98a6b0316004421f887f00ee00dc5a589dd086a06ac4c984c71ae906ae35a88528303186c73e801119160d8433d881915861cdc0a9817ba0c6264a0a5c5d300320604313800f02f616448be834d06ae14c409c814a82f7006409681810ba639f40bd816304a239f42e981490aa214c408e8ac3033306a41c0867d096a208452d81988353444447b858b12c9060600c85d3025a39f40bd8163030215842ab81490ac61644587881b1042296c56180010352255c4d788fb12d207fc18a41a994a2146433680111f16129425381990372114c39381310222043c6c44199833223dc83489648333175c4a88e3511e906060c0818b9146003a0c0c5d31cfa05ec0c08f350706433a0c0c59122fa2ca41b883570a6205940a5c141029505ee30d914f0b1a2bac29790891e6a0e4c5618fa682c7174c14e83ef003e186c23b914f0b1a2bac0b2852f21120ca40228377001e2b2c0a5c063013e0302022c40707fa3a6c022412d8ba6006416e836505c61a7c35382e5025a0a741f7801f22d634240bd412d86ca0f9435482e50d4e1a7c17182dd05a6174c00c812d0a3245ac684817b02c6052c2eb8c3312a223d44b18ee915063a0a0a5d111135621fc4a1895711f6176c2ec826303fe19f4410882514b61b847748e4b0c86114c393896911f613748fd8315029604c20b1c5d322d600440b184d7135e269c43b8953038e23dc4b2819b0e2505ee8a7858d039d058e2e9801102f6062c0cc81a9030225940b1895c83030a9c13183e50b162c3c22c88251cd6125437080f1035612947438180835721dc3ca8866835324fc0b189368333254c0b1894a831745ac47b816311dd0606153826314ea2094370819882f726bc4c98163885a0112096c5d300223ca400e899d08fa00b44d5887f128617842ef896911f60bec013881b148204b44c98323085a195c81581c1037e024c78f84e10a02140c22a8978825b131c21f866d1026206c40c80338ee61cdc2868d751b3a0d240194045a2d61634844878c803f0b5c2eb82b2803301140678005122209cc47085871e1e20845ec881b14a2245464f8901109600444878019166a150c30584a5094e0c944e34019920223840ff82730b0e24545768f0e800b004c00f81631212004c30d80050032033c13988e102a6240c2c5812d0b1a2dac8a740058026058c48480051222033c0bd801f02a505ee0b18909000a244435a80130c36033c1398903008a23842c58729025b23fc067890104e63c3c40d8a5106122452022c013000a244400fc04111f90016002881b14a218ac06789151eee43f2002c2730c560014485801f008a240c2c2850b0cf5011648a8013019e09cc008804505a23a247a3401f803e18ac59a8914803f033c4708273193e221c52a80cf122a3ddc34a400584e6033c0098421025a001400f412d9f0a007c096816f04e6033c4808579161e20845ec881b152a271c7618d1107862454008890f0fd6294413980cf1202212c006833f094e06a2096c2730af22c3c40d8a950a3217ac0938d3b0a45007e008843f04e6033c4808579161e20845ec85190c56243c7f78df51086044c170810f003e04b40ed8914800b09cc06789010af22c3c4108a5b03fe30c40bd81810022033c480851902c634ec21f82730af22c3c4108bd91036294454a884b122a00342f3835f0942129c08989c70a420e140024163819e09cc26b816280a3183c3068567023213043bd829917ba17ac31682c4800b111c3be915b06860014244401f89821c8a009c0cf0026242c4878273121a159c48a8b271eee2fa45a84013921a033c48082730cda212c0088519002618ac48788ff0316135c48a8b271eee06ac48280bd120615cc33d80511036208441284a5094e294453587e30dc23a5c2f2857d086e1df43cc81b3084631e400f81b58a1e3a0477d41b38a1e184450b40bd837a02f42fc870c8357033c48a8f7704e624040088bad1ced062e13980cf02c7109448a80f582c60baa022c915092a12840c58a1d1209004e47f891504e6033c48084330022004c48284a1164e1162009c84b122a004421980cf120209cc009890912223b6407a850b08b2129c252890d1386206c5288db908a61d0c41087e30eb612543c0866d087e2874481804506d21d54240900b0cca06aa07ac91504e624346358b27150d02e6122881881132c3c2508b18808b10fc19d401384e6033c219890d00221094009890303ce19f201ac41d0c6e) (ReplayFast.packedGroup 6 0xb670d8830802f128c5894007800e05aa004c6b500f201ec216862100ae195c32881050b4a017410b40078ba60024077802d07de0b5c11b850f072e001c262801704f202f413e836900221ad42688ea306ca188c054835d0aee2b1c07087e4815316941058652802f1114003802d072e002414e823700221ad42508016800f002435a802d072e0b5c2e9800707de0a7411b850f06060dd41538011087e02a42d287b30a6209cc08e821d1fc61d340a540a9801203bc2e98007015200b41f7829d05ae0dd4008843f06060a9c1cb82370a1e0d7405b8273043a0db47f186690e9a1d74116811d0a62158c2d1827d0ec618142e0808b05a63eea05bc35d002208dc181862b09ae0b5c05b827d01aa03b403c842d0646038c28040d584c200dc2bb8369087e143c06a40e380ba0412070c74718dd03561aa8bf30fca1f9c266822b0e7614f40d28d9b03c503061b282ff085a015a05bc7b30862168c145402d800e0fbc05b802d027a16342e9800901de030406a8079178a0ca40a9837681ab466c1f7402d8ba60024077800707de02dc30d858d018201dc03c802d042e195421880e28183187c0168aeb001e10b47de8654816f43041f740a9801202a4216807b000e174c35a8ea30c420fbc42986570ca20e642c685a503de018408381bf01aa0de41de840c815300242e980a909d2139c05b8b47040e3a8a05bc0a901de002405b8ea30c360fbc0b38b2e816f002405484e9092a004411b8397002f0b5c28782790872131400483050ba63a8c1f7829d06ea188c2f285e3073202dc00b827c815303bc00485d307de0d94045861b0c4602a41ee81550a6e16940fd8250815303c41f7800901de001c0838b6d05ae0d94045861b046e143c311800f072e0dd414e82790872125418183050ba6018c1dd80c501c21b4c201827317de030418b81170f3e295c054832f0b460dea08bc51f13b9041e030805d098503c607780090ba6004425d84b9168e0fbc05e82d701da09f414e862b09ae0d941ba808b0c360fec11b835d0a1e0da401b84df06aa15dc05687e504e608ac0a08d23071903b630283650115038e5e28f35229d022e35a86ac800f0b5c2e98009000e09e407680ef02e603b408b400781da00243608445020e104407185d30012041c1f780ed01de0dd416e8103088a001c139808b0e562b2c1ec40078d820a7422280ad0e0a03c427d800706ba096c6b0801081e3040c07886c1086210bc13e806302fa084c5dd835c820f00242e983ef053a03e41f780e301da002407785d3025a09f416b82370a1e12540cb81850b4a0d7436a86050c960d543ef8a4105ba1b041868269020d065e360842d09ee0b64188864d0da9061611b82d70a1e1254360865b0ca20854106860506ba0d543ef8a4114ae0cbc29981fb09fa0b64128412d853a0fbc07180ed00121b0407785d30862168c70c8399007604b427a84fd05b20c3c0088ac304a606f41ba412d874e102468e40e381da038c08bc4fd01dd038e22280ed00120b5c2e9812d0826143c11b811701c6163468981552065045e2c686c1053a045c57c412d830a10e4096418584f2174c16b800901de03b40b9c2d90d8218ac26b801115863a6c13b829d06ea093c139823704fa02b426f835c825b03bc16c80ed15863a6c1ba8273072e0a7c2e9821d1fc61e7c3a683ef046636542d2835c81db0fbc004862b01de135c16b829d01da16342d285a3046e0d7413e801115860dd413980ad09bd03b600486c101de174c09682d901da18141f1820d035503b607785d300121b0409682d7053a03b411b850f09a6003c106865b0862022c278827d04e63be41ba835d015a1f7c1aa412d885a102c32840ed8d822be4076810102e6302475681430a61045e0808410815302a413c4107962609ca07cc58d07350026004816a818f10ec2458deb07620d1406387d280130c6c008811704f2125c21d818505ae04b400480f9046e143c0eb8197020e01940e38272820f075c11b850f0b460c6c0088279092e10ec01d8417072e041c17788cb16f9071e1cb8ca6832f0b5c0088185025a002407c82370a1e075c2e9827d032e16fc0e3835d0aee1d8a0e3c6b70b4a085432d8c8119e9065e13e8197046d06f66b08272832f004418d80d710162f3208bc12d03ae0b5c07c82370a1e004400485d3179e0e5c20b811704f9061616b80f9046e143c008800906360c0c14e849b072e10fc38c882b14ca0dd2083c3971bb903e609681d70ba6041c0b5858d1a2611dc30d852f229e06141fe80f8830b1cf432a818515f905ae00f829c820f088c01980ee808b45ac2c68d1308ee186c29781391dce05a48a78045217a195407cc39319e9027e76480ee8013002418d8303082e004407c829d09362e5c1538374802b176c2ec8434801303bc00480a704e5002604f829d003e04b40eb85d3044609a425e8009192a005204fc29d003e199c09681d706360b5c18280a704e6027c14f82c71b8e0b241ba8acb044209f4083827909561a5c41887a3089a112c04b833110b5041e1ad823b10a900562e987b304d21adc0198047020e05ac0fd88550029029e10e8374813f0a7400f812d03ae0b5c1348d19047a04e40de85d30f6609a418283750442027c39580a700e23f2c0cb84270c3a163432840a795960d441f480a6837b0a7435b801e813f)) (q (ReplayFast.packedGroup 6 0x7240e186590c3e040403640218042267400c801d133a390c49c4021803200443368017088a064c2bc817110362a545288a9700420934056802f044d09360c98171003219b40089101041310fc16341938412064c74482c48327082400c80110cda093400e843f127e064c277424d802e0824126857f050e007474486ed0d2a02047bb424d89ae0064336824c850f082400c828723b20b16008801d18be3d9a143c28708360d2c30d86b50862054c14cc05f1642303c0d5428789ae082400c866d002e0936222867b10362a5454b80ad0042089e15f893c8413082400c420d8c361adc3144209a20200443368943087e3f8c53c42078bda12942a141dd8d82165c04e84311aa22d1a07dc4830ba102762cb846f10da00ec30f81dd189e0834007409b81f6027202cc4310b2e194200bc059002e0a740eb827304f20acc2f3809b046e0044283843b0942029c1ba82ad0d3620c41cb872083f735941e7409b813607ec00b820683f7005c093c12701c1026e00b8059011e005c0eb829d00b20acc2f3827900221284349883117fe09cc0fd865d0faa148c04d83f683f7005c14e81d704e6016415985e704f200442508693105610ec054c413050d005e0fd80a9002e242c4a6899d12fa128489940a98cda01640088017133a02a412c8c271e5203a2054c99d0022128400c8f4510622a140418a74802f006412f80168107094c0708e9d0151005e008843b003219b402c8017094200347a281931055005e233801713550166041829d04f2016418d84ab04e6004421d800706ea0ab434d88310f463a42093c2731d92093204fc09f06b9010e30d86b70085020e041825f0009020e04182991209020e02c8005002210ec04181270411020e10e8fdf1286020c00e822718fd026604c825b845e2af434d405980b209e4139829d058a0042126c25b06b9016602c81fb849a241202cc66d03f6004400c843b184e01644ce84a1003a096439088310d360ab449c42598032087449c405983f6096400c8011087644c402c84a116fd0166008843b12d2467402c89a484b307ec008801904b212841688c470ace0204899894e85a3096400884a108762dfc00c425983f626942b3825903f6309c008843b003219b433d82c790323f8c4a14017802219ec00b881a84b3006412c8081015107ee008801903f60a7413c82c5800e0dd42508099055a3a6434d41fb803207ec126c24d053107ee008843b003208240fd804101c23d84093c43b1ac224e4093893c83f710ec10481fb094210ec6b08b7f127216044724209933a44044a1825f04110a664bc801d1c8624ca145c0fb09610a1e7f183748463087404c843b16fe19ec251849f10362a5c68284930461099e6238c270ce9098e21d831e84bb27e4077424d84be241211dc93912662c24498401593ba0d2400a83b883f7099c21441278a1207ea063c4970876113426b8305082e2f5409380c68047001c74682d6802f290400b871b004508ce6698e950ee908ae24b8415089619b4263906317aa0c64093836e84531344751836511ad087e4dd8522842f06f4378420b84d62ea20f3c5070af2079c52c85250bd60684244804d1c29079e19c89dd03cd049e254881680472a5401184bf1482142433684491a161dd4247844f045227ca012c5090bc2049c2914023969a082a010c0250042008c693884a81a33bf44028567169a10ec28482130a4a113c22580d10a120ad41a4836b0df5084e19c848f0d9a14b425181eb1bd5082e25f8434841308740fdc0990a3902c64b9850912dd01363078a7510321cdc516856d104a1b844108a5b17b2206c52081ff019213043cb81fb009a0a8c0f182f9037202c40c141fb886a06840fd91dc834339240d040c9854a0be406480cd13e9081e0fb827283d30f1c0f4420389ba130421b85e9068229620fdc3cb079a295a0f3c79703cd07de12b830283df07f42f4863883d3068431f41e78bd2078e20f81fd0c81076e10e82ab019208ba0e7ca2d0a2612ba0e6c21f0d99071e182800705ae181c0ca41bf95de09f20dec2d51bb5065e23d8b1e832724fc89389a680fb29d403e881880a319b453a88190e6e11b41b588230f96206c54a8050832310fc7b940f781ee127451740f1876203c20c2c4991fa105f623a83f282e70e1c1c289d281b311bc2188d5b0a0a036422f416b883604dc0c741678ac6103c39981a882ab0f541de414b85b6018a0a2c265128905064a98df5129904f60ac824c825b26344c4885d131d045e00383050b9608242e6410787a60ef2082c37505ae001c2e681a50b9603c61d783ce80ab028c8b5859317920d6c1a9806300e2056c02a40ed8322064c2d8803c81d3128443e4067853a09f4159831b082e107424d839100cd038688580ee816f15c42b6835c8153088c12e842880f70234257407980f216ac1ac89b880f30044052801900f202a405b80e1087e01ea070c0a5133e268453a85d7103602ac5288c57143901ee05b80a9014a006403c8011072e038c03d80e081c7269c074893c81c3373417540b78152029400c80790022029421f823705ae143c1cb807b1c4e0efa054c0a5003200441cb843f09fe0b5c11b850f028a40f41df407b843a0dd449f8b1b0ada175c40d854314a2125424d8a1d1ecd01e6008829d135626944d7843f04be19ac02ec21d1285) (q (ReplayFast.packedGroup 6 0x3ba07ac29d02fe0c6a062c069053a003c1f5800705ae00140538011046e143c21f824e80d3003c03680c500d2186c2c6914f016a03d4075892c81eb186c036858d016a453c0028f7701d63d8463f852705d903ae35a861b00822b2414184db05ca0e7205ac61b0d6a054c21880b500be214a073c4db21920d92034c00f000a004403489ab00ba269421f831f007223ea034c00f000a004407380c5000a003c03680bd0c56135c0088f7714ea206c4108819104a02b43f186e1127624bc49e8931039a143c0da827b087e01a2073c3b3036d0316007801100da031430d914f06c229d440c873701ea05ea062c005002229d4112807f802226ac4d2843f0a1e0b1a007c07f01de01fc007892c812315cc697400f81ce01fc35b806d0122186c2c6808501f22c842fe810304fe0814751800f1a1210b451b84bb19b1024603f8005002204940488925087e247412a88e281230494073807f000a00440408f61012203ac5c680c48287238c094c369029d0496073806d017a01fc0088927124a03ae7b0843f1b9a206c0df867a81cf08cc03f892c818b24ec2878933039a2842048c93d12e63f84457407f800a0044092807f053a029c1ba8d5f04f101fe09282dd0d6e0014008806d02e2186c2c684771d363b248a78ac9217e059426284d519f2039c075832f08560ca409481430122194442480930ba6031403f820882e30044092843f05ba1adc002806d02e226944a189ab043a0c7c47d821504de0c341898eff01b60fea0b8c011087e089c0b88259043a35844b88973063e23aa12cc93b1266239412ac4a10f9904a67c1812912650496002801104aa049414e8237014e0b5c0038375087e143c156824f8e3220ac34a412580da001412a8011049e26944a189ab043a10fc28782c7024a05c405e88fb061625a2092c011087e26944d5850f0e421ee43ba87ad128621fc4c98739063e19ec263843d1aea23ec29f812504d9095603682dd0c36163423b8e9b014a45248a790bf02ca448a127c06d000a0044315823309ae05c405e824f0cf606b44b0830b11e5093e40d8821103202b43f1893b126224f40e688e504f6143c126c43f1dfa01a2119c005044f004453a822590362a5c05683f9126e24f40cdc4c7033504060808904841310fc43f8915128625e44d588fb1ee208743d3879f0e320aa43b885150a2e0d2427641e59ac209e20eeca2d029f177401b814f1b62153a0e6c93b0ae624c20dfc573123506de4a18af5126506b62ba857311d1064e369832d0869060625081298876280a080c979015a24ca036c017015600b413981d7020219741f78375072e01b41818193072e01041d0406d85ae1ad414e808500d9040601681d704e602ac20983ef03020c0c08083750252064e1ae8153037d04a602080ee820300b414e818107d60fbc20982d704e6029c05586b50022075c1828017046e04a41ae81930ac615a413e843108de330475184fb1bf612540d682110cb218140804193805a0dd4016829d04e602b43ef81d70156104c1f7823702520d740c083eb05ae029c0088017032609f40d9843f06d23754696874f0666048c1e7419387de1ad4008829d0b6210c42378c2b1d4613ec21f8495015220ac34d4181805a0b5c05586b503ae09cc14e8017030208dc042837500db0d7403681e4830300b41f7841304e6075c094818106b904a60538011025215ac21f8d2c830300b405580ef02e31ad416e824f0c420952036c6c106ba01b42c1827c82031a6c12d8831106602543a887ef045a0e544fe40d7860a11bc1fa827c815700b418d829d0022126c13981d701561b64418882b0ea21dc416b865f06360a74008849b060a105c06b848d06ea285405d812b072902ae016831b053a004424d8273000e104c053843f154500b63368021015621ac4ce890b132a00b44cc818f1386206c4108a510fc636dc008820718ea111c21b8119087e02340e68232805b0084055890b133a19b40088259184e0074080894d005a273a080c0ab133a00740108c2704b200444ca866d087e1c84418810102e2311c04090f482e334bc0084101933a317c4c440ab80420404008801902e2269400e80aa82fb032c62f4171802e11143368101002200642b3867b1036008454a804902e2141c104417194a2007462f82bf1319040600b802100320404195817d02e2005c01080190202004421f8567152a141c7948523003229443368775044a3cc20b8c01700420064080817102fa00747bb882d065505f600b80210032040428380110cda10fc16389c082e3005c010801902e2040419581810102007408085070ace00443368a9514a202b40248a0f17ba3624091812b003a0044112869b0792129c21a89dd02fa24c20c0c01d02020cac54a80ad171623920b8c01700420064080850702e202044b48679002219b41044171802e008400c81011eb60cac47d89ab05d21ad408085070ace2a5454b8b8b097e174c2ef827712d219e44d5887f002219b440c82c70cce08b416182ab0b720602080c4d70cda11144d2886f0202063c33d881b057e267a080c9a5003a04044a782b718fd0406080881b02e20204898867c82e3267c4d288f3103e1f6c3ab8ffb127504064d280ad127502762f98695036e148a042c5990c362c8410a86590e160212036c46f0b2e10c404e81dd168e) (ReplayFast.packedGroup 6 0x2a435b801d002219ec2a1881b092a126c5288695053e000c18680e505be24841a78ea3003613ea055c0131272027416040a995860012053c81b103220942538a510e6e1b846dc81bd086a027e51684c0813307e40dc8182812b1ccc0024083853e31fa03fc13f049501be492857511c500ae002835b06a614ac015405d87b6001201fc1ad12c2162c479402b80e23cfa014c11513b9007e157869a803300142378178802f19b421d84a10a1a00aa00ac005027604cc5a3814a8027088c002c015003209cc1818257003203bc00c8005011e0064008829d04e60dd40f28019053a00541f58375060600141598273015a1d9c0de87ff002e004c18280a504fa007c16b83bf10621d4450a811d00520d7405f81ff138e33c430482f9083213740ed8436805b18241e74029814a164c0b081771779005e00c8011000a0acc14e8015060609cc182801303ae179c4e8883110661d443f7802d0cba005c16b837516620654302806e802f00b432e801500320c0c00282b304e60a740eb89d110620fac3a88661045e08b40958123023a006414e801507d60c0c00282b304e6075c4e888370dc20dd40de882b076e0044165883117fe179c290832f012620cc3f780ab002e0b5c2fd803f03e2017430484dd01ae11745a381cb033a17440148f6480bb005400c8303000a0acc139829d13a220cc3f780f1109900fe00c829d002a0fac1818005056609cc4e888370dc206f44198bd910621d442f3830511660be4320860903b60f0c18e402d802a00641818005056609cc14e81d713a220ac008843f0151006600c803f005a25e400a8957225a250a016c015084a001401f89af005a004c05289690b0a19ec41286e110361d6c54b895710fe19b4008843f12860a8410e81bd164634bc08889ab0882017408986a280bb04442ec81b90b8a14b414d403f81c2005421282eb007e29440568f9b127900fe00a8425005a004c002895300ba16144a280a5128e00fc7bb8e4c80bb0054212805d0cf500fe00a821d125d004e008803f087e0e5c11b8013000a0b5c05383bf0a1e389a01ac3b50069017640d80ad125d00861be8119019a10da00ac02100ba049c00a405d800a00841598273053a08dc008801f05ae029c1ba850f055a0e5c21f8fe30e4220ac3f6869b094e071a00ac02104e60a740028011003e029c1ba82ad002a09e42508098802b020c010829d04e6017403f8375055a029c16b8005003e1ae4008843f002a19741d082dd13f20d7404a869b106220cc41587510fde1dc450a822f18e60f5c08f84c51ffa045a04ac02100ba00440028083014a0a7400a83a113f20d7432e827d05ae007c14e84a5094e125421f827306ea0ab418284f307ee20c4049875108c628546788235065e047c1a483630e2900560088021000a0174041843f053a09cc1ba82ad014e0b5c00f82b3060a027c34d8831106620ac3a887210fde1dc450a822f0a2a145c04a825d0d9a0d7467883d7002a06940f5409f80220084002843f053a09cc1ba80a705ae007c25384a5053a09cc05687ff0f5a00141598305011e13cc41887510e42285428a85170d9227740d7843503623e1a041c021000a017414e837505ae0acc13981d71a9e027a03fc011000a0084139829d0636126c00f8c5f10621e8c03f8d6304f101fe0028021053a004400f80ab00ba0294033405d872e0044010823700ba01fc21f8005056609cc14e8375015a0ab43ef801f05ae143c27c8fe30f7a024c415827d0d3612842de827880ff0044010829d0636126c11b827306ea0eb410e8831087e1c8428782d680bb008411b8005056609cc00b80ab03ae063c1ba829d0bce141c0088305043a02b415687df087e34b43908dd50cd204ac418832f07921d5c34d822f092a31c4049843708ba11bc13e81191f51008601f80cf010600fc01080cf002219b400280c5135e26ac4a1805d12f224b44fc88fb0b0e08c202ec0c5007e250c067805d135600144d7887f0042004405289690b0a3a0c697881b1042145428b8a970fd62f6403f88fb1a1a2cc44ee8015086a17246bc407f818a00fc03f8020818b033c00880c514ea206c0c08100818b00fc01080cf002219b400280a5018a10fc07181a90cf6081c40d88211032294454b80ad17b21cdc6db8c7507f224f44728437086a175c28840e38022033c01f8021018a001421f866d13f22ac453a884f1036294405687751b6e31d47a2893d0a2a145c2528558818b0014062407f93f224b203ccc5f0d2612844b6403f800a00fc4d789a5122a097c4e1866d00fd00fe009825f002603ac03c80f51036208440c8a51152e02b45ec873707f224ec2b688e51b6e19b4002801118ea10fc10380e3086a175c303803e80f303e4008802d01d600144e1881b14a202b42028f4500f2128408040f9876624ea07ac887138623ca075c0051222038612f80051222031653a881b015a24fa036c46f0511003e250869310561dc42464005800a003c036842503ed01b60078ea901c101a60ac8134801f01b40088005001e197c330866d05ae001c034853b0c36163423b914f074245240358375018a1ad456482dd05ca091c0a9839d09b5031614e82ad0636105c24d869b106220ac3a88771045a08bc6ba83d680d30e5c007c005002201b400780690606031430d858d229e0d8407a80b501d6)))) (q (q (ReplayFast.packedGroup 6 0x3cc2004c0030022002443f89a5128626bc4c9856d0cfa206c411882514821f2c370800b12ae47a401a89790876125c0c5841509ca47cc37c40358012000c4a1800b12ae26944d7856d0cfa209437088230f9620845358bd9132600fc4968005134a26bc2b6887f0022014447d81ed006a25a2028c87f19d21ed471c91931c2900fe00489a50022051c00480031286002c4ab89a5132626bc2b6867d002226740c28507088a208c3e588190e6e20845ec887f0cda0dfc21f84c720c603dc516836b0a1a01444ee81ee801300fc00180090022262c4c7894b126e219c23889c3040e116415380a6807f004424d8009000629d401cc30710350026001866d14ea20843f18009131e11c44908005008e05244ef400994ea206c05480110936000c528877318be28640dd8a7510321cdc48b8001125217b421f84c720c61b44065848b124a0c84289852c8007000c4d2894300de014c01c88fb012a00fc4968969006e26942ba84d712ae26ac31580111f66035430286130c2200243c2853c8013004421f89a51f6615d44d5850f0cda284c39b854d1ec605240a684c5095e094418b836506f210b4206810702aa002201fc8fb0aea1ad44d5850f10fe004433684310b4602f401f867b044224b441087e31dfa13ac2a685470292181412882e31d75025600189a5007223ec2ba805309ae01bc4d589430c5619b404a89690616208452d8a6b0fc606cc7d9814e812b26744d288fb0aea1ad44d5887f002219b4218843f04ce270449682211036208440c8823152a29043b987e30e6e3bf406684eb12f22acc637846f0292131412882e52365014e001806f13562694008866d132600e447d8575090e208440c88230fc61cdc3e58efd00a62f344b44053a3d2264c315866d06fe10fc2638c3d0de2014a044c31922060ad201cc003007201be001800a807f098c4bc400b800a2b0c49640038006002c037803f017e06fc492406f8112002c0378003002202f404a809f0aea24ec4a7897114ea0a9c755409f91d623944738099894237f45d3409580de022400180bd017e004453a881b14a2246448b8b251239022603780890022246453a881b14a2248424d9140811301bc00585630006004404a8a75103629440ba80010aea23bc0cd88f4801701bc00180110cda022433d8821104a1f8c3708001001602fc4928917124e246c48c81b308b20a9c0da815f094a007e253831c8017022433d800110321cdc41087e314d6296c40d8a5100de031426b80030a3218ac008866d003e11140678099133e23cc4b08fd902be00dc25284a7086e111c3cc877d001631e41a38423099a367204cc67b0002209437088190e6e20843f18a6b14b6206c528866d01a211641538e97094a129c04f88f512c61a9401b809881a3254447389451dfa0da451685dc819f24ec49888e506d2077205fc5a50129022603780c5000600442d180bd003e025448b891d0942116448c401f8cf6206c52880110112007c4a78b2512e1007e33d881b1482289440c873710421f8c528843f0cda02fc250844d08b225444738dcd1dfa28b404b8221003d022633d881b1482289440c873710421f8c5288011087e19b449d893d0112239449985e5145a3bf457880ac818b0044336867b1036208440c882514a21f8c39b86e102ea000406280cf02a21164153849b094e263404fc6d3036a027a067c67b103629444a8894b03aa143c0be40c58cf6206c528892f127a24dc0a881d50a1e032a05fc67b1036290451288250dc2206439b88210fc62944336894712e61164153815f036a28b425380ad8982064a037c005000601940568ac300dd02b60028293000a000c032862b0cda02b426b8ac3017e249c33d882114b629ac3f1891b0366050a05fc005015a2b0c0018065002219b405e843f0cf6206c4108819148229443f18737144a245c493850f1b9a0884511891d11c612843b78efd012e007e26083350da6007a056c0a9124219ec00080110336249a001c01d000602b4001801d017e24ec4a78ed10cf502fe001801d017e004433d881b14a20314044c0891265033633680d0818b150c74b8f3c817f19ec0628003017e135c613801d0c56004433680cd019e20843f18a6b14b6206c3f58a510d2a3a5c61988e7128a028409440cf903220843f1862b002219b449e88e521f6093449840cd800a1ad4218846f18aa356c24a8542818b19ec00e8003017e206c52880c5007a033448b8e97123103360028a51152a007413580cd019e04745078e971299033e00282290d6a09ac7be8241053e3cbc05186f50d36018c24a90f71fd21404060815d0c9206aa066c00512722f0449e40c5800a1ad42188cc11d46281c6fd849502760f9c34d8fc5191d02fe00e8011002e02b605f8567127602b44a740bf92722534056c2a718fd005e00e867b0a86206c24d8a5112960c2449b4003802e311c8988081000602b41754017800a0a4c33d8005003a000c05f80c51586004440d8819152a29044918049122e247447187f7002d031633d80050102085413a8ac30022206c40c8a950e6e248c507811d01da031480084c50321031600286dd02d902fe0018811015b00740088a5100f1000e00280030525006e00d8df11eb9000e00e80a90006446c36f881b092a2a544918bdd065e006c22d40038152444c002821504ea) (q (ReplayFast.packedGroup 6 0x29548044017802e00340108c8f006901460028017001a0084028841b124619ec01a881b053e30cc54a8bb5023a0e92028c005002e0074001800d0042167c03e90f308de206c52887eb20123cc48028495186605e40ad813317ce046c302819d1402248a00bc005001a008400e816b0cf6206c5289005152a14a440c873710422f640088543094a000c01a80d3186604dc33680171d2e0abc4738193086e10fc2884017800a0034010801d02d619ec40d8a51200a2a54294882117b2000c008801709ae04dc1bf892f11ca456c21f8112804300140108003001a02942c8824900a200443368a751036208440c8a5117b21cdc000843f1ea631fc34984a709421294499897512e623ac15781930b0e10dc288405180260014019826905ba37e45ac8e07002229d440d8a510d2a01e414f86b9061900860548021002229d440d8a5123b61b62010c00d0152008420d867b10362a5452886d9009b125400d4021800a02a403e830100c201d2006c0050006165c00684310042186c35a8153016a017c02c8659026e3a8c0d581c31bf60b9c0728ae10821012e844800480933cf425091368043003421880030d82186c14c400d800a000c008800d004200e42e98045003900e653a802994aa01e2010c07d001b004c0018011006602a4005ce8902a2317c4a5400995520012001c00d134a002400189af0ada19f441087e31e850026002800d002210fc00189af134a15b44a1887f0012135c1bf800b12ae19f440d88211032209454a8a410ee62f6439b86e1145a24b40248979007200844ce802911f604fc80a85ab1f8a024c6878532805315b40ff804d00510126005895708de00444d289af0ada19f440c8737145a20843f1843f10fe012414488fb076a02341c584b280930014237892d134a15b433e88250dc220843f1881910fe19b44ce850d009223ec01884eb18aa07640de829f202101264d2899d0a0e15b433e88250dc220843f1881b152a21fc33681ff00922adc559874f02320524260825105a6016c72583370bd22962024c36b09d60e2c5f540398176128c1528e4e80530f1c70a81e9083e0a8c10b402180261cdc516843f0ada19b40f9850d03ce012c1528673037a084a006c00500060044014800d0092448433d881b1482294462880510052314400180390092448433d8001002200fc10388250dc2206439b88210fc6206c528866d128e25c449989591d2e3abc53282a706d228b401081bd201601ea028c4a108961a4c19785d30a6e01fc2974049800600e40088a751036294402484a11f1501260148003007229d440d8a41144a209437088190e6e20845ec8a51002200fc1bf800909ae251c4b8893308a20a9c7578e9714ca081c5168021094e07f40f4403f927e254c04c89748073001401c8029001a02a4008803f0ada161c4cf88f30bae020c235403f8cf6206c528891d09423d3a01cc00300a1003601480030022063c006867b1036294480484a11e7a24cc4b7833f12e900a60018011007e0124890867b1036208440c882514a21f8c39b86e1005224a410389250002245c6dc891b1232116474b82a7004206f43aa808d039d00a60098003007e0124890867b104a1b844118a9110321cdc4108a5b1036294401485190012135c0088053040e00042028db900da00e42538091088e253c4b086fd11e61c94098803702162dd201cc003007e012489080390cf502466dc8001088a00442538435086e111c38e8701013a004c4a288e7006e026a036c005027e40540378fc50599014e00280290012000c01f8049224219ec40c873710421f8c5358a5b1036294426b80110cda268449f895312ca3a5c2e98369145a053c47b813f202a01bc16640498052000c01f800900da012407a881b14a2287424a8f8a809300140148003001200fc4d0893f12a62a2c09784588053014c0088003007e063c33d881b14a2402425384a5152a012441087e317b200a40488db9086a027c41286e110321cdc008866d012a253404ec2a7145a06f4260409590421f8c5ec85e71aca1e82048c18f009219b449d8939125e29a42838d650dae027418e40298006063c33d88210fc6206c5288a95103200444cc89a1127e00a44b2850704420242029c011000600fc0c7867b1036294480484a7094a125454a88210fc62f6400484d70cda0dfc00c8109012a248c4948053067e246204ac009000600fc0c7867b103629448048495003204241bf8011094e129454a804910421f8c5ec881909ae19b401480531b7210dc0378095013f265419f894e812b19ec40c873710422f643cc8a2d0232107c31f8de3191901be002826b0279014e009818f009224ec49c892f14d2141c6b28a7b013a456c24440298022402425384a5031e012439b866d1332268449f89530a0e02741538b51057a10d43fc8a2d005101460548928807f000c054803f1252245c49291210cf602a4336801f803e004201fc009001a11bc01f8563167d00fe00180a9002219ec4948917124a19b400fc81b0fd6294442789271ea6181c6358b790a1e30341588483017100360548925000602a4494818f0cf6206c52882e9007e36e40088207152a012441089230fc62f6433685e7001a35940e8801e807f000c0c78011040e19ec40d8a950092294449d893914d2141c0068695094e02aa01ac67b14aa) (ReplayFast.packedGroup 6 0x844076401784ca255a009cfcb0009002e764802a8013186c0208ac909b60b94123839c8007002c0018009002e006c4968013000a25a44d785850cfa206439b882114b62f64008853b041600cc05490eb12d219b421f8d3511f626bc4ab81ff0b0a47f401b8315021636c40ab401b8016005c0018009125a001430d914f0b1a25a4008843f041602a457588fb176e206439b87390d6a039c0d54017801600244a1800306fe02944d5897914ea206439b8017125a001400980110a3229d441187cb10321cdc21f853b103629044d7822b104a1b844108bd910fe082c01980a911f6255c2c381ff138e0b8408980c923e613043cb81e2802f0044336861b1d82322c1b08c6f20c613144c980b5200e022a006c00522d601cc01040098016250c001892d00262674008887f0a7600cc00689690afe19ec40d8821104a2a545ec8a5b0dc210fc00b89af0226006c0548957001223ec8758ee903fe2e6415282a30832013c22987fb0e5e009c30c817319d9009e0ef83148037004c002899d001a25a42bf80330cf6206c54a8011087e005c4d781131042296c5ec853b05a639f447d80a912ae43ac16a81ff173217d426781731f5d005e009899d0cda00344b4857f0cf62064008881b152a2094370843f0a1a1cdc3f5803310fe14ec31589ab2202274c6978523067a0ccc36486cd0fea005c054895718d20f042234017851a17340f08d350c2d0036009800500662674008887f0a7619b41bf813711f6115c013881b104220644118825152a29043b98bd90e6e1f2c370843f0a1a00344d780a912ae43ac0ff89c707da005c17882f71c960a8c00d81a111760f0c25b401b887e131c83184d904e1005e1f68027104a1b8440d866d05aa06242fa879d0a1221743ba83c3050a33a420f400d802600140088a95026e115c47d8033133a19b44d591010152274c291895702a6264c26380f70111002e744803500361a546478005006a1a540088693094a129c00d800b200a005c00680030cda082c0b3867b104220645ec8737000230cc0218e970572239421b8e53087e06ba021c693094a129c49788e71b7210fc21b8511086900d600980430017000c008801b002e00e40058e890069002e0028003002e00e430d914f0b1a012c00d800d103a018c051800b0d6a2d1c22f8463041e0d4c26884db04163c2a005c0110036002a01cc013000a174c019916b008a1ad41d5403580921a4a010c005041645ac5e4908b07be00f4031805503920a0200dc0050072008400d8017000629d440d8a51002200d434a8693053e1284235802b123900d60098034808f00142c980b28073004c010801b0006004401a803880430014006801b002e000c8eb8021040200ae00286b9008d0086002800d0036005c00191d703520ba433d881b1046294454880110042174c2a18c5f0d2a125425384a511de24dc433895d055e121438f8051141a118a010c0050022003400d80170006475c0d4867b10462a4440d8a5105d20084026854318be1a5424a84a7094a23bc49b886712ba0a7c15784850e3e01445f7802b08c50146049828a809b004c00d8043800600d60198f5280430014008800d0036005c00191d7035219ec4108a6b10362944298852f193204e419782c9014634645a783611ea6317c4778d7312b9006e0028003001a005c2c68021000a000c00680170b1a012c40e8dc700c6028c5f7801a8043281400dc0050042163435b84770152006a010c0050b1a02ca00dc16900ee132c1a78adc802f004c006866d003a004400d8021081e00d433d854301a630cc40d8819094a010c52887eb02de005c74b82af129a0504284848900be143200bc013003a006c010800d081e19ec40d8a51200a010c0b787eb152a00442a184a5006a30cc069892f1272005c75785090912043c08680fb20c900860108043801a0d2c00d8011003a19ec2a1881b094e129454a8a510a521a54619804d1d2e0abc4a2894d11ce111c5da89d30242010a026c01b003a00341a5867b1036294434a8c33152a14a40088543094a129c49789311272239400b82b913a60484223804386661b32010c01b003a003401080430036003433d80531035010e00d801d001a0084001801d008219ec026854280370014006801b0086103c03c801100a209a402d4079800a0044207827500b7001400e80350a860a7c250823d016225d4043896e8087001400d8011003a0034001804306962b0c33d881b152a2904528891d0942138434d8093053e10041214051801a0d2c008801d23b6150a021c6b7010a010a023c26905ba011c10c8c7a8037003402d840f003a19ec40d8a95003600d42a1829f092a014200dc005001a016c2078011000601e476480750972006a03cc40f003a150c24a849b07d20cbc096405f89061a0200dc67b10362a5400d404d90362a54026405b801a000c02c834b003a19ec2a1881b092a2a545288695053e0146028801a80b30014039820c80a7007454a8a510d2a30cc02982a7128a25344a385091611014e49c85090475008663f8021054e25142bf894c80a300141a582691e2a04740288bb512be0374478405192c6037447a4021926215fc49c4017927a2ed449c400d800600340108017014a004453a881b14a23e2c2508f3d12e624cc7928974802f0034010801100a2005c23984a114ea))) (q (ReplayFast.packedGroup 6 0x14d200cc05f0012000c00b827d002a01a4181823705ae01b40e2835c802f002402f8003002a01a41818237009e0d7405b81ff000e008c00c87fe800f000c0034015800a000c0eb818f002a09f400b835d06ea017c0048003046e141c034830304c207fc2f38037043e048415380651cca4064199860d079d005e002805f0012000c00e8017002a07d413e823703ae179c0c78069060600f410d8149072e0da455987df0033294474b8374802b0014001805f00020024008823703ae141c2f3818f00d20c0c00a835d03fe0e5c21f8261003209e42508693030e20c4419883717fe1e8c3b287e103a21b8402d8a23040500660028003002a0d74034803b0032067c11b81d70a0e063c23783750006017c00485e706060cfc0328833065e2f648b383a880330024001805f00d20c0c008823703ae179c18d802f10662f6440a82d6802b001402f80090006004411b81d70a0e179c0c78397087e005413c84a101d21a4c3ea883110660ce45ff87650fc207445078a23021e0f3a00ac05f0006002400d806f002210fc1cb8017046e075c28385e700d20c0c237804b0032076400a8495008a00fc3498aa3053e0dd402688311066088480c83170fc22f640fd401d85c63b5a00dc05f0006002400881d700d20c0c18d849b003e00ba004c00500060aca002c00301de001430d801b229e007403480b50d6a11dc2c68008803b017c00180690606007413c831b0956001c349801f906a1f2c039401d8006001400d858d014a007400f861b08ee1ad48a7800901dd007e001801d0606001400d80110072000c03a805e803b000c002801b103a163402e803300a203ba00dc00301de000c000805f002210fc054830306ea104c00382d703ae00141848831106620ac41a8bff17f21dc43e5801b00820d740a98261195e09f401b85831696148c4de81210a5a1b3415a84a700c6123416a81ea8037000c02f831b093601ca002c003046e004416b800700d20e5c002837500be00040018279094210fc181850f054e1a541f08831106620ac04b87a30eca1c843f78245145a08843098335079e068c1d885d0800b000c077800300be01dc00280bf06ba0b5c3158011046e02f413e80690606135c1ba80d509be29443098611006e15dc153843f072e143c0038dcd0d36088424a801b065e118c01385fd0a6e014c00f818c8037000c1b4843f071a1e1439b8b01079e11fc1934005800603bc001805f00ee1ad40028007046e004413c84a101fa01a41cb81d7003616c42188c2b1d460c0c00b8375054e0f84049803f004200745b882cf01b6015a00dc003002209e4181823705ae001c1ae837500be00042b584a1087e0a9c34d8831106620ac5ff87e1195e1dc428689d3169a3bf41094005800603bc02f800303ae004421f839700ee135c0348303046e0b5c003862b06ea0a9c00d869b106220cc415883714a22ffc3f087ef0a1a0284002835d0ad632bc26f89d31dfa09f419784dd08de118419b8093017603cc379400580be000c0038011046e0b5c034830306ea0a9c00d869b10661fbc05081d7087e0e5c415850d10621f8403b86b502de00145a384b9003a084401a8b1504fa15a41b480308037000c02f807703ae004426b800705ae08dc3158495094e1294002835d0ad6006c13e84df152a2ed402c89d2803701dc35a806901b100160018375072e01dc034800705ae004411b816f002e001400d827d007a01e408e8043007e037c06086f5059e022c02b8649008d01e6001805f06d2075c2b4843f0a1e2ed469687d10442284c0d9803080ef000c02f80690606001c00880758636126c1c887c500e7000c20b816280e30004001807100e60ec433180bb03320a6a039c49105221742038c00304420a3c1e783b1092101a600180a901dd018e02f82bb00c5019602f8f911d2d018e07982fc80c3000c077405f80060a7202ec02700b9016e0798e4505f1016619982b4800b08a4002405582d60012029d1070009014668c8004809f07b4002404d80e20012025cc550009012680a8004808f43dc00240459ed20012021cf7d000900fe7458004806b2c1c00240339b8e0012014cbc90009009e0518004804308fc002401f8472001200ec13b0009005e13580048007001400182530022007c0e980ff002e007409f9015208e082c7e280df053e1b9416781c100d2119401080bf007e3efc6354021859a001200ec01d002f007c00b8002803b0074001801f004211942848253005205142bf802680530014001801f08ca142407f81d304a604dc3728567004d007e002801f00062b0c649401f800a0044054801f125a247421d84a1005204fc0238065124a24a42b6882717a6206c1978a5118da1a4a014c011015224b400f891d0942248c0148bcb125100a601486b90152248c008892d003e2474250843b010a020400e90ee805300140548923002224b400f891d09422f2c49486b7042a007436c80291062158c2b387a3124a39d4106861b012618046338478805300a4587401f800a02a4001866d006602bc0328925125a245c4948a8b003e2c3a019c005015200cc02c8929124600d403a80610602080201ac92d0022248424d8bca806702a40018253184e249449689230ace0074013c005004e2e8c538402798fa2c3a010c2651299006e002846f02f231540ac813303b2) (q (ReplayFast.packedGroup 5 0x4400780010026002c5bc883110661e8c5ec806906062dbc1ae800d005209e41978da080170044003800900be001400a80030026003c1ba80670002128413c800d06ba399400540138032017c00280150012001c0018011002e10fc007806704fa0004304860b002609e42508b79180a20c4419832f0e6a2f64014835d00c200ac18181ff17320e1413086c48027001400a8003000e0044007837500ce004c005c00b0605004e00c8005002a001c004805f0006005c0078001001a0d74305860904fa3a5c0ff88310e6a09841e2400b801603ba007c003000a023c001837501de001c02f8005002a004400180190012003c00080a504f212845bc88350f9620ac3b8883317b220c43d18519009e0d7480e8d8f060600ac18d80c707a1003e001837501de004400b80150006006402f8007001200042c886051652182c30480a504f212845bc88370dc220cc5ec843b06fe01ac009818906061e7460282a7138e33a41e1841e8003000c07780050012017c00380150032000c0088375001e104c207806704fa00040eb800b06060a9c19f8065018620cc19981a70fde0412007c0050006003c003800900be000c00a800106ea01a41818e6500360d72000c0090032001402f80030022075c00f827909421b644188bff0f1209f4000800f80aa03ba000c009002a000c00c800700be0044000801f04f2075c25086d910622ffc3c4827d0876104c5a687d5176a0ce400e83a1032e0dd41ae8025024214b4234800e803f00140018015003e106c207819701dd007e004805f000e0064001801500d20c0c20981d7003a197c330801f04fa0e841ba833f054e0194419882b067a1fbc1db8771004232bc0d1835d1c020a52010c0090002017c00880070032182430584dd054e10dc25380bb00e20a5a00fc0150032000c004805f000e00740348303088a182420981d706fe0e840cb837506ba0cfc153806503fe20c4419883717fe2f6437089c7078633a41308e0d1175007602f80070032000c008841303ae007413e843f003e20c45ff8721176a274c087833300120064001860b0059007e004805f000601a418181d7067e0dd200ec01500060064003800900be00040eb801d10622ffc4e988370dc220cc5ec80690606182c3048061032e0d74130802503fe271c26e8e0d078610da00ec009000a000c000805f0022006403483030c1618240eb8c191e62129c15c80ac8037065c030401980060b5a009c0150aae0dcc00940178a76005600180ef00be0014004800306ea00440348303003209e459288310e6a1e8c2508237002e09f42b780150ede3684049832f00920d7412581ff22b2) (ReplayFast.packedGroup 1 0x3800500220064004805f002a000c007827d000216241ae800d005209e4197843b1de5001e00c805f000e002400280150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477936 : (runProg 6 (evenMask 217) (s2477936,get4 s2477936 0) p2477936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h43 h44 h58 h63 h64 h125 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2477936 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1184,(R u71 Z1994 71),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3936 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1426 u76 76),Z2280,Z3096⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,Z1617,Z2485,Z3415⟩,⟨⟨Z976,(R (R Z4135 u109 109) u117 117),Z976,Z976⟩,Z1800,Z2662,Z3642⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3862,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1234 57),Z2034,(R u127 Z2840 127)⟩,⟨⟨Z457,Z3974,Z457,Z457⟩,Z1482,Z2335,(R u127 Z3246 127)⟩,⟨⟨Z849,(R Z4069 u27 27),Z849,Z849⟩,(R u1 Z1653 1),(R Z2562 u58 58),Z3477⟩,⟨⟨Z1008,Z4154,Z1008,Z1008⟩,Z1847,Z2684,Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3900,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1319 u89 89) u122 122),(R u57 (R u43 Z2078 43) 57),(R Z2885 u64 64)⟩,⟨⟨Z607,(R Z3997 u109 109),Z607,Z607⟩,Z1502,(R (R Z2379 u109 109) u126 126),Z3310⟩,⟨⟨Z889,(R Z4087 u93 93),Z889,Z889⟩,Z1710,Z2603,Z3522⟩,⟨(R u70 Z1097 70),(R u6 Z1915 6),Z2704,Z3757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3918,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u12 Z1392 12),(R (R Z2167 u105 105) u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u70 Z677 70),Z4032,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u127 Z1570 127),(R Z2459 u64 64),Z3339⟩,⟨⟨Z933,Z4107,Z933,Z933⟩,Z1746,(R (R Z2646 u113 113) u123 123),Z3611⟩,⟨(R u7 Z1130 7),(R u70 Z1951 70),Z2760,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1194,(R u71 Z2003 71),Z2809⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3948,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1434,Z2291,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,Z1628,(R u57 Z2493 57),Z3436⟩,⟨⟨Z981,Z4140,Z981,Z981⟩,(R Z1820 u44 44),Z2666,Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1277,Z2042,(R Z2855 u117 117)⟩,⟨⟨(R Z473 u76 76),Z3983,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1486,Z2340,(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨Z860,(R Z4073 u27 27),Z860,Z860⟩,(R u65 Z1670 65),(R Z2567 u58 58),Z3498⟩,⟨⟨(R Z1025 u5 5),(R Z4159 u117 117),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1851,Z2688,Z3715⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3906,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R Z1370 u89 89) u123 123),Z2126,Z2891⟩,⟨⟨(R u6 Z644 6),Z4001,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1519,Z2384,Z3319⟩,⟨⟨Z898,(R Z4093 u109 109),Z898,Z898⟩,Z1720,Z2616,Z3545⟩,⟨(R u70 Z1103 70),(R u6 Z1923 6),Z2713,Z3761⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3924,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1402,(R u43 (R u11 Z2189 11) 43),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z726 71),Z4036,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1587,Z2464,Z3372⟩,⟨⟨Z945,(R Z4111 u126 126),Z945,Z945⟩,(R u43 Z1754 43),Z2650,Z3616⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),Z2765,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,Z2016,Z2818⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3956,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1442,(R Z2301 u61 61),Z3178⟩,⟨⟨(R u1 Z802 1),Z4059,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1637,(R u57 Z2502 57),Z3443⟩,⟨⟨Z998,Z4144,Z998,Z998⟩,(R Z1825 u44 44),Z2676,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1293 u58 58),Z2054,Z2865⟩,⟨⟨(R u12 (R u11 Z532 11) 12),(R Z3987 u93 93),(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1491,Z2345,(R u127 Z3296 127)⟩,⟨⟨Z870,(R Z4078 u93 93),Z870,Z870⟩,Z1695,(R (R Z2589 u113 113) u122 122),Z3508⟩,⟨⟨(R u6 Z1069 6),(R Z4165 u126 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1869,Z2692,Z3721⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3910 u27 27),(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R Z2143 u44 44) u58 58),Z2906⟩,⟨⟨(R u6 Z651 6),(R Z4005 u117 117),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1532 u93 93) u126 126),(R u127 Z2416 127),Z3324⟩,⟨⟨Z911,(R Z4097 u117 117),Z911,Z911⟩,Z1725,Z2627,Z3566⟩,⟨(R u7 Z1116 7),(R u70 Z1938 70),(R Z2725 u61 61),Z3775⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3928,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1408,Z2261,Z3052⟩,⟨⟨Z739,Z4041,Z739,Z739⟩,(R Z1609 u64 64),Z2470,Z3378⟩,⟨⟨Z954,Z4117,Z954,Z954⟩,Z1775,Z2654,Z3620⟩,⟨Z1163,(R u7 Z1974 7),Z2770,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1212,Z2023,(R Z2832 u63 63)⟩,⟨⟨(R u12 Z437 12),Z3966,(R u12 Z437 12),(R u12 Z437 12)⟩,(R Z1452 u61 61),Z2331,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4064 u27 27),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2541,Z3458⟩,⟨⟨Z1002,Z4149,Z1002,Z1002⟩,Z1836,Z2680,Z3690⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3881,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1309,(R u57 (R u43 Z2067 43) 57),(R Z2881 u64 64)⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3991,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1496,Z2366,(R u127 Z3300 127)⟩,⟨⟨Z880,(R Z4083 u93 93),Z880,Z880⟩,Z1701,(R Z2593 u122 122),Z3514⟩,⟨(R u6 Z1076 6),(R (R Z1901 u69 69) u117 117),Z2696,Z3737⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3914,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1388,Z2161,Z2910⟩,⟨⟨(R u70 Z670 70),Z4009,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1565,Z2450,Z3331⟩,⟨⟨Z926,Z4102,Z926,Z926⟩,Z1733,(R (R Z2642 u113 113) u123 123),Z3589⟩,⟨(R u7 Z1124 7),(R u70 Z1946 70),Z2756,Z3782⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3932,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1416,(R (R Z2272 u76 76) u107 107),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨(R u12 Z758 12),Z4045,(R u12 Z758 12),(R u12 Z758 12)⟩,(R Z1613 u64 64),Z2479,Z3385⟩,⟨⟨Z972,(R Z4121 u126 126),Z972,Z972⟩,(R Z1796 u107 107),Z2658,Z3632⟩,⟨Z1174,Z1979,Z2792,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1186,(R u71 Z1997 71),(R Z2805 u126 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3941,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1427 u76 76),Z2281,Z3097⟩,⟨⟨Z781,Z4051,Z781,Z781⟩,Z1618,Z2486,Z3417⟩,⟨⟨Z977,(R Z4136 u109 109),Z977,Z977⟩,Z1806,Z2663,Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3863,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1269,Z2035,(R u127 Z2841 127)⟩,⟨⟨Z466,(R Z3976 u126 126),Z466,Z466⟩,Z1483,Z2336,(R u127 Z3247 127)⟩,⟨⟨Z854,(R Z4070 u27 27),Z854,Z854⟩,(R u1 Z1656 1),(R Z2563 u58 58),Z3488⟩,⟨⟨Z1013,Z4155,Z1013,Z1013⟩,Z1848,Z2685,Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),Z2886⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R Z3998 u109 109),(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1505,(R (R Z2380 u109 109) u126 126),(R Z3316 u126 126)⟩,⟨⟨Z892,(R (R Z4088 u93 93) u126 126),Z892,Z892⟩,Z1715,Z2604,Z3524⟩,⟨(R u70 Z1099 70),(R u6 Z1918 6),Z2706,Z3758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3921 u109 109),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1393,(R (R Z2168 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z679 70),(R Z4033 u27 27),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u127 Z1578 127),(R (R Z2460 u44 44) u64 64),Z3341⟩,⟨⟨Z937,(R Z4108 u117 117),Z937,Z937⟩,(R u43 Z1748 43),Z2647,Z3613⟩,⟨Z1132,Z1952,Z2761,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1196,(R u71 Z2004 71),Z2810⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3950 u27 27),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1436,(R Z2297 u61 61),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4056,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1634,(R u57 Z2496 57),Z3437⟩,⟨⟨Z982,Z4141,Z982,Z982⟩,Z1822,Z2667,Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3873,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1290,Z2043,Z2859⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3984,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1487,Z2341,(R u127 Z3257 127)⟩,⟨⟨Z863,(R Z4074 u27 27),Z863,Z863⟩,(R u65 Z1673 65),Z2583,Z3500⟩,⟨⟨(R Z1027 u5 5),(R (R Z4160 u117 117) u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,Z2689,Z3716⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3907,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R Z2138 u44 44) u58 58),Z2892⟩,⟨⟨(R u6 Z647 6),Z4002,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1529 u93 93) u126 126),(R u43 Z2387 43),Z3320⟩,⟨⟨Z899,Z4094,Z899,Z899⟩,Z1721,Z2617,Z3546⟩,⟨Z1105,(R u6 Z1924 6),(R Z2721 u61 61),Z3762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3925,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1403,(R u43 (R u11 Z2190 11) 43),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z727 71),Z4037,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1590,Z2466,Z3373⟩,⟨⟨Z947,(R Z4114 u109 109),Z947,Z947⟩,(R u43 Z1760 43),Z2651,Z3617⟩,⟨(R u71 Z1153 71),(R u7 Z1967 7),Z2766,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1204,Z2017,Z2819⟩,⟨⟨Z421,Z3958,Z421,Z421⟩,Z1445,(R Z2302 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4060,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1638,(R u57 Z2503 57),Z3446⟩,⟨⟨Z999,(R Z4145 u126 126),Z999,Z999⟩,Z1826,Z2677,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1294 u58 58),Z2059,Z2872⟩,⟨⟨(R u12 (R u11 Z533 11) 12),(R Z3988 u93 93),(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1492,Z2346,(R u127 Z3297 127)⟩,⟨⟨Z873,(R Z4079 u93 93),Z873,Z873⟩,Z1696,(R Z2590 u113 113),Z3509⟩,⟨(R u6 Z1071 6),(R Z1874 u5 5),Z2693,Z3722⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3911 u93 93),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1375,Z2154,Z2907⟩,⟨⟨(R u6 Z653 6),(R Z4006 u117 117),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1534,(R u127 Z2418 127),Z3325⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4098,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1727,Z2630,Z3568⟩,⟨(R u7 Z1118 7),(R u70 Z1940 70),Z2753,Z3776⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3929 u117 117),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1410,Z2263,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u12 Z751 12),Z4042,(R u12 Z751 12),(R u12 Z751 12)⟩,(R Z1610 u64 64),Z2473,Z3380⟩,⟨⟨Z958,(R Z4118 u117 117),Z958,Z958⟩,Z1778,Z2655,Z3623⟩,⟨Z1168,(R u7 Z1976 7),Z2771,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1213,Z2025,(R u127 Z2837 127)⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,(R Z1453 u61 61),Z2332,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4065 u27 27),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1647 1),Z2548,Z3469⟩,⟨⟨Z1003,Z4150,Z1003,Z1003⟩,Z1839,Z2681,Z3692⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3896,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1312,(R u57 Z2070 57),Z2882⟩,⟨⟨Z590,Z3992,Z590,Z590⟩,Z1497,Z2368,Z3307⟩,⟨⟨Z882,(R Z4084 u93 93),Z882,Z882⟩,Z1704,Z2594,Z3515⟩,⟨(R u6 Z1077 6),(R (R (R Z1902 u69 69) u109 109) u117 117),Z2698,Z3738⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3915,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u12 Z1389 12),(R (R Z2164 u105 105) u122 122),Z2911⟩,⟨⟨(R u70 Z673 70),Z4010,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1566,(R (R Z2456 u44 44) u64 64),Z3333⟩,⟨⟨Z928,(R Z4104 u109 109),Z928,Z928⟩,Z1736,(R Z2643 u113 113),Z3591⟩,⟨(R u7 Z1126 7),(R u70 Z1947 70),Z2757,Z3783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3933,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1419,(R (R Z2273 u76 76) u107 107),(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R Z763 u15 15),(R Z4046 u126 126),(R Z763 u15 15),(R Z763 u15 15)⟩,Z1614,Z2482,Z3388⟩,⟨⟨Z973,(R Z4132 u109 109),Z973,Z973⟩,(R Z1797 u107 107),Z2659,Z3633⟩,⟨Z1176,(R u71 Z1988 71),(R (R Z2800 u117 117) u126 126),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1187,(R u71 Z2000 71),Z2806⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3942,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1429,Z2283,Z3098⟩,⟨⟨(R Z786 u76 76),Z4052,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1621,Z2487,Z3433⟩,⟨⟨Z978,(R Z4137 u109 109),Z978,Z978⟩,Z1812,Z2664,Z3652⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3864,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1274,Z2039,(R u127 Z2849 127)⟩,⟨⟨(R Z468 u76 76),Z3981,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1484,Z2337,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨Z856,(R Z4071 u27 27),Z856,Z856⟩,(R u1 Z1659 1),(R Z2565 u58 58),Z3491⟩,⟨⟨Z1019,(R Z4156 u126 126),Z1019,Z1019⟩,Z1849,Z2686,Z3712⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3902,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1321 u122 122),Z2117,Z2887⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,Z1506,Z2382,Z3317⟩,⟨⟨Z894,Z4090,Z894,Z894⟩,Z1716,Z2613,Z3531⟩,⟨(R u70 Z1100 70),(R u6 Z1920 6),Z2707,Z3759⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3922 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u12 Z1394 12),(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z720 71),(R Z4034 u93 93),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u127 Z1579 127),(R (R Z2461 u44 44) u64 64),Z3351⟩,⟨⟨Z939,Z4109,Z939,Z939⟩,(R u43 Z1751 43),Z2648,Z3614⟩,⟨(R u71 Z1142 71),Z1958,Z2762,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1198,Z2005,Z2812⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3952 u93 93),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1439,(R Z2299 u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4057,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1635,(R u57 Z2497 57),Z3439⟩,⟨⟨Z984,(R Z4142 u117 117),Z984,Z984⟩,(R Z1823 u44 44),Z2674,Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3874,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1291 u58 58),Z2045,Z2862⟩,⟨⟨(R u12 (R u11 Z529 11) 12),(R Z3985 u27 27),(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1488,Z2342,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z866,(R (R Z4075 u27 27) u126 126),Z866,Z866⟩,(R (R Z1687 u105 105) u113 113),Z2586,Z3501⟩,⟨⟨Z1057,Z4162,Z1057,Z1057⟩,Z1860,Z2690,Z3718⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3908,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R Z2140 u44 44) u58 58),Z2895⟩,⟨⟨(R u6 Z648 6),Z4003,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1530 u93 93) u126 126),(R u43 Z2393 43),Z3321⟩,⟨⟨Z902,Z4095,Z902,Z902⟩,Z1722,Z2618,Z3563⟩,⟨Z1110,(R u6 Z1925 6),(R Z2722 u61 61),Z3763⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3926,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1405,(R (R u43 Z2191 43) u44 44),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u71 Z732 71),(R Z4039 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1595,Z2468,Z3375⟩,⟨⟨Z950,Z4115,Z950,Z950⟩,(R u43 Z1763 43),Z2652,Z3618⟩,⟨(R u71 Z1155 71),(R u7 Z1968 7),Z2767,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1207,Z2019,(R Z2830 u63 63)⟩,⟨⟨(R u12 Z433 12),(R Z3962 u109 109),(R u12 Z433 12),(R u12 Z433 12)⟩,(R Z1450 u61 61),Z2329,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,(R Z4061 u126 126),Z814,Z814⟩,Z1639,(R u57 Z2505 57),Z3451⟩,⟨⟨Z1000,Z4147,Z1000,Z1000⟩,Z1827,Z2678,Z3680⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R Z1295 u58 58),Z2060,Z2875⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3989,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1493,Z2348,(R u127 Z3298 127)⟩,⟨⟨Z875,(R (R Z4081 u93 93) u109 109),Z875,Z875⟩,Z1698,(R (R Z2591 u113 113) u122 122),Z3510⟩,⟨(R u6 Z1073 6),(R Z1875 u5 5),Z2694,Z3733⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3912 u93 93),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1386,Z2156,Z2908⟩,⟨⟨Z656,Z4007,Z656,Z656⟩,Z1536,(R (R Z2430 u107 107) u109 109),Z3327⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z4099,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,Z1730,Z2639,Z3569⟩,⟨(R u7 Z1120 7),(R u70 Z1941 70),Z2754,Z3778⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3930 u117 117),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1412,Z2266,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u12 Z752 12),(R Z4043 u117 117),(R u12 Z752 12),(R u12 Z752 12)⟩,(R Z1611 u64 64),Z2474,Z3382⟩,⟨⟨Z963,Z4119,Z963,Z963⟩,Z1784,Z2656,Z3625⟩,⟨Z1170,(R u7 Z1977 7),Z2776,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,(R u57 Z1223 57),Z2028,Z2838⟩,⟨⟨(R Z446 u9 9),(R Z3970 u117 117),(R Z446 u9 9),(R Z446 u9 9)⟩,(R Z1454 u61 61),Z2333,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z845,(R Z4066 u27 27),Z845,Z845⟩,(R u1 Z1649 1),Z2557,Z3470⟩,⟨⟨Z1004,(R Z4151 u126 126),Z1004,Z1004⟩,Z1840,Z2682,Z3696⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3898,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2072 57),(R Z2883 u64 64)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3993,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1499,(R (R Z2376 u109 109) u126 126),Z3308⟩,⟨⟨Z884,(R (R Z4085 u93 93) u117 117),Z884,Z884⟩,Z1705,Z2598,Z3517⟩,⟨Z1079,(R (R (R Z1903 u69 69) u109 109) u117 117),Z2699,Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3916,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1390,(R Z2165 u105 105),(R u57 Z2920 57)⟩,⟨⟨(R u70 Z674 70),(R Z4011 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u127 Z1567 127),(R Z2457 u44 44),Z3335⟩,⟨⟨Z929,Z4105,Z929,Z929⟩,Z1741,(R (R Z2644 u113 113) u123 123),Z3596⟩,⟨(R u7 Z1127 7),(R u70 Z1949 70),Z2758,Z3784⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3934,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1422 u76 76),(R (R Z2274 u76 76) u107 107),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z768,(R Z4048 u27 27),Z768,Z768⟩,Z1615,Z2483,Z3390⟩,⟨⟨Z974,(R Z4133 u109 109),Z974,Z974⟩,(R Z1798 u107 107),Z2660,Z3635⟩,⟨Z1178,(R u71 Z1991 71),(R (R Z2801 u117 117) u126 126),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3831,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1193,(R u71 Z2002 71),Z2807⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3946,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1431,Z2285,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z787 u76 76),(R Z4054 u109 109),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1622,(R u57 Z2490 57),Z3434⟩,⟨⟨Z979,(R (R Z4138 u109 109) u126 126),Z979,Z979⟩,Z1818,Z2665,Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1275,Z2040,(R u127 Z2850 127)⟩,⟨⟨(R Z469 u76 76),Z3982,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1485,Z2339,(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨Z858,(R (R Z4072 u27 27) u117 117),Z858,Z858⟩,Z1661,(R Z2566 u58 58),Z3495⟩,⟨⟨Z1022,(R Z4158 u117 117),Z1022,Z1022⟩,Z1850,Z2687,Z3713⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3905,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1353,Z2124,Z2889⟩,⟨⟨(R u6 Z638 6),Z4000,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,(R u43 Z2383 43),Z3318⟩,⟨⟨Z896,Z4091,Z896,Z896⟩,Z1718,Z2615,Z3543⟩,⟨(R u70 Z1102 70),(R u6 Z1921 6),Z2712,Z3760⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3923,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u12 Z1395 12),(R u43 (R u11 Z2183 11) 43),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z721 71),Z4035,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1581 u93 93),Z2463,Z3359⟩,⟨⟨Z942,Z4110,Z942,Z942⟩,Z1752,Z2649,Z3615⟩,⟨(R u71 Z1144 71),(R u7 Z1962 7),Z2764,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2011,Z2813⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3954,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1440,(R Z2300 u61 61),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z800 1),(R Z4058 u117 117),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1636,(R u57 Z2499 57),Z3441⟩,⟨⟨Z985,Z4143,Z985,Z985⟩,(R Z1824 u44 44),Z2675,Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1292 u58 58),Z2051,Z2863⟩,⟨⟨(R u12 (R u11 Z530 11) 12),(R Z3986 u27 27),(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1490,Z2343,(R u127 Z3295 127)⟩,⟨⟨Z868,(R Z4077 u93 93),Z868,Z868⟩,Z1693,(R (R Z2588 u113 113) u122 122),Z3505⟩,⟨⟨(R u6 Z1063 6),(R Z4163 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1866,Z2691,Z3719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3909 u27 27),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1373 u75 75) u123 123),(R (R Z2141 u44 44) u58 58),Z2899⟩,⟨⟨(R u6 Z650 6),Z4004,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1531 u93 93) u126 126),(R (R Z2406 u15 15) u63 63),Z3322⟩,⟨⟨Z905,Z4096,Z905,Z905⟩,Z1724,Z2619,Z3564⟩,⟨(R u7 Z1113 7),(R u70 Z1935 70),(R Z2724 u61 61),Z3764⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3927,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1406,Z2260,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R Z735 u75 75),Z4040,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1601,Z2469,Z3376⟩,⟨⟨Z951,Z4116,Z951,Z951⟩,(R Z1769 u3 3),Z2653,Z3619⟩,⟨(R u71 Z1156 71),(R u7 Z1971 7),Z2768,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1210,Z2022,(R Z2831 u63 63)⟩,⟨⟨(R u12 Z434 12),Z3964,(R u12 Z434 12),(R u12 Z434 12)⟩,(R Z1451 u61 61),Z2330,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),(R (R Z4063 u27 27) u93 93),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1640,(R u57 Z2506 57),Z3456⟩,⟨⟨Z1001,(R Z4148 u117 117),Z1001,Z1001⟩,Z1830,Z2679,Z3689⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1307,Z2061,(R Z2880 u64 64)⟩,⟨⟨(R u12 Z538 12),Z3990,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1494,Z2351,(R u127 Z3299 127)⟩,⟨⟨Z876,(R Z4082 u93 93),Z876,Z876⟩,Z1699,(R (R Z2592 u113 113) u122 122),Z3512⟩,⟨(R u6 Z1074 6),(R Z1877 u5 5),Z2695,Z3735⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3913,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u12 Z1387 12),Z2158,Z2909⟩,⟨⟨(R u70 Z668 70),Z4008,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R Z1559 u15 15) u27 27) u63 63),Z2435,Z3328⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R Z4100 u126 126),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1731,(R (R Z2641 u113 113) u123 123),Z3570⟩,⟨(R u7 Z1122 7),(R u70 Z1944 70),Z2755,Z3780⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3931,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1414,(R (R Z2271 u76 76) u107 107),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z755,Z4044,Z755,Z755⟩,(R Z1612 u64 64),Z2476,Z3384⟩,⟨⟨Z964,Z4120,Z964,Z964⟩,(R Z1794 u107 107),Z2657,Z3629⟩,⟨Z1172,(R u7 Z1978 7),Z2791,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3861,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1225 57),Z2033,Z2839⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,Z1481,Z2334,(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨Z847,(R (R Z4068 u27 27) u109 109),Z847,Z847⟩,(R u1 Z1650 1),Z2560,Z3472⟩,⟨⟨Z1005,(R Z4153 u117 117),Z1005,Z1005⟩,Z1846,Z2683,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3899,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1318 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),(R Z2884 u64 64)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3994,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1500,(R (R Z2378 u109 109) u126 126),Z3309⟩,⟨⟨Z886,(R Z4086 u93 93),Z886,Z886⟩,Z1707,Z2600,Z3519⟩,⟨(R u70 Z1095 70),(R u6 Z1912 6),Z2703,Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3917,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u12 Z1391 12),(R (R Z2166 u105 105) u122 122),(R u57 Z2921 57)⟩,⟨⟨(R u70 Z676 70),(R Z4012 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u127 Z1569 127),(R (R Z2458 u44 44) u64 64),Z3337⟩,⟨⟨Z931,Z4106,Z931,Z931⟩,Z1744,(R Z2645 u123 123),Z3602⟩,⟨(R u7 Z1129 7),(R u70 Z1950 70),Z2759,Z3786⟩⟩,⟨⟨⟨Z315,(R Z3935 u126 126),Z315,Z315⟩,(R Z1425 u76 76),Z2278,Z3095⟩,⟨⟨Z769,(R Z4049 u93 93),Z769,Z769⟩,Z1616,Z2484,Z3413⟩,⟨⟨Z975,(R Z4134 u109 109),Z975,Z975⟩,Z1799,Z2661,Z3641⟩,⟨Z1181,(R u71 Z1993 71),(R (R Z2803 u117 117) u126 126),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477936 ok2477936)
