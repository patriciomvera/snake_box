import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15301640197) (lf 286739) (lf 286739)) (lf 12684992677) (lf 132506252353743) (lf 16175194287)) (node (node (lf 401425) (lf 16912449553) (lf 401425) (lf 401425)) (lf 35737953558569) (lf 123709622509769) (lf 16711884985)) (node (node (lf 10404224882845128286226) (lf 116560715481146) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956063) (lf 140202833862875) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 138553766936676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023109831) (lf 62129454227529) (lf 3424599))) (node (node (node (lf 565253) (lf 12080701492) (lf 565253) (lf 565253)) (lf 12819226795) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 46732801187861) (lf 131951596797976) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974297) (lf 104576584816600607743361050) (lf 2089087)) (node (node (lf 12684861595) (lf 15435874368) (lf 12684861595) (lf 12684861595)) (lf 35738356162593) (lf 9371954918370892693662) (lf 3227941)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 136905372803301) (lf 3408231))) (node (node (node (lf 79791760533807327459983364) (lf 16107044871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3691405347) (lf 122610110881991) (lf 811091)) (node (node (lf 100615582834835) (lf 136350717116456) (lf 100615582834835) (lf 100615582834835)) (lf 94905178115550791936065562) (lf 68725987057749) (lf 8523817025)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (lf 46734412161093) (lf 6913024067) (lf 3359031)) (node (lf 128105521160359) (lf 7315529805) (lf 15973843114) (lf 3473785))) (node (node (node (lf 1679533) (lf 13422960712) (lf 1679533) (lf 1679533)) (lf 93696104730989123407855638) (lf 53332287348761) (lf 8121147495)) (node (node (lf 84628054252196339615170568) (lf 139650057355316) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738221977629) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 130857454854342) (lf 3342661)) (node (lf 837765199746654370) (lf 6375989319) (lf 16980484269) (lf 1089553)))) (node (node (node (node (lf 1597573) (lf 16107217008) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 1450129) (lf 92369177608216) (lf 1450129) (lf 1450129)) (lf 66524279136297) (lf 119311441666201) (lf 8389615675)) (node (node (lf 120407194820755) (lf 125356808634426) (lf 120407194820755) (lf 120407194820755)) (lf 105015911309487) (lf 123710025162911) (lf 3244303)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 57731139051561) (lf 3359067))) (node (node (node (lf 1613957) (lf 524295) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 12544200348022960848916) (lf 1085498367919587504)) (node (node (lf 7822230220957683957892) (lf 98967321215016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297241) (lf 122060556427466) (lf 140203773386943)) (node (node (lf 14832378013) (lf 17046683712) (lf 14832378013) (lf 14832378013)) (lf 96716463925156082222497824) (lf 123710025212121) (lf 3408169)) (node (lf 127005875298467) (lf 1663051) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 16912449543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 33538661834789) (lf 122060287959238) (lf 2072825)) (node (node (lf 118209782161559) (lf 102266661453876) (lf 118209782161559) (lf 118209782161559)) (lf 105015911211163) (lf 123709890978005) (lf 8389599345)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 3506487)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 1941613) (lf 3219847))) (node (node (node (lf 1433745) (lf 14630469649) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 53332287332425) (lf 8523800663)) (node (node (lf 101715094462601) (lf 116560447045686) (lf 101715094462601) (lf 101715094462601)) (lf 95509714830349899919622172) (lf 1826911) (lf 3350935)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (lf 56630151028807) (lf 130857387475110) (lf 3457353)) (node (lf 7315234859) (lf 14966989007) (lf 139104396091597) (lf 12080021509)))) (node (node (node (node (lf 1335443) (lf 16912523388) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 5704933395) (lf 16040911023)) (node (node (lf 10134659219) (lf 10201071640) (lf 10134659219) (lf 10134659219)) (lf 66524816023605) (lf 136904298930377) (lf 2072701)) (node (node (lf 981871590655615122) (lf 138550948364346) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866527) (lf 140202699612375) (lf 3375385)) (node (node (lf 56628540137507) (lf 139654083887216) (lf 56628540137507) (lf 56628540137507)) (lf 99135754527527676485877768) (lf 132506789404901) (lf 3514795))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 14832804037) (lf 1085497268139327664)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 136901614182553) (lf 122060489179290) (lf 140203706269886)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 13624713411) (lf 8302034753247350751392) (lf 3260715)) (node (lf 1384489) (lf 13893198019) (lf 9150666052579048063176) (lf 3473779))) (node (node (node (lf 9887797121271134814212) (lf 10201735192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11363464596172608782356) (lf 122060220711062) (lf 2072805)) (node (node (lf 6715326495144419672198) (lf 117659824472116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466155389082) (lf 121510733455565) (lf 8389533761)) (node (node (lf 53330676293657) (lf 119861129461846) (lf 53330676293657) (lf 53330676293657)) (lf 117111747322053) (lf 13134568226422339960868) (lf 3440955)) (node (lf 11745468587) (lf 14027432133) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 1695879) (lf 15301640209) (lf 1695879) (lf 1695879)) (lf 101167352037526) (lf 48933972287513) (lf 7986667575)) (node (node (lf 7969714099905612644488) (lf 125356540198966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022027194524) (lf 69825498701911) (lf 3514795)) (node (node (lf 29139809902627) (lf 126458870415456) (lf 29139809902627) (lf 29139809902627)) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3375445)) (node (lf 7315365933) (lf 16040714443) (lf 69826572574823) (lf 524293)))) (node (node (node (node (lf 1089541) (lf 1105937) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 6107586627) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 119856968712216) (lf 29138736029715) (lf 29138736029715)) (lf 66524816023593) (lf 9150562459341049888920) (lf 14020088513050138345532)) (node (node (lf 4093878293) (lf 14362001472) (lf 4093878293) (lf 4093878293)) (lf 1144019321196232862) (lf 140202699579599) (lf 3244315)) (node (lf 96218610196643) (lf 128107668906181) (lf 132506789404841) (lf 3457381))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 3959857203) (lf 103367511432038939215151126) (lf 974899)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 1116994424494424216) (lf 51133398294605) (lf 8523849825)) (node (node (lf 10805829787) (lf 136352864600136) (lf 10805829787) (lf 10805829787)) (lf 46734143692867) (lf 1013430876934635680) (lf 3424565)) (node (lf 89464347826477860678582280) (lf 1679437) (lf 16040960171) (lf 3375481))) (node (node (node (lf 1286277) (lf 12482723857) (lf 1286277) (lf 1286277)) (lf 1499191) (lf 66526426882133) (lf 1876149)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 139103053766813) (lf 8120967233)) (node (node (lf 123705863938201) (lf 131955757547606) (lf 123705863938201) (lf 123705863938201)) (lf 8412634141899923931268) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 102816082649251) (lf 15906480325) (lf 16980517101) (lf 1105925))) (node (node (node (lf 927837191354318982) (lf 16107044881) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558581) (lf 123709622509781) (lf 8121147449)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 35738356211759) (lf 52232909938719) (lf 3211529)) (node (node (lf 29140078370853) (lf 139653010145376) (lf 29140078370853) (lf 29140078370853)) (lf 127007486189767) (lf 66527500755017) (lf 3490133)) (node (lf 15906218155) (lf 1712209) (lf 69826438291503) (lf 14228168788))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301910628) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 663569) (lf 16912621692) (lf 663569) (lf 663569)) (lf 35737953558553) (lf 136904298930391) (lf 136904768684216)) (node (node (lf 120407194837147) (lf 117660227125306) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705591) (lf 123710025195679) (lf 3326221)) (node (node (lf 99517145063587) (lf 139653278580836) (lf 99517145063587) (lf 99517145063587)) (lf 7896134315035445444742) (lf 62129454227497) (lf 3473751))) (node (node (node (lf 1122437) (lf 12214919222) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 12544200349672429731908) (lf 132507192074449)) (node (node (lf 86321931657363) (lf 136349643374616) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297269) (lf 122610379350219) (lf 8523833455)) (node (node (lf 14832345243) (lf 16107044928) (lf 14832345243) (lf 14832345243)) (lf 4362592305) (lf 9371950412022486253726) (lf 3211559)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 132506789388489) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 16107233392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3691405331) (lf 122610110881943) (lf 811059)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 105016045559979) (lf 53332555767837) (lf 8523751521)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 55530505183301) (lf 1876069) (lf 3408183)) (node (lf 101716705222793) (lf 6241755205) (lf 130857723052202) (lf 3506553))) (node (node (node (lf 918828892453732484) (lf 14228267092) (lf 918828892453732484) (lf 918828892453732484)) (lf 93696104703966975552176150) (lf 66526426882121) (lf 8121147479)) (node (node (lf 84628054252200188107210760) (lf 102266795671606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3219847)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 47833655337027) (lf 130857454854310) (lf 3227975)) (node (lf 1417261) (lf 7449731143) (lf 139104396091621) (lf 1187973)))) (node (node (node (node (lf 1204359) (lf 16643981317) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 5839167571) (lf 140203907735727)) (node (node (lf 1712273) (lf 98966247473176) (lf 1712273) (lf 1712273)) (lf 66524279136281) (lf 136903762043033) (lf 8523833435)) (node (node (lf 120409073901723) (lf 126456320278586) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309471) (lf 140202833862863) (lf 3260687)) (node (node (lf 56627600613411) (lf 139653412798566) (lf 56627600613411) (lf 56627600613411)) (lf 40136939708425) (lf 66528037642313) (lf 3391835))) (node (node (node (lf 1105927) (lf 1105984) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 12544200349672429617172) (lf 8892402629997261095088)) (node (node (lf 7822230220957885309060) (lf 100066832859176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973658265) (lf 122060556427418) (lf 17114710238)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 4765294659) (lf 123710025179297) (lf 3457321)) (node (lf 127005875364007) (lf 1486230763086635074) (lf 136905372803241) (lf 3359091))) (node (node (node (lf 7379454313395251101828) (lf 16912539772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 29140480991253) (lf 122060287959190) (lf 2040037)) (node (node (lf 118208171532435) (lf 12080119860) (lf 118208171532435) (lf 118208171532435)) (lf 104466222637226) (lf 123709890977997) (lf 8389599329)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 117111478853827) (lf 13134568226422340206628) (lf 3522871)) (node (lf 1400875) (lf 13758980293) (lf 68727060930661) (lf 3375485))) (node (node (node (lf 1695889) (lf 14630920282) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 66526963769429) (lf 8523800631)) (node (node (lf 101715094446217) (lf 117659958689846) (lf 101715094446217) (lf 101715094446217)) (lf 139100906021037) (lf 53332690034775) (lf 3416479)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 1908841) (lf 3490121)) (node (lf 4094042157) (lf 16040730831) (lf 139104396091565) (lf 12080685108)))) (node (node (node (node (lf 1597587) (lf 17046683653) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 6107619411) (lf 17114718415)) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 123709622395033) (lf 8389501021)) (node (node (lf 981886983952629915) (lf 139650460008506) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551833775) (lf 122610245099679) (lf 3408153)) (node (node (lf 56628540203047) (lf 138555109113976) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485861384) (lf 136904835916005) (lf 3375461))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 1761367) (lf 1007735)) (node (node (lf 30238650343447) (lf 116559507521576) (lf 30238650343447) (lf 30238650343447)) (lf 833265998702641304) (lf 1810525) (lf 140203706269886)) (node (node (lf 6375596059) (lf 125357748158536) (lf 6375596059) (lf 6375596059)) (lf 13624729795) (lf 1013431976714764448) (lf 3211569)) (node (lf 57727112241189) (lf 14698537163) (lf 9150634525732254580904) (lf 3506547))) (node (node (node (lf 1286289) (lf 11275477032) (lf 1286289) (lf 1286289)) (lf 11363446580124630417428) (lf 1777753) (lf 2072789)) (node (node (lf 7895918115861830975622) (lf 119858847760436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 139103053766869) (lf 8389402689)) (node (node (lf 87046200935750735069642768) (lf 123159664394326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125908377215173) (lf 15638241477) (lf 3522875)) (node (lf 102815948431523) (lf 14832771277) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 1433759) (lf 15302008932) (lf 1433759) (lf 1433759)) (lf 855785096552431766) (lf 66526426865689) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 126456051843126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1564735) (lf 53332690001951) (lf 3547567)) (node (node (lf 55528088969251) (lf 131956428636256) (lf 55528088969251) (lf 55528088969251)) (lf 118210990497987) (lf 57731273498665) (lf 3391829)) (node (lf 11879686315) (lf 14966972615) (lf 62129856897103) (lf 1089600)))) (node (node (node (node (lf 73733) (lf 1187975) (lf 73733) (lf 73733)) (lf 12819243183) (lf 1744981) (lf 9372026984762097385646)) (node (node (lf 46730922074131) (lf 123155503644696) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023577) (lf 1794139) (lf 16980484285)) (node (node (lf 6241361941) (lf 14630469696) (lf 6241361941) (lf 6241361941)) (lf 1144019320927797406) (lf 140202699579551) (lf 3178785)) (node (lf 100616656707747) (lf 128107668971721) (lf 136904835915977) (lf 3506533))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 3557187619) (lf 103367511405016791359471638) (lf 1007715)) (node (node (lf 47832447049751) (lf 125355600674856) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 68725718605909) (lf 8523849793)) (node (node (lf 10805829783) (lf 138551887888456) (lf 10805829783) (lf 10805829783)) (lf 55530236715075) (lf 6913040483) (lf 3473717)) (node (lf 89464347826477860678565896) (lf 7315497035) (lf 15906463915) (lf 3408249))) (node (node (node (lf 1417349) (lf 524305) (lf 1417349) (lf 1417349)) (lf 31339772698647) (lf 48934106603545) (lf 1745077)) (node (node (lf 13745439023113) (lf 131953475846196) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 139103322218709) (lf 7584096321)) (node (node (lf 725166411895472272) (lf 136353804124246) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412670170696942895236) (lf 108203214755541699262988326) (lf 3408193)) (node (lf 11745452195) (lf 15906611405) (lf 16175177933) (lf 1089543))) (node (node (node (lf 1187857) (lf 16107315312) (lf 1187857) (lf 1187857)) (lf 31339772813353) (lf 119311441764553) (lf 13872496543862660726840)) (node (node (lf 50031738724379) (lf 139650191573046) (lf 50031738724379) (lf 50031738724379)) (lf 35738356211743) (lf 69825364418639) (lf 3227913)) (node (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 127008023060679) (lf 66527500754985) (lf 3539285)) (node (lf 11879686309) (lf 62128917192777) (lf 16175194343) (lf 14362386518))))) (node (node (node (node (node (lf 1204357) (lf 15435874309) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 1187977) (lf 17046683665) (lf 1187977) (lf 1187977)) (lf 66524816023607) (lf 123709622509721) (lf 8523849851)) (node (node (lf 102814874558611) (lf 119859250413626) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672799) (lf 123710025162959) (lf 3162383)) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486430125394151096454) (lf 66527500738633) (lf 3490135))) (node (node (node (lf 1220741) (lf 12482723847) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 12544200349672429731860) (lf 132507192074417)) (node (node (lf 99516071190675) (lf 138548666662936) (lf 99516071190675) (lf 99516071190675)) (lf 101717107875993) (lf 122610379350171) (lf 8523735135)) (node (node (lf 10805813397) (lf 16643981376) (lf 10805813397) (lf 10805813397)) (lf 4362575905) (lf 1843297) (lf 3227943)) (node (lf 100617059360931) (lf 8560262142083443769480) (lf 132506789388457) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 16643981319) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 119311441649815) (lf 679987)) (node (node (lf 100615985504407) (lf 139649252048936) (lf 100615985504407) (lf 100615985504407)) (lf 105016045559963) (lf 68725718556749) (lf 8523751489)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 55531042054213) (lf 59930162520101) (lf 3424567)) (node (lf 6789194545579406164104) (lf 7315497029) (lf 15839346858) (lf 3539321))) (node (node (node (lf 9961593105864873607174) (lf 14362001425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93696104730989123407757334) (lf 48934106505241) (lf 8121147447)) (node (node (lf 84628054252200188107194376) (lf 12214337590) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3227907)) (node (node (lf 3422855203) (lf 126458467762266) (lf 3422855203) (lf 3422855203)) (lf 56629748359235) (lf 1071984270166769830) (lf 3375433)) (node (lf 3288703019) (lf 7449862223) (lf 132507057823949) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 16644087928) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 6107603027) (lf 17114718439)) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (lf 35737953542185) (lf 136904298930389) (lf 8523833403)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866551) (lf 140202833862815) (lf 3326223)) (node (node (lf 56628003282983) (lf 136355548954736) (lf 56628003282983) (lf 56628003282983)) (lf 99135754527527676485877828) (lf 66528037642281) (lf 3440987))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 14832836821) (lf 1085498367919390896)) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 999920078253801626) (lf 17114710206)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 6644392003) (lf 123710025113761) (lf 3522857)) (node (lf 6715398561535624495238) (lf 13893214411) (lf 132506789159081) (lf 3391859))) (node (node (node (lf 630789) (lf 17046683655) (lf 630789) (lf 630789)) (lf 33538661720085) (lf 118761685827734) (lf 2040021)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (lf 104466222637210) (lf 139103322218715) (lf 8389599297)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 125907571876035) (lf 13134550210374361710628) (lf 3359035)) (node (lf 1342097980676988962) (lf 14832738507) (lf 62129722662989) (lf 3391869))) (node (node (node (lf 1302663) (lf 15033171985) (lf 1302663) (lf 1302663)) (lf 104465954168998) (lf 53332287332377) (lf 7986798679)) (node (node (lf 101715631349897) (lf 119858981978166) (lf 101715631349897) (lf 101715631349897)) (lf 139100906021021) (lf 69825498701915) (lf 3449251)) (node (node (lf 93469629776035) (lf 139652607492186) (lf 93469629776035) (lf 93469629776035)) (lf 56630687883331) (lf 62129454243941) (lf 3244363)) (node (lf 7315267629) (lf 13893198023) (lf 9298240007367613317292) (lf 12214902838)))) (node (node (node (node (lf 1597603) (lf 17046741118) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 5839151171) (lf 17114718383)) (node (node (lf 84672462880915) (lf 116558433779736) (lf 84672462880915) (lf 84672462880915)) (lf 66524279119913) (lf 136904298930329) (lf 8389500989)) (node (node (lf 2214830107) (lf 13422362688) (lf 2214830107) (lf 2214830107)) (lf 140200551833759) (lf 140202699612367) (lf 3490073)) (node (node (lf 88858040197222780681601030) (lf 139654620758136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 128107668906183) (lf 136905372803303) (lf 3391845))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 797232803100295312) (lf 48934106488855) (lf 974947)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 1116994424628740264) (lf 53332555817045) (lf 8523849849)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 111063963566275) (lf 1013431976714698912) (lf 3375413)) (node (lf 89464347826477860678582308) (lf 14698504387) (lf 9150666052578913616040) (lf 3539315))) (node (node (node (lf 1417361) (lf 12080783412) (lf 1417361) (lf 1417361)) (lf 11363464594523139899412) (lf 53332287348821) (lf 2072757)) (node (node (lf 7896026205551489900678) (lf 123157382692916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35738222026805) (lf 121510733455517) (lf 8121098337)) (node (node (lf 87046201075363972919820304) (lf 125358687682646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 125908377247941) (lf 1892455) (lf 3178813)) (node (lf 11611234467) (lf 15906513101) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 1695903) (lf 15435874321) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 53332287234073) (lf 8121147497)) (node (node (lf 7969822190145161576584) (lf 131953610063926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738356244535) (lf 52232909938767) (lf 3383707)) (node (node (lf 29140078338083) (lf 136354475212896) (lf 29140078338083) (lf 29140078338083)) (lf 127007083520195) (lf 66528037642343) (lf 3424597)) (node (lf 11611234469) (lf 16040714439) (lf 62129856897071) (lf 13422362629)))) (node (node (node (node (lf 172037) (lf 10201653272) (lf 172037) (lf 172037)) (lf 16040468655) (lf 46734814781461) (lf 1974385)) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 66524279021593) (lf 104576584825608357357961290) (lf 16980353213)) (node (node (lf 6241624093) (lf 15033172032) (lf 6241624093) (lf 6241624093)) (lf 35738356260913) (lf 8265145767599913156766) (lf 3211553)) (node (lf 127004935774371) (lf 8560262142083443769540) (lf 136904835915945) (lf 3539301))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 3557187603) (lf 103367511432038939215052822) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 126455112319016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178124558541550665770) (lf 51133398294557) (lf 8523817073)) (node (node (lf 12819112095) (lf 139651399532616) (lf 12819112095) (lf 12819112095)) (lf 55530505150531) (lf 6778806339) (lf 3506485)) (node (lf 101716705222823) (lf 5436448837) (lf 16040681643) (lf 3424633))) (node (node (node (lf 1417373) (lf 1187904) (lf 1417373) (lf 1417373)) (lf 30239992635415) (lf 53332287348809) (lf 1135043460841767092)) (node (node (lf 84626873552489231146975240) (lf 136351522422836) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 68723570860085) (lf 139103322218701) (lf 3162371)) (node (node (lf 1008894837821505680) (lf 138552827412566) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412670172895966150788) (lf 108203214782563847118569510) (lf 3522881)) (node (lf 12550791339) (lf 8707854109071898132676) (lf 16175177901) (lf 1106053))) (node (node (node (lf 139273) (lf 16643981329) (lf 139273) (lf 139273)) (lf 31339772813337) (lf 136903762043093) (lf 16712016089)) (node (node (lf 50031738740763) (lf 12482773050) (lf 50031738740763) (lf 50031738740763)) (lf 69823350956087) (lf 123710025195735) (lf 3178765)) (node (node (lf 55528894308389) (lf 131956697071716) (lf 55528894308389) (lf 55528894308389)) (lf 118211393151171) (lf 57731273269289) (lf 3359063)) (node (lf 12685025453) (lf 101553901350691461298487312) (lf 17114734831) (lf 14630821978))))) (node (node (node (node (node (lf 1335429) (lf 15436128358) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 1319057) (lf 17046839422) (lf 1319057) (lf 1319057)) (lf 31339772715033) (lf 136903762043081) (lf 8389615707)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 96114251527134608856825886) (lf 140202833862871) (lf 3211535)) (node (node (lf 8412526040113757855876) (lf 136354877866086) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8486466157489704943750) (lf 66527500738601) (lf 3539287))) (node (node (node (lf 1351813) (lf 12483354682) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 12544182333624451366932) (lf 1085498367919587536)) (node (node (lf 117108257235091) (lf 139648178307096) (lf 117108257235091) (lf 117108257235091)) (lf 136901614297257) (lf 122610245001371) (lf 115457101795695841518534718)) (node (node (lf 12684894365) (lf 16912449600) (lf 12684894365) (lf 12684894365)) (lf 4362477601) (lf 53332555735073) (lf 3375401)) (node (lf 127005338427555) (lf 8560262142083443753096) (lf 136904835899593) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339638579237) (lf 122609976533143) (lf 13651140118577370775602)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (lf 103916399583387) (lf 105181121531399715726917660) (lf 8523620417)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 59930162274341) (lf 3473719)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 15973564586) (lf 3187075))) (node (node (node (lf 1302673) (lf 14362484822) (lf 1302673) (lf 1302673)) (lf 93696104730988573316399126) (lf 66526426882073) (lf 8523800679)) (node (node (lf 101715631349911) (lf 109963377180726) (lf 101715631349911) (lf 101715631349911)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3326211)) (node (node (lf 6644129827) (lf 131956025983066) (lf 6644129827) (lf 6644129827)) (lf 47834058006599) (lf 127558852591782) (lf 3408201)) (node (lf 3020251173) (lf 14027448519) (lf 132507057823917) (lf 11275378728)))) (node (node (node (node (lf 1597575) (lf 16912449541) (lf 1597575) (lf 1597575)) (lf 4228243499) (lf 5704933443) (lf 16040911055)) (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (lf 35737953542169) (lf 119311307448473) (lf 8255135803)) (node (node (lf 837756402579759250) (lf 136351925076026) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866543) (lf 122610245099727) (lf 3277079)) (node (node (lf 56628540153895) (lf 138554572243056) (lf 56628540153895) (lf 56628540153895)) (lf 99135754527523827993837576) (lf 66527500509225) (lf 3342685))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 91882494582086001678942224) (lf 14564368581) (lf 1085498367650955440)) (node (node (lf 30238247673875) (lf 11274813480) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280857) (lf 120960977551514) (lf 17114579134)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 13356277955) (lf 1013431976714764496) (lf 3162411)) (node (lf 8486285992611741450374) (lf 14698520779) (lf 136904835670185) (lf 3424627))) (node (node (node (lf 630829) (lf 17046757502) (lf 630829) (lf 630829)) (lf 11363464596172608782372) (lf 999917878962077846) (lf 2039989)) (node (node (lf 118209782210711) (lf 116560312827956) (lf 118209782210711) (lf 118209782210711)) (lf 103366643761306) (lf 123709890977949) (lf 8389533793)) (node (node (lf 35736342749209) (lf 139652204838996) (lf 35736342749209) (lf 35736342749209)) (lf 125908377182403) (lf 13134568224772871192612) (lf 3391803)) (node (lf 102816082665643) (lf 15906480331) (lf 62129722662957) (lf 3416479))) (node (node (node (lf 1433735) (lf 15033573472) (lf 1433735) (lf 1433735)) (lf 104465954168982) (lf 66526426865737) (lf 7986798647)) (node (node (lf 6789122479188201341064) (lf 123157516910646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 851282596235411612) (lf 53332690001999) (lf 3482023)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 56630687948871) (lf 66527500755045) (lf 3342673)) (node (lf 7315234853) (lf 14966972619) (lf 1957999) (lf 12483338298)))) (node (node (node (node (lf 873787397950718084) (lf 1187847) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 5839151123) (lf 140203773452495)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 66524279119897) (lf 136903761928345) (lf 8389369917)) (node (node (lf 1946378261) (lf 14227767360) (lf 1946378261) (lf 1946378261)) (lf 860289795624386718) (lf 140202699612319) (lf 3522841)) (node (node (lf 88859811120685952352403462) (lf 139654889193596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 128107132035269) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 3691421747) (lf 103367511432038939215151174) (lf 974931)) (node (node (lf 47832447000599) (lf 119858042454056) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424628740248) (lf 68725987057755) (lf 8523849841)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 1013431976446263456) (lf 3391797)) (node (lf 89464347826474012186542088) (lf 981897982156300482) (lf 16040960203) (lf 3252619))) (node (node (node (lf 1679505) (lf 12215001142) (lf 1679505) (lf 1679505)) (lf 11363464596172608667668) (lf 48934106603593) (lf 1876181)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311931) (lf 139103053766861) (lf 8121098305)) (node (node (lf 123705863954585) (lf 126458199326806) (lf 123705863954585) (lf 123705863954585)) (lf 7822338331541218279556) (lf 108203214782563847118798918) (lf 3277119)) (node (lf 12550774955) (lf 14832738501) (lf 16175177957) (lf 3441023))) (node (node (node (lf 1695919) (lf 15436226662) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 66526426767385) (lf 8121147481)) (node (node (lf 7969822190145161560200) (lf 136351656640566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823350956091) (lf 69825364451415) (lf 3178761)) (node (node (lf 55528894275619) (lf 138553498501216) (lf 55528894275619) (lf 55528894275619)) (lf 118211393167559) (lf 62129454243913) (lf 3473749)) (node (lf 12684992683) (lf 16040845519) (lf 69826438291535) (lf 13422862408)))) (node (node (node (node (lf 303109) (lf 11275395112) (lf 303109) (lf 303109)) (lf 11745452199) (lf 48933972254741) (lf 62129856946257)) (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 10805813403) (lf 15301640256) (lf 10805813403) (lf 10805813403)) (lf 4362592317) (lf 9371954918371161129118) (lf 3244321)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 128108608430249) (lf 3359079))) (node (node (node (lf 79790579942186610048679940) (lf 15436144742) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959873587) (lf 103367511432038389123694614) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 131952670539816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 8523817057)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 55531042021443) (lf 6778806307) (lf 3522869)) (node (lf 97318121824393) (lf 6241787981) (lf 15973843146) (lf 3449251))) (node (node (node (lf 1679517) (lf 13422362641) (lf 1679517) (lf 1679517)) (lf 93696104730989123407855654) (lf 66526963769431) (lf 8523817079)) (node (node (lf 84628054252200188107210772) (lf 138550545711156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221977645) (lf 139103322218653) (lf 3187075)) (node (node (lf 1008894837821472912) (lf 139652339056726) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8412670172896167501956) (lf 131407143297191) (lf 3547567)) (node (lf 12550758563) (lf 6376005711) (lf 16980484301) (lf 1187845))) (node (node (node (lf 270353) (lf 16644186232) (lf 270353) (lf 270353)) (lf 66524279136309) (lf 119311441764505) (lf 16712016057)) (node (node (lf 50031738707987) (lf 109963645616186) (lf 50031738707987) (lf 50031738707987)) (lf 69823350956079) (lf 123710025195727) (lf 3195149)) (node (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (lf 127008023044291) (lf 66528037642341) (lf 3408215)) (node (lf 15906250925) (lf 114912858317001) (lf 16175194319) (lf 15033475168))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29a631c809f02fa0a4c1294a6786620f2c1ae4a658c0e069c2b14a478702291a531c96f09062552530ca611262120c4964a61890e12444a94a5f87ae0d7252ec6070c5d296e043808b10ce21bc241853694b324f42c4898294af21ec361888681cb0a4c01e80e494ab294c49a85891179294e2b8857311610eb626c83ac94a3124c29b4a4f86f2158223fc47f089929362fd85609497165c2b147a98c62087431341998332071a3b4c7a90ed129262828377089d291e3028560948b27d43dd47818f7e1e02521c5b9086d29063e9877c947f277c3c94a3d900a27bc40047578e161e9c3ab4a3b86d6155a386c5d9099a1a7a374c0650dd21c3251cc2dd057d28de3cf87d30ec928d608682d08bcb1794031472d8de61cb2519c37b089927be010801f13dd1ef62f487bc946317c4517c53b0aad28b629d855a9457068c2b14a298a32289e30b86aa944b0dec2b04755844a01e2174c75505d11cde3e78736944712042254a218af219ea50fc4fd08951fa600f801d0fd11e563e787948f7b17ac03147158f221c52376c6ed0f792876241844a9437172c2b689da9433142c50bc6130d55285620584268e571cec0db86ef8dde1caa509c6470e6a1f4c3d54a118a0e1aba507c6030d5928361bf84508f9b1f3c3e64a0b834609c2504c9b50e6911e623c85070895281e2fe86aa940b0a9c138473f8de61cfa501c6030d550a7e14f82709403109c4ffc6f10ef127f621387998f321ea43bb49fb8ef227e63c8873c93ef1d9c4fac7cf0ee527ce4e1873a93e3144422849ef8a761532392c7b70e4927b62fd85628e9b1bd43a647e984a61fa23b5c6f10ed527ae330867a87cb0dbc21b83e50aad27a61bd85668ec71c243db876293cf19b420984f506de10da4f2c47b089927164e287368fd3193c3f449e3854609c2398c7a70e61278611c82dd049d277e3e9879e93bb0d142a649db8a76152a4eac3f513a9276630c83f500f1275e2fd85c693ab08a403c49d384f215b431d8633045a063c0be85590e4f06d43cf87d30e4d273630486aa938b1f3c3dd49bf817602e44d547a39136027c46a45bd8e8e135e3d487a2820b04142de8978820b27344bb84d7020a07740ef81d710de20dc3ff868b137e25841da83b3075e005c03c8063021a13644e945bd820a135c2de81dd10de20dc4e2810509ae16f435649cd89ae04140ee81df03ae21bc41b87ff0d0a1a1c4bc8961076a0ecc1d7801700f2018c4e6810d062204bc16649c58d560c444e249d3859a052c25549cd89ae04140ee81df10de20dc3ff86850d0e25e44b083b513aa005c4e4c10d095527161f7807893871bbc3cc49c1816e098237fc18f04bd177e21c84250b7327243be44d7820a07740eb886f106e1ffc4e085b912f21a14345897712c2042c08380790bbe018c2df84d707ee12a22dcc9c1020a07740eb886f106e1ffc2dc89770d0e2584085810713aa1bfc03184a907b616fa2dcc10513820b2435689c3020a27142dc869e938704144e082c910de20dc4e689c30dfd273643787ff0246177c2df49c1939a270425889610d161aac4bc49cd906e21bc4e289c10962258434589790dfe0c4416649c1938a04140ee81d713822584345868712f225dc4e985bf0bb225cc4e6891c93a71aa416649c190de20dc3ff84af13aa25e434289771382136403149c5820a07744378837058e27144bc89d312ee1a1c4b084b113ab145c28a807893a727144bc8105058624744e78973139b19244e649d18dd61cdc12849cf8bfa1ab24e6c6d712e9272637a8770936f000c0bf89b6938b041416381d710de1ffc342868b12ee258417680631383135c25743ad89ae018a082c105059e20dc43783ad12f2271437f85c70b8204143ff89c112ee1a1c4b083b300f2271e18782d0938b0eb44bc810506220b424e0c2ed0bbd0eb6082886f0ffe1a144bb83ad059e26fe342897705da26fa1d6c5c50bbe0bb4167410590de20dc3ff810502420eb408589bd0dfe25e434289bf12ee177c2e249bd8b82171c10283cf00c50eb6082812110de1ffc4b083ad0d0e26f2082c86f0ffe2714086810512c20b2c34389c112ee177c2e049c590de20dc3ff89c70216041c16589c10b82171c2ef83b312ee01e434289c4938f271c4ba89610d0e25dc16589c10b8224742ec86d712e5271e3ff883710de0b2c0a189c10b82171c1e789c7002e272408383b300c601e410189cb844a05b24e4c9610d0e19244bb49c790de20dc1da83b112c201e434589c5861e25e24e0c14310de20dc3ff822900f2184c1f889790b8a1a14345897712c2041c2ef43ad92c21a1c4bb868b12f2171443787ff058a04841758063075a27044e1c1450d5d27064b0868b12f221bc41b80790c2a17024dfc86f0ffe1a14345897712c20bac1d780628dff185430980788dc7014437186fe937b177c4bb46dd8dba000a4ddc3b50b8926e600189b780a21b743e386fc936b1f4c3a045e18dea0dac3cf85568bbf17842ef806293670ecc28a84a893630dec22449af868a24c24d6c6b70d7a25dc3248974935706440c987078006019437087c90e0d26a63838064934f1eac3e987b8934b0cc42df49a3819211324d0c29111c9267e4728299115526764cd88e50522231a4cdc27f050a232a4ccc99912fe261c2b6898c933326644bd857512f926662b7857f1309) (q (ReplayFast.packedGroup 6 0xb2c09089bc8bcb179c2f24afd8a76199c2f8855895f7068c1364af995f219ac338895e95f323ac33488fa95ef238c338890295eb198c33288ea95e7262c334895695e306a413a4aef816e119421d44df8616275226ec4dd09be018a576c05f00c20bba575c3d5080d29be29d8a6e95d30a0411f8ae785ea097a3d6c7ad0c8d1d5601c875495cb182c18786ac95c714644e64ae18462182c3174aa188d210345504adf862a1aba568c239046e238a555c3150a361aba3d3c17d0f4e14a2551c84700f128fe0a384508e0b1f1c38247a793e6093a3b9c557147e1522385c6470ee610da05ec065017a1c2c3d3870e94af08e4127479988461e642a649f7861a09d240dc66d15bd1e7e2b68345071a27dc211467d8fa21a622f0c237138110b652d842d10ee024402980570966192432684e70bc2221c32588730a76193c42a864d10c619b40458089010e14dc229867d092a12444288861013e0dac2b88a950ee21f4c3cf8557146217bc55545e18c9621cc29d864d10c6102c336808b010e14dc3558491154617bc2fe88610ee221ec2c085e0885b014c02b842d0c922b42216c0910116021c2168861092214da216ca5b01220a8456a8887099a220c21684330116022402a881b00d6015c1c48a570bf61adc43d47758f7e1dd252bc56107060ed42df864b0c5e17b2216c0910b2a21ec52b88830d6e10b252bc59505420244266886f15aa295a568c64d09cd1e5e3df879694b72b4443f864915a221fc048888314b61b3c35c887b140e221a562c47b13611d2e3af874a89c717ec56244e18a76172c53d442b868a10aa150c0910116021c02980570542138c2704adf886e155c56ec4d70f052b6e552888689c7194c15080910116021c02980570a6e138a4fcc36b07f60e32270c53709c11de63bc89f904a110b656a8886854310b4029805715a221fc24682a0937f09844df825e8e131c240324ad98bfa1ac256bc36b08752b465688ab6959b2b344414ad18122217436b8ad095ab1834355442d80a6015c21684e08deb022c044856b0de92b4e2f7862c95a31aac2fe887a9593077c16840919592220c0488acf90fe2b36366885c9597186c2df40918c9a0242564c65301212b1e11b824e8a5305f44ed409180ae014c04885290a0e14442704ac5811602243174ac3811602242ca862e9583164c30d4abf93be1dc23b1c76300c92af604f82529577063c2ac45298a522adc21f47458f7e1d1255cc17d049e27cc4ee4ab7910e2ad6360885c9567176435e887a956319444394aa98e6a1e4c20fc253083e1532539c473013e29cc33d46f1819203d2294c09100ae014c27384fd09c9024603580670122221c2908523099a1bc444186b510fd024602b80530122139c28084e481230244437864910fe1b542944a438f0a1e443a447738efe1f3c3d646eb8cda102c1b58345086e16e42114529954a21ea048c86310ce12cc04380850a520244378887f10ba1164521877d0f761bac3b98a95012e03c4428809f0caa21523bec6c10d9a221c3be88829487021c0428277053603d4428477d8cc6022c044867b0ad61b5c43d86f58c5e18c430185e310ee15bc43946f180ae014c324888309ce139428088870bbf1aec42e458f94862a5206ac6711551024602b8053012221bc27380d5087f192443f40d58db22172048c0ad10c6219c20584e90966022c0448087010a035442a809110fe198c22c84390bbe1df404b809f0dea21443b887b901ee108c13b83370cf615ac1d388610b1615e443d88770c5e217430186c1110d024643184b309d2035442a80ad10ce102c02b80530122214422d809f152a1dc437a877d087219a4443850105431924272409190aa021c04280530fc6024406082a9015203da048c0ad10c6219c205808b010e0214033881b00ae1f8c42b80d70ce208dc009809101ee09dc158885310ba0a843a486f10f0a10e421f845706c221841d285a706ba0e7a150c26304c2063c17982fd10ee221c14ec60d0d59035655880d50c9e21fa06ac0ad10ce102c0458087010a019c40d866308b210e43be86f50ee21ee42118337053a035407b82770556163a14ec33710ce116415080130182214414e8861068a1964439429d90ce198c045808500d6206c1d3839f0ad60e1c14e867a8b1f19ec429856b0b1e0e9c43042a1810e0214033881b01a6035c15080f6956302b443380970c9e21fc22c85df8816198c2ef4aaf8cf610e4556ca410f712aae317887a955302dc21c4aa78ee219c405b86f50efa10e254dca9b04a12a9604580890bfa17643164aa388a6022c04384910a6a21842598aa1868a108a54fc5010a692a7620584229537290439a4a9986c20e8254bc5ef0d552a562058424934f15bc32389a713d52a4e0d48568952306a42b3475d8ad60e82379c6f30eb92a3e11f826086870d0c2a44a8d85ea0982545c18f0ab51d063a087d30e211f2621d838b01c11c8e00187230dc31f243704a89816e098a543c23704c12a16148885c942b027c50a46fd8dfa014253bc08b011215ac2bf8a76950713a429a4a81881629fe04f8424853b167c14e885294fb161453dc3450a911b7e4fe85488dbb1b7c36e4a7986d610da539ca730f8529de318887a94eb15fc43d4a7393fe1092538c09f04a129be1a285490f32108a536c63502fa29a4535c9f30a95) (ReplayFast.packedGroup 6 0x109c5cac9ff0f5d29c61478a70972727ec2134b918a12141459c4b8f93861c0252dc0870116296c29a4b8d971a021c04580910a712e36043808b0a6d2e2e27e853285b712e44dc425584720b6c12a4b89868e173459b4b878972108a5c2c295051a24925c1c1f912c52e0604f842696ff12044d84b7d8aae190421b4b7b86620f2c1ac4b798df61b9a5bacb7507192dde1b18415086d2dd6520876496e7102c21b4b71890e26c25b6cb6d09512dbe01e838e96db05142574b6b8a7e14f41e389b8897f12fc4d44b698ba620825b3c3410725215642a800b001e00343df44b7898212da107c53b0ae615320e6c20f03992d9600687b083cf00343e9416382c6079c0e64b63819203ca5b0c73d0e2a03825afc17113710956050825496bb122c59a4b5b882202742124b5989ae1c025abc53b13552d562cb8a248a4f14fc29e820a81cb1cf438a89ff0e761da44e1809f08da00f41a2821301ca149c1c94b5382d607825a8c02d036d2d3e205895e969b24a417a88fa96971de454a4a33819212245194b4983520e0459c4213868a1624211864113b90836106821303692d1e16980f9057d2d161a28550968707542e04b41881610e259fc40b0f212cf611c82db167702841284b39801e002c01c4b3782fa154225fc4c3097e1b8a598c29504722cc220ec2530c8210742a64a09941207e253fc9f304a5103e20784110db91e962368a7e8bab175402887a4966b0324225441988321e2a0c5c18d03161c1a599c0c904dd2cc616c8179049d2cbe597894308ae24c2597c45508ba24aa596c36b10351d8607f89b8869321ac007800b001a1eaa001c34900061d82595c2390f151db6346868f12d90eae1d586e50ed92ca65948299052222a2594c8af052a232a0fcc2d503f12c9e11f825e964b146428d800e96470fa41f983a49643077c2f34111828a04422c3c9830b0e2312583c1a70ad12bf60ef8b0f0b812ae658785be94df01dc1f785c703ea0782518c5970ac1213e01d80370899212e17b830311c9211e0a2810e90871a243428912907f0524069483b86960e7a2c6c5830b1a25fa024c085009120de406887f00c520ce4788827118d20c6066826e905f1a1c3448904905b07cc2e0445f8fb2117c40e482b80be043a2f6c03b007215a20c2c5bf03ea17b20b4c1690309209e0be89e0904723c4154889c83f308e4146817d049d07d62df81f90b8d06160fa8184904305ec4ed47a78ae61e9a375c4570dd5207e2b68a30802f202400b481d8ff6209a40cc7f9104520463f988208ffb1fb440f47dd902220723ecc7ff10311f4e40687d88f9f20543e947c78fee1f3a3dfc7eb0f8d1ede3f287be8f6b201c3db47b390061ed23d8c7e70f651eb63f787b08f571ff43d640798fc601e23acc7e10f5500d6011803480571f6c015404b80321d62024c0230095011e01180468087008c024402d80fa00b201fc07d007d010603e8042805b00b4020403f805a00fa021c02d008501e63ee8078801f003c03c400d801a01e2005c00b00f1005e4218016904f20c400b4823905e005a410c82b002d207e4118016903b212c00b4819906e005a3ecc847002d1f4e42780168f9f20b400b47c79042005a3dfc81d002d1ede41f80168f6b20ec00b47b3903e005a3d8c827002d1eb641980168f57206400b406f80de005a036c06d002d00ee01d8016807300e400b4035806a005a015c02b002d1d663ec801680e301c400b4037806e005a028c75900a1000e3ac80028dcb1edc37247218f6e1c8237dc7b70df51cbe3e3872e8f231efc3d5478b8f9e1eb23c4c7cf0f151d3e3e7874e8e071f4c381475f8fa61e223a9c75f0ea51c5e3af87168f0b1e443c246478f6a191a3d7c7b30c8d1eae3d786468e071eac32347018f62191a028c70300a11b9e380805080071b9c00146e58dca000a4dfc66f137d0c1e2f883069357162455c47738a761dca2bbc57114dd0f9633683e4806300c44d544e18aee1382539c29714e52bbe3388aee9463199c51849d985622c1a3abc56d15f9137e01d84de8a530ac43ab422f8ae614a20aac03b13b102fe01780be81030204117407f80fe05520a9c07f02a5060600f8180832b00c40ca41978062065a1b8c03306e10d2601083488083006c020403f803600fa1fec08307f9010e00d804295d7022c5754a5f8052297a1c3c03b070d0e0e01d8382870b00ec1c2435b80520d6a025c0350095101e04584068813022c20440a9804a02a211ac0890469056e043815a82bf021c0af4047806a011a024c0350091275601d89d481a300dc06840d3806e034a0d6c0390359035e01b80d686af00a41ab40ab804a02aa0c3c027030d0576043815c835f00e40d7435d80520d721acc02906b10d7e014835e830b009c0c24a678052299a58fc06105e12c761d984a896370ecc2e24b19870215a258bc3f707d218ba58ac04507492c4e32589448e731efc39c4b11828a0b32587c5db0bba018a382c1d7059501963828064961b14043574b0b8a161ac210ac2150426097a370c4f7082610da25bc4b712810f5631483d50c5d082e37080028413082c104825e961307741654b078b5e125c3414757808a125c07a45f38c1a1aca183c5f30bea01943ab8306960b077c1654b03823e0b32580c5af090e1a0a1d8c3b106692bfe2098940937b101431745e785a2))) (q (ReplayFast.packedGroup 6 0xad424987f716ce20541b1867b0f761ee43e28737136a1bcc126817500320be410481b302a61c7438f86fb020106ce0048007000a0ca436b82d5101206cc3d641758ce208dc13c82fb0176098200cc7f30fda09e411b87fb0ff219c40048007000a1f4c22c8433004e1f9415a849316ce20541b1867b0f761cdc12687b914821f043b487f708161f843ed81750df226a41b3843708760f7c05c838d07220d141a08339007e200c00c824f05c619443ee40198fc21f6c00c817916bd05d63f987ed04f208dc3fd87f90ce2002400380050fa6116421980270fca0ad42498b67102a0d8c33d87bb0e6e09343dc8a410f821da43fb840b0fc21f6c00c81010dee1bec0328367086e10ec1ef80b9071a0d0419c86e704160b7c0ba824e849b0b8459d410188b219ec3dd89f50f2a102c3f08009000e0064002810105c60b7c3ee86e30682109c04e824d16d630921b1c7f7001215ac2bc858b100e20243018561070605c628586aa8203116433d87bb0f821cdc3b48251049e02743f087db00320404105817102ea00fc32e41018fc2006419c8363153a0e341c783bf020200fa5b3c009000e00145f644fb89f60d9c21b465d8dc630145b342b58012001c00287d30fe60ad440182ef8ca22ffa15ac245004e1f9421980f7056a1fec3fc8009000e00143e9845908161fb433882370fe609e43f087db00b6016400c85430cba2f8c33d86d70d821eec404881513ea1cdc5cc81b30fee1fbc177834505aa2cf452b870d153a109c0bf81770f56027425c868f0dce1e2c29e86e496d71f843ed8019153a15445b5854c97c700240038005184e161440487c7173300a401185ad17ed1fee3f98009000e001420d8c230fba193418fc6cd0fa50ade368801681ef0094011800501e603dc09d80d6804f002400380050ff61f4c5f187ff004e12cc12287f300b601640048007000a1b5c36086cd101220543ee8b9905de06ce5fa8ae500f20c4460740278012001c00287fb0fa61fb4332824501b20adc11b87f304f2008c0138c2f0ff2027c2398c330f56103453984250ad61dc43bd89b50e7e0944129831f04be06240d981c70fcd30ce002800700121fcc3f68279046e1fec3e98c2f0ff21b343ee8be30ffe091402d8059099a1b5c3608809102a140438682d305de1de440e8a11058a12aa618c2f105992fb65f687d2985f002400380050ff61f4c3f9865317fd30b61f5807897c7002400380050ff61f4c5eec6d90fe51fee3f98005000e002432487dd0ff61b4c3ff47c98816116c04f8bc104a21cd439e8a410e2a1f223bcc09f08b61de454047fb8fda2f743fd80b7046e1fcc13c8009000e0014324864b0c9a1f7440187f905c6027c22d8c1b15360944274873d13fe1c5454080df096605342994bdd81b200240038005090619343fc8bdd096619243ee84bb17c61eaa5eec7f3000a001c00486490fba0b8c3f6823704f2027c128873d13fe2f740048007000a10ac3e386d1101230a62d48c28885711c42154aa7881a116c54084f7154d29ae0be8a6b04a5039604f80e4985716a45f24b938b521a0a182c17d0b122e4a080c1790dc502360468100816719ac18280b304c130a60148023080a12041d34c278afe309632888029847001400480071843194c40c4c1f8c921f7260ec53b0e15306e0048007000a120c24a84910ff61edc3fb8c19868a2f0260bc6b50fa530563268818981710346054c13817610e2608c6d5002d303e28686ae981b0b4c34f4c0b813e2e8a604c7030f71301e2068424980b0ef41df8a9c823b047408c8a9495bb14ec56e4c0382fe0b7c1274c0183ba17025ffc6cd0fb92ff617e825e97f717ec5aa4bf98db21ffa5fbc405074d2fd628589cc97e700940118157028e03ba5f8c6ad0d5e182c3048bef8a1a01e25b1cb6310392fb636087f297d7182c304807895a715842b38607035906e629d818f0cde2c9c3a187470f2a1bbc3b484d70a9206e41c985590b9208ac1fc8ad281cb05f4072825297270d144ee82530c822e4a5f4c5070d552f9e377822d03692d8e012802316c52f9635b801697c713f425580d1143d2d865b0825297ab16845ea880297c31ebc3c28aee9537102c22d809f153603525efc67113812f76325880297b70d140be879897b308a4188861300f102d62ad80b503152f5e2e5801697ab002400380050b2a16ac2d487b50f622d5c3fb4bd3868e0cfc4dc4bd18d9e005a5e7c455081603542dc87a4979b18543564add8c1a201a53cc66d14f10c8656e855a81c7063c05b866d06d615f401e8aef0f061e1c37787170e9606e4071832104c92f2e2d483a697930db41b78706978f09845e2c74b0c8d2f0e20684b50f492e06205845b17012f06205845b013e1de42134bbf880a0e925dec32f070d2eee20285389773116c5404bb784c227464e88742976b0b340fb82d0860f08dc2b6853b045e1e9c0c7879305c6277c4da855904c6097c09a830697671b444944bb18c86093a5d7c13f02b52eb61a2840d17572e3c2a441058d1204144834ba990de003400587d8974f12ac258812f079a018a4dbc177136d2e9629f823b0f152e8e16e84bb174309444fd8424973f146430b86b281a30504068421184c208441314b9d801a003c01b4b9b88ee11944ad4b998bb21a7a5a0c45916812c4e3268b128f971f2c3af849c972f) (q (ReplayFast.packedGroup 6 0x11bc0c547978f2e1ce45d8854c8f8716640d0c1a10ac50d0e2e883428f7f215c006800b001e1ff23dec7b7124e1b044cb47b78d6a1b3449443df924e244457388f886cf11bc1b343758ac615841ba81a9007509061ef82410dc91df6428800d001e002c3db475d846e19c460e4715846e09e412f46fb8d5e20fc13a46df868a1b7a37ac6f514e900160028ba68bdb00145c845e7800a2e722f2c0051691162e0028b388aff001457e44dd800a2c82037c00500dd0f860028ab880db00140364037800a00da038c00500e100e60028038875b0014427403b800a00ea1d0c0050bd90cae00285e4863f001426e4307800a179a08ec005161d024600287bc80c700141d64055800a018a001cb8d0f861c543dc8a410f7627d42058459150a198c0458087010a01a4033806b0926214404f8a81084e12cc19b80570a6a04741a484e9016210dc0018a9880a727d454a840b084e12cc1a2887300aa21ac02b886f0982014a02bc08b010e2a7a02ac20900a7194444140258836015c02a8053106e0ad4035806700d20d24209809109d22a1422986630866022c042849910a2027c1838437087202c400183a1066e109c4fa87bb0efa2172001c09f0712104c5428663102e01ec3ef856b0cf629cc3dd84b9097a1e544fa8737084e0cac00182d30d3e19442e48873004a03dc42989db0b3e21da001c81700f61f7c1288257047603dc0014307811602143bf878513ea1f0c213867b066e1d7215ac06b00ce01a41a4841309d22a14229866306c210dc3c287c30cf615fc558420d84f60c1a0c5c78b0f7619ea07bc347067e26da03cc53b01ee01e40a6818a831b10ec1f0843880f3276c41080788317062c4d481b503da1b8a0a6c18d041a156208ec439029a037a07bc17b00f305cc4dc40258816109c0be8009067e094c12b8643047a04742a586e503e21b9a00cc005007200dc11b82390ffa27dc3d6400982ee08ec12940078bb2189a002c009000e001400c87d30b1620245ee87ff0fe61b0440a8bf500f22fc2011ca45084d00663248009000e00143ee87f30d9a1b4c40687ff0046123424887f900321fda011c007000a00243ee87f30d9a203401187f7182a00660048007000a00643ee87f30d9a203415a82a70f620a8c3df82a90f6e09dc07b80250df6200c2058029813e27f2011c005000e00243ee87f30da61ffc366880d0da220240148023100d0ad6002800700121f743f986d30ffe1b3440686d11012193c3df82b5051e0a343f287e7092a1fea15ac007000a00243ee87f30d9a203432787bf0da61ffc35d8815063e1fbc11c82e30c9a1fe436888090df6200c5ea8c1b0d0503de0048007000a207415a87ff01ee1f74369881081ef00140048007103a0ad43ff80f70fe50ad60048007000a0ad400b858b101a19243ee86d110210ad60048007000a20440048007000a0ad43ee86bb102a141c50347fb80320a9c2d58682856b0ad45088bf500f100960048007000a1fec3e987f30d9a1b5c36c86c10fba20243ff8815004a308a3fdc7fb0fca114c00c8009000e0014154864d0d0619243fc87dd16c61f1c2d482b70fe51fee0048007000a1fec3fc845b08e211cc236881d0f8e20343ff8c29102200240038005002e1b1440a850714221aac309807896c7114c00c8009000e0014238845716c61f925b3c61118011886310853496bf166451549fd8b120d144fe830496770b7c0bf825695bb144c2254a83870a11424e3c57306d60d145b74807880a2f2a3f6c2d504721e9a3f1c4130fc50c160be83050c8627723f5c33b0a7a153203cc07900311f8e27b84388fc31bdc01f431f80320c34356826d0d5e089c18f47db882613ac21c47c58d92005a3d5c4a90e3f0fdc2df46fb8012001c002864b0fa619443ee86cd102119760648485143d01e6189831500f1162e0048007000a1b5c4084411844a06ba1efc24308221e2a1b3c34514fa190421343638caa2ffa19cc4e9140d05360a68a82863f142c5f742fb88b60352012c009000e001423984590fca2074012850705f5006600c87eb0fe6002400380050caa193c18f87dc8413103425d8424804f16642b140198032001400480070ffe1fcc104880d0c92009a104c7f300322fe20d9c23704f20bd43478bc681ef1b6410440278da61f7200cc0270fca1fcc0048007000a006440e80f70fba06cc40a8507004a1b4440482fb97d61aaa012c485004a008c0ab80c701e106ce3f98005000e00240d980f78fe603dc15ac8150d820826324880c822307742e3410184520c6a07bc0270fca001400480070032207424285070d561abc11486490fa603dc08080e7018e30b429b4101890a1f8c012802301e2113c0ab89d481ef009c3f280050012001c3f98bf317d6016636b801680330064324805880b707744e3405982022054122805b00b2002400380050fba0bc408880f70d121a1c3d687ab0a021aac5ec86ae82231fcc3f680590012001c00282f305ea1eb435782cd0a02044207bc7f305c6006408088150012001c00280270fca10cc24a80f705621ec43fd87f908161fb4338823704f21b444048bd50c96200c0be824f0e6a26d4381825f0a762b740c48563100d04060048007000a1fcc08081b38d761f72080c64900331fec3fc87ed0ce210cc29280270fca08dc3f982790012001c00287d308b2) (ReplayFast.packedGroup 6 0x38a404c40d10111fe611b87f88bc309f42f042418c860902182c589060903962c480e481ef007c07b40e38502038a019c0331791202611c8ba28ff708e460547f984fa2a6a3fbc66b17f9178633885e08fdb0a343f644fb8cd213ea2c1c58317111f8e1fb8a6e8fbf15cc5b447c38c0e1f0a3dac6690fc51d363318b408e5718342b4467f843e2d4a03dc3ed00f5034604980d08c67184c15ac6ad022b022c3368671022a23cc18a83131242055415a86ab0a16177e36989708b6b1b44490455f87460f9c1d342b5862a0c4c309815580060034005800f0f690456306864f0ce20454463864d11d2192c478808b02aa0ad41bcc14b0d550ad631c86350b16158c472859d0b360b8c45588e7051a26aa0aac6710116157c47a86ab0ce2142c36788ee822b193c0458315062604540aa8379056a232a1bcc7550abe193c1bc86d111b505560018313062a185c0aa800b0b1619fc2f3827086f3192c3aa855f0b6a0de4368897c8b6b19342c6c6d11291157e355859507e615821bcc55f06f2165436888be8abf0b8c31c8635051a26ac368855f0ac216542cd8936856b192c48f88af02fa09a430b82b506f3157c2b042b58c2e192c48f864d122e022c31b86350ad6166c35589150a1614541a28457123a12dc3cc426980060034005800f1021022e33686710cc61bd4045864b0c9a19243278981129a262446f829d124e18e431a831506260c3448882d5022a230c14689ab1276166c0aa8a4f0ea90556001861702aa162c2b341158006068c2ce83788117000c33186710dea19b44c389930ca219544bf88dd011624e449287f705e60c54186890f022a0ad44c682691182167c1bcca2b02aa159a134c2d512fe18e431a863302fa07e42c6873b0e6a270c3a6854b057a17240e5860d0b810456331830d121e0c54492866d130e06242c585df0c2e0de40be8b8503f21584518873b0ad62f9c4c6408b8cc6264c32a88dd0ca6252c328897f0cda261c33886f50c6a022c0be858913ba1e7439f865112fe195446e892503f20452045c0030cc6264c329894b0ca225fc1a2865511ba19b44c3808b0ce21bd446085df15f609c421683150626243c49282d504d2228c06085e70c2e15a42afc3f30d5509a631c828f1781022e33186710dea19b4395898713261944329865512fe252c46e808b127216d432a88dd124a0b5408ac90f061a0a72045c6630caa2374329894b0ca225fc405866d130e21f413b86390c6a18cc1c4855f02fa1f7c06c89250fee0bcc1868269121e0ad416a81f9131a1cec39a87370b1a08b44e186ef0e9a1d6c194854b171206ec15f81150b9e022a3fbc6630cda0a744c347df8362195415c455f8006198c33689871182177c2cf85670ac6055418a855e8b6b09dc33184330c7218d41a289ab178216d445147558006002c007800d07411cae00182770cc619c437a866d0c6e192c326864905460a9c340867f055226044a6898911be230c452804708b629a404f873d13fa27fc49d8427066e0e8c2af831504d205542b1455f80061abc35681550abe052413a46f591f2192447b45df9182068c4c345b585520a9445a86631181162e001875489c700342c544c586062c9a25fc2e3087f09e4563442d861a09b21b3c03d0e562af2150c5f5097d070604f827d04a1000e0e0888300060a84437434185ea2a3a150c6d310b907060e0887b05422b6a16dc23704c50706001886f0daa1b3c0e0887e856b180c52542a185422ad443f42a18bbe07063248882816b2f2c5de83a481171b8c37c802c811314ec2ac40878b9e1bf203dc3330709019e20984f714f1000e03388630006220c5c6848d159d01ae26283410845019e0338b8d092a21fc0018acc80cf000c4418acf171a019c205885108b6000c441808b0112021c21684910a6a2184274807b110e1adc43d806b0c621724271887714f2175c3bf88730f2a14ec2b88a7a810b1c5c070407b89d2202442e86d110f61fec43b86eb0c9621ca035c56b00ce19a4428845b102e01ec3ef84910b4216ac2ca886110e6214c43b89c706d602d43b240698b2a293202bc283013e0b8c11b89d100ad019e43380670ff221fa033c00311061fdc35a888680af0bf44e04025876a12a2001c003110e192443f8ab30049000e324887f004a17240458087054214d42748b8d08a6205c03d806900ce1f7c03580570fee0d2433186530ca21954431887310aa1bd4542867b00061eec3dc88610f2a27d4520834514fa0d9c2a88a9d16ee14fc04e80a102fe0b6a029c2931781009621f8ab70ce6022c04382a10a6a13a45c68453010a01a4033806b00ae1fdc32986510caa0d24331841310c621cc42a8aa514ee2a1433d887b0f761ee40018025056a2904430843914f2014c0568877012e183407785690ac207042da42a1899a0a82406c275038209ba404c06900ce01ac26084bb10de14041a44803821a12ba106c66f04191ffe13d87a68ff7180c56147f989062e323fbc8670a0e296a3f9c78b0e8627023f7c3a5177a0e9a2fbc7b9136a19c431f8263017202dc12f81350c761f0426b86ef0ab20dac10a8bc900ca05cc37b8b50887b18ec3198a8a882309c4208826e882f077c2e242038b6e080c4e58306816b277c52087ef086e10f42fb8641082a105c05a47ef93be29045be47e787b604bc02a47e5881a)))) (q (q (ReplayFast.packedGroup 6 0x23445728459119219ec11f868f0f761ee43c58a410a7610dc46c83610e5529be0a583131196215436c850b11a918ee52588e1056a2374356863b11aa1b54536c5fd11b5296e2d686308c77292c47086ad0d5e0fdc31d4a4f84da09d413b80ad155d292e15a88dd0d82232a065c0cb00d929162e483f90c4d02d605a89d38006070c02349d18d7223824e5c149029609ba429c1f304690ad6327864911be271c32782b511aa192442988de9383102c20688d10a22234a4dec48700f5221e2418448856b193c2ef82b511a11a5e0a585630ac21a4e1f9858a8407000c1da83af020e043402a820300dd18ee286861510a90ad6327864911be221c4e882b507ee21544e0861511c10ad632782b5119a221c32488df13a2193c32488df1382238428586ad10aa086c46586d111b616a44de42b5910e13a4326864f119e102c219864911be192c46b838908ae0d144e589d31462236415a8a4506c20fcc1c1843706661dfc4fa874f0d26108c31d864309661a5c25d88d30b8e140c25781cb10aa03e416081dd11912916327864911be15842b4859511b61adc470850b0a1a162c35642b58c9e19a415a88e094630d1422b840b0a7629e4349877e93a7115c274840b0bde274c46c853b1659274e1fb89d310aa143447086b70bf6236a4e9c6070c32236c35b88e093a314344e349cb910e193c32488df0c96235c2b8858111b2236c4e58603138d272e327864b11ae160446d857111b2162445487c30ad61934467834508ae13a4205864911be28ac2b088c706c20fcc338843710aa1dfc28189f511a612ec21148878c9e192446f8887138f23844e0c6bb119526fe1d989b7876a0e0a2abc34508ae19a4205853b06d615c4349877f0f4229e435285568d271e544fa85490d26108a4d4c34506d615c43b948ab8816115c2bb439d8b520e72443c64f0c92237c503888391b61b44465439d89220e7243fc8c9047e231a43dc279151921de4868909115a242c42c88e3104a0832419c833115521ce25884a90246043a437c44910c6112a433c90d0b962422049c093021d218e00186af109e1aaa429c6d311951fe62b8856d126d1bee001800b0bcd12de25b894309762582183ca67096212a409183d709cd057e0cf826c82bb05740af8125008a03ca0d9c00303ba0c1a0a8c64903662624045886302a2273a0d7c2a705a205ac0d741518c9225dc32589810a76193c46f864d129a19cc37d86f50ff2249c43382f305aa244418788510c121aac27485190a2a0fbc4ae896b02a212d445286eb127607d42d489d9046a2c5a3ffc40b08aa1c2c323836f06da1d2c4df47f98ce6192c32489810a7625dc37d86f50c9e237c326894d140e17f40a587ff10a22b943fc89268fff13a4327864911be19344a6864b130220fc28a83ef12ba25ac2df84b50b921bac3ff47f99222281c0a584e90bfa08dc29d8279062e01dc11085c10b921e9c46185ab15c22bac3fc89d912ba2294288809f12d60944206868f14251bee17986490c9e237c326894d062a0c4c1868851124e244430482d510a608e4355895d0a2a0fbc205896b0d1e191c3a986fa90c719240d9897710c6263a435c3131799219e188892705aa2442431c6490db6249a42bc455081615b41b5834507f62dd453c47ff92761fe611b87f9114a27643ff88c28e831464294c3770891054613c8455046e02dc04f815117be1d0406f41b38c922624045885703661aac11485290c262142294c1b30d5617bc17986490bbe257432788df0c9a253432589810ce60c540a3813d0622249c37a891115a209e416a8529114a027c430c9d117bd14a6205853b092a14cc29b84b30a5224ec1b584570ae20d142ab8abf153914a629d84050a52263c46189d310bb284c0fc41b38c9a19244a685df12ba102c32589810a762204407864f11be19cc274850b02961404428896b040e0c4c18789270dea244456882790d1e06cc16a86470f1602dc05d80b90e7e1dfc45281f914ae230c0bb89d9006624ec22b843690af192435686af0a16143430a885180060034007800b0fb91a061d183a507a20d722efc8511421022e324808b022a177c4ae89890cde23e4340892710a621444bb48538a3219243558609106f1b6c4c745df906e177c41fc519142d177e41b808b107e24840458837107e177c428c0030906141c22586ab0892213e0a389d4907f1a04337883f0f7e08a447286d317d223ba41fc1470a36239422584830da623ba340c003062a0c4c2c5800d001e002c1d685e70d0209c241bc003011604544ab866f11d60c541898837001a003c005881c906f184c045811512321aac28586d312a51bee15e81cb0b8d022e04586338d5e0fdc356408b81161bec319482192aa24644ac88b505c6172c14687a6902f089c2714811819e112a37dc66f0c9a192c324864f0d5a1abc408895511d624fc4ae88d10df6089c41084e3029209bc15382a9116a205c44b44e38006138a410c5cb0bfa256237dc003102219bc47586af0d5a09b413a82a902921bec30a800a90231abc356866f0c2a204240bc57314d92046001851b164a003400587bf007200dc13a46338116255c35686af0a3618540aa408b8d5a19b4319808b0d5e20444c2860b02aa143440ac9710da62482408c66d0b6a022a120c639048108362e5820c81cb0a4c07240e388ca) (q (ReplayFast.packedGroup 6 0x260a089c271019a1f3a042c08501e3194c3de40858cbe19844c58085118a068c331895f0132037c3e780cd012a29bc0a189290dae26442cc87c3148e002a06fc65f129e037c4c186510f79037e32f86611316198c4af81a30b3e24f433c867702e2238431c8637068a03c405680c9114e027c213877b0e2e1cfc06f8251064a24a2078c65f0cc2262c33c867702e2238431c863714162bc415288a71252027c36b842713221dec2cc873f152228ac12884df05aa244a04cc65f0cc2262c0d1866312be0dfc2b385990e41021633c86770cea05c432f88e10cc2262c331895f036203c405680c9019e03344538047013206240d581a909c617943e781131306195c4a7809f010a0cd41f886510ac2265c2c881618d922642042c637066e0d34213893d0ef600f404241138c6a05f408987950a9a0cdc1d841138e261ca40db81b5007a24f4089894f013e037c193892882272b1423d83e91075026632f866312be03c406488a7019a19844c580cf015a19e433b8675109a05c447088130c6e044c4c88adb0ad2158c5aa836107020dfc2c8893d0df61f3c4c1803d040e05840be8029129e14b404c85ed0e521d9c0db838f032e0cec39145ed8c7218d43ca87370a96093c3298695132d14b631c8b608227197c331895f01e2032445386611316033c33c867702e2238431b86c9132e194c4a7809f0ca2260c4fe893d06f62bf2078c1b10cbe19844c5866312be05c4339811301e224a415c86d904e225e40d581a90bda28343e740f18cbe19844c5866312be28cc02489290f7a1b5c36c899112f21214225844d01e21414284837f02b214b43e7809115e200345b2865d843618b2089c1b10cbe19844c5866312be004404a8b6f1466012449486d912f2121432e844b089a03c40a28b6302b206ac089830914dd2dbe00881b10cbe19844c5866312be05c45b74b758ca2260a5b7c67312520ae436c826f04e225e40a181ab0bda2d22573cae712512dae0a583f704522da6005800f0f9d2d961fb814b04520032587c6fb04e105c60b88b0e95fb2bf42b44b0f8caa1ef257ec6110c1e1bea56dc6050c0e1bea390c9290dae26420ffc62f0c4e07fc11a426b8e421b9a0b8c171155605c418a86630d5e143458541718cc2198c56d831315fa09ac4ab881d0c2e05c2135cafd15b609ac5874b6386fe0e04005803a963306a4006861716312c3e2838b0f08a12d46093815a961f141c4ea86aa95fb198457e8adb062609ac3318aae903b003c005800d10392abe5858b0f0d5614645578ba916431b641344b0f93aa185c3018b0f1752002c0068c1096172c8448c4adb84d61984331827516162b6c5a84b0b961628444ab4b538d9a2622585c1ab09c6185c5854b4983561794228426b8cc209ac5a48b5192e21b2c32a898896932d24066850716a21aac30586090bcd2d46330826b130a198459cc6d7124109ae5a48b2504d615a41c08447167109ae5a480cd04d606ac5cf85e69693198c48c865516831b344ae4b398df60c4c35943e787ce0e0a592c6170c321bea590c6d912a52c4636b8958961f2abc2284afd92421b644b84ae78db225e256dc1ab09c6185c356462b8c0208c43154ad78ade09fc33d4acf95ca1ab430486fa894312ec2504acd895612a408383af00a92b1e15482a7008d2b0e23e84488e0b0bac382429b8cc21994479428b85162244142888c85170a6c14588e4957f14e45d7852e9573072c2e04ab783f214ec5094ab592ba1b3448c41db83b60032559c6190d592ac617682eb00a91f9e2ff86010015000e00187e6800b000c00245ed800617b22f3c0030bcd179600185e48aff000c2bf44dd800613721f0c00307c10036001800c8017000c005400f8006003a557c00316490cae001832a89bf000c26f431f80060c7a08ec00302390246001809080c7000c03140478006011a021c0030085275600189d480ab000c02a46f18de22604324897e8de31944325899283e315bc0bf89db03e2093a2b2c00309c6002c007800d0076159226ac2a50de1134600184d509a20152552c46315ad065e3308665032d079e001800f03cd2a8e00185150a2e2a8a54fc6ad102e09d254dc8ef031e25c21e9c5330a6e0f4c2044a998006003c5b2484f800609c42b3884f0ac51cb60918092863b0c7436486cb12e50c764ba86cf13190ba636486cd124507ae0a58b10829b09ec0c7866f0ae614ec0be854d0f261e744ef89b50e5a1cfc044855b04be098c0a681b5049e094c1f1813503d60c7408c806505d12a565ba843a848318fc1204a8f951e265c343896c951f1a14345896a951b263c3428990951717142df822303c12a16001800d0016003c3d64a818442078253dc90d0d1e259a53bc7bd132529d647e86c1121d29ce0c7857d0ab527a61f68333076d167e2cf89e894df033413a46b38c321aca049c141012529b611482210b81292e0a588d2938311bc2c283450719234e0a184aa8c77041c16741338e5e1bf2046c4a1093a04cc0464437856a237421b88df0d9a232a21bca4b11c210dc3558a6d056a270446e44378c76194446b8a4b11c20ad446e86a914de231c33288d3086e236c4e0c6d71195234e15a88dd0ad615bc34b88d8886f0ad446e8a4b11c218ec53788c70ca6233c4e0814b09d2194446b88cb13361b6446a8bf50a02141c42a858b11a6) (ReplayFast.packedGroup 6 0x1bb234ac14b03aa16a4330814b0a2a1a5418b471f94be00543f1800e83ab075458d800c869f07cc218834e8ddb21440058bd117511aa616e82d711950d3e5338a5f00260d3a34ac315062621440058ba90d96079a32ec2290cb910be1aa83e992ee1b1c49343558d761ae448e434f8962048c0a1810e83e7154c1aa8653085e0d5452581f307d229b45858695069e0d2c3e787dd185619821a7cb7b069d10be1aa8a4b07d229b435485150a0209a44d2865317521026369885087d30d5452581f30d2a00944e484a900de01c45bd865310a20fa43e786b7002e16a441543e98d2a07cc4e4802500de01c4525865310a20e641cb8acd03ae17042fe852f0b490d560f98a67069f171416484ae83e70fa432883e90dda0d3c34a8353149629b41aa84090fc6002c3ee842f0dda292c1f48a6d0d2a0d3c1a9835508121f8c00586a90a0217041e88ba903c207cc3168bd0881329b425584a90e3e043c1d9805d023e2a0432985c10fba10243e786b50fa6168456044098e3e12a41d985fd0812005c29a86cf17511bb61f48a6d0d2a1bb40a587e3001e002c1ab85a70b46005c3e2865110a11f160a5800b0d92079a376c3e914da1a5401283570b4e168c469871f0ca21bb238fcb1d00151bb637687dc86af2bcc58c83568ddb1f143e943e98d2a1c7c3298a6d0d2a1c7c52583e90c9a1bb425483b30016214409a882b8d6a079a376ca6d0d2a1c7c52583e9085f193433043e994da1a5438f8a4b05e626cc2c58a85001e002c37d88510d1200ec4f8872b02aa196c326842f086e079c00c83e905ba1bb4280882a8ddb15ac43984ab16f603e40878397057e047c3a885310dda117c4f5482b8d962ea238fca670e3e1d8441587e3095120ae533882b095d2c660308a8a9617002c1f7880295fb1144224848b01a11ef604287bd1329198633084ff026a003c0058c1710a12bd6231845912552abe557894e82c305844cb89930d7a263a579c3cb06620d5a56dc90f11ba08e415f4ac58bda1dac5d94aaf927a115c4af4a9b932e199c4c44a7780ee0c5a3b9c36b0ee529be287800f14d7002c1d64a5186fa00ea2d2c5a5080f248c369897287a30e5c1e884069473002c00b4a3388d2254a4d0c9a111ee09e449249a193362682415c00f001620ac1ae4a0b810a261c333899482c3058450589949457263c49386db12ed28863a98646941b17dc4cb898f0d8625da505c6b7131927461cb83d106bd20ee4cb898f0d8a249a404c91f05c6235a391c72311f619bc4c546958d2a292c536800c82c31ad40b047c388820e0a3dec0850cd623da0ecc1d902d91ede187831100191dae35b85ec8ec7210c34689108ec308a42df47238cce19ac479434d869a253a38fc14b028612b2389c3150626003234ac3b30b7e2d94254466387de1c7a330c6610cc519e64e888d4824b08e451c40a981e603d409280a88c430214310895a8cef252420589588ceb2a6c45c46659206102c4804621810a19b44c345e38bc625122f2c5e50c42257a330c6650cc2264a332c6b50d7e25da192c32514ed198e4ca89970d9625e2330c6b912e9197e4c088491102262446188f911be053611b814c8caf265c4ae84f112ed18e64c2836b126d18863338af28bef17dc4c886b912e517de35b86cf12f117b64c885e78d76248a2f2c66d15e5178e260896e8b4b1b44367891c8b3f167c2d2889508c2250a2d2c45508b6226a2cfc953127e11b444b452d8a5a19c433789568a5b23ac33688f2863b0c744c789930daa25da26fc4c1123911ee04288f70ce2256a227c6530aa60d721f4c27704fe09c43df43e38062097a1d8c989097625921b8c36b08160e343b587ae836f05f414681b6869b11ac22c897909fa257a19dc085052e288210ac5090a0a04d60068b688227063c3e084d701120f8c3dc89b50c7e17dc131825f042a0dc409a8762810b02143328112866b17fc30086fa864f18b4313821703e6169411a43258f6e249435d899485372a74211840d12a106a62028a508227044c0d488f48357087c2e341a98dae23920cbc0fb0ec1044e332808511ca197c332808511f60a6c57a86d911de141c50140858cc602140cb81130352185c30c8603103a256418a86d50d5e14344a941a98d5a1aac18983151616142c40e4113810a198c0cb81130a32146c0d480cd00160c4c54f41a98226146428d85070c1a1ab418985e7155d044e51486af0d5604b418983150c062c640058112832f065c330866312ae02140d5897114220c4c49081a90dae2612139c0c9090a113c50886ab062a27520d5c6610db224820d4c6af139a0c540aa4197810a198433189570a32146c435815482e3182c356412d86260c54007412b861a1aba089c05904d103c618a80c504e5009e301802681bf027c47e8809124d02ae1bf803a8133205c2b340858cbe1c843de865f01e2253c04280970cf219dc0b888e10cc2262c331895f0c7218dc04c84b3025a109405480ab0ef6033439f82530ca2260c0be88c5054a282a04cc65f01e2253c04280970cf219dc33a817111c219844c5866312be18e404c88c5032e1a7c169812b04a202ac39d8a33138624f41828b748133197c07880850cc2262c331895f02e2068c2cc809901be1f3c0898a6f054a02ac494812502561b6434f89790ac62dac31041978c7218d42e485e314d6))) (q (ReplayFast.packedGroup 6 0xc744ca44e79256130449844d98a2a2732269c93b06d62572268c6510649132618583090019105e20b81df02da0ecc2e082270c350e6e08689c9176a0b3425884d106b604bc1e684e6800b2ed400282cc873314d41cd853283cf002c0f3437d801a003c005881d08c61f1a1afca6d16110d6e265882a840329b40d941d580f611420d9c6010365074e00786fb150507461d985ff0b7d058622b8b2c82830804178410f896204340e981cf00760df40314013802607440ea85f300260d7c0b083d715121324269814080c7003c08584b0802707440ea86af021e0d7c0e886d502c20f5c2a9835d133e299c25884d90026018c1ad435f83a207543578161021e0c1e266844e80c71b542a98a6702c2043c5408062821f05841eb86d50aa60d740e88307099e299c258801306be0e644e88ae7021e04e429b4ae782c20f5c36a855303a20c1c267805514ce2a0256cc84b09592b2e04289870cde23da51dc8b3031e23a236ac1d103aa1abc36a435b821e01d41ad46d582c21324269842e894714ec51d41d182c20f5c0e886d509462a262c9859b06bd128e0b083d70daa075425185150a2e1ab45658a8906b92b2e32581d09513185400744a383a205841eb86d5133e128c3248a0c933f16842d4835e8dab19340e844a389462b2a331c8ff116224d44738ae912290d6636a892283a307440b084a30cc60d644cf800f0a2e113a0e8c16103aa074425282d10aa6075c2688a5e933f13fc281800e900725bc367897c8fb324ec4a688c3130225dc07288a48fa723bc26088e8885f10bc3e7c99712f21eae36989288e431aec48f89171232248451889148d97115c22d8892866324cc4a28471113907ce2ab891482c3058419881f28d7f23a4544889485930b2448446bd8cc2265435ac98d0d8a2492330c6bd0e41113e1e88995124a1b1c4ba43d195ce1b0435f891c87970b8c4d542db816e0b6a18ec8f705fa2492163c40b14f10a264cf8285051222ba0f9cb6d0f560d64007416183aa058432482c709521abc1e581f30f890b1e0b08649058d076646d897312b225240ec88f5179e2282163c1d503a22dac1638b0d16161ab43ec87dd0bfa2f42163c161058e16842d48b6e858f07540e88b6b058e200c13542c78aa605843268a6682c307440ea83d10cc2058422782e882c3058432882c682c30584280831c8cc31a7c5a7816087a307541e8844f15b20c921e8c1d503a219841e882c7858e299c32983250a0227c21e8c65107a20c92330cb050d3e19844e487d30fba1ad456c87ce8cc32c145ba880316da1f4c3ee806f0d96198428087d896eb129c1664b6b882e129c56442c7858e12ba1e8c7ab0bfa14041e883269617145c086805b16152d9608582d0889f12a41e5844e96372c6c4614b4f961a0c720eccb4f1291069600681a503b20032565c4ff06b716fc1ac861a858f0b1c2e241418b2a2832069c14101a509ae037807100da2d920e8c1d10c9a07442a9835b0b3616a45338a5f04d60d643d58aca84d72dac1354b6f8c9a0d6a5b5c64903a109ae0e8864d04d521de43b88c896d3241c36988fc965f25ec45e892103f22362135c1d503a209ac1ad85a9165d2d8620584550f312cbe5868a2a8fdb22cc48b88cf0b961fb2135c1d103aa169c35785170a2a09aa515c5a5145528ce597892d146624fa5a7c98f098225ca0e8c55303a12d364fa8a9c95d3063c57449f9931225744c7897713f224ea3f3c6a90fce232258ccb611736119c49644ad969a244a0a0c149028212b2579cb4f129d0c9e19385c08f570ecc3d541db83b605b2545c8e1052224a24d9c95701aa227a376c937114223d431c8aee85830b044ad894b08b6228a160c6ed127e119c44a41cd8582073415f47e785c623f21abc8e714f223ca135caf306ae0d64006418184d60602298c92305ea23d21d0c23f11ed0e5e3aa8b07074107460e88b19072e2db43298a66872f07443298b1906ba299c02f8061095e043c0088a8a83a31f9c5b481d102c10d662df82230b89074634a850113660d6425484ab07320e5c1d785310272047c4d281d100a92da63f3831c96cb002c428800d17ca04d2423c95d129a237c50a88a483a318540e885c0886310c452f47e796ca2c64329835d14ce017c25484af16da16fc3f3884695a323f417e88e28213040c0848ad100a92d9619285fd03aa1ab25a1c83304c20bd448f88af104e232a568cb4300d921fe568887e96c3225c231889296ab0e641cb852e86b32dec1ac83d709512c7648882f7124d2c6e0be88de9633134c52f49a58016043a34ac4c914bd0b2617a891e83e716842d4835883ab07540f983310b8a29b44d282c90962052c34a4ac18dae249a540c1d70b8927c64d6897713261b6449348d392ba237c47c85e1114907ce0f9843111a526b64d689250da625d24d6c6cb0d9a2472469c1f30aa6297a439ca6d03ae17042e283b30c3507562a981d490771b2c42846c390761b0c4d689728d871b0c3638922907725e44c886db12511af636086bd124520ae26780548f8b2b1441d471f920602dc44746ed88e6116444b434f92ea263436d892485d30d3c174898d0da224921a7c92713261b5c4c741d583e60d3c0a584a30ec207544d2869587ee003a0eac1f3069e128c3b0814b0e3e13440ea84d309920f5c1ac8695141a134c264814b0a2a) (q (ReplayFast.packedGroup 6 0x2d7408f8a3b010615ac24d8b611456149458686ab025a16bc3cf861309b91e7e54c87138fda1c4c3cf822f8b9614ec34488210cda102c3688883115e08e411747138a7624344ac8677117e236c49186890cda08e442e412d8bde2d3c18a83131712184c0968713171b002c3d94b898bde2dac5c48b7c935319b44d44b898bde27e4336861310392df629d890d12b219dc49b88db0d1219b4251823916b12dae277894896c3047c1ca86af10d620fc18a81d29043234411c88208fdb25243f6890096bb020c3e2422f971e08ba2f8c98f0be2265a5a7c80f1102263c4c0894d1276046c4ae49a5934a229251cc94f12be1de44534307831e0c1a510c00d1471131e35786ab098e20fc11481d2872b121c1ca886308911dce1a2893c8237102c336834508ae128c3b987a10b9e173408d49f993f21b4448a49f98b960d143b988578da2246231cc52d121a256433b89370c72228447a868915de28843bf47d9921a1e7e36888fc89df1b4448b43fb8fb2244a150c97712ba1154205866d0a76263c4408849101e24ec1a2836b07f6215c4fc879f09de13cc3b387650f2a277c4ee8549094607bc150470d80161c323ecc6b71219020e04189890e5b281c072c98b0d762482041c11f0c9a047c2d08a070106260c29d89971086244c2d4893d0b5623142b5894f01ca2cb42f28af30c9e2dac47040e5823e16845038083130616a449e894f068a14ec4cb89130b5623142b58979098228ec470823905ba05f407289ab16c2229c13d895f16ba23ea041c11f0c9a047c2d08083130214ec2d4893b1222281c3b186670b5615ac4a6872d165a2574205864f169d1cb64a6811f0b4226042d4893b1222281c3b185ab0ad628ec46f8b4f0472102c3ec895d09161cb25a7c8df163608e45a74a3b8c9e047a041c11f0c9a047c2d085a901062cb435d81f3923e245c0f98918837306e435fc53b0cce0dac2ab88b311d228ec44a823f14e60a1c2de86be860f2bbc05b8287060e1e1a5bdc8b512322344146823913552dde35d891696eb08fc5f04b6f8f0a1eba0dcc8b5127e23ac44b834508e206e25b5c23902fa2d3e381879313b92cfe22b84651129020e08f8a070b5616a459f853b0d7222e44988943120e155c4a9864f0e5a19e4041848b05ba26ac149889a8e5b1cb42254b3f823e168435c896e837300f418182870371046e4fa8a9d0236109a596c483143e1cb6224807b0e5916c63698914823f004c5968a071616047c32885b09617281c1a78a0706b32c2c1ac4b2d85d2281c0094b2b920e1b6447e4b0b8dae1b644b9435986b2247208dc11b00a11cb6254872d09610e4e0508392961302e404e8bb6960b1d4415f4ae78c422cfc4ad4acf922e232c55e889094ef248c47a8ae9117d0e6603a8a76823f13341cc86ab0c26185408f84aa955b0bd45ef4a9f8a7624824e4c3c313911376357822909b92a664be86d1123d2a2609e814701e9293e005800d17ae1eca510c677105623d24d2c94d12ba2ee446f485f930e2b2c42f413986220e6c036411f8272047c4d249db827a0c5a1fec68907f912962528bb490cb176453641d1823a074242fcae911ed20ae11f878a80fb21d403e885e8f1f0c345678a9e8e1b003400787b28d6b1ad4499455b8ab6097438146b592f6251416389548c47242c48188ff0cca29e22f5c3130d59137618a8850898f14440a3814309620e540ea44a7861e137403743858a221aaa009c013070a126633089948727027407b43858026198435a434d8a76276c07b854885d7191455e41278d1a2caa028c0510f1e131a009c3250ca60bac4c580130b5a24f44ca856b1416049c192844f069a253c274865509fa2a2c4af867b155a0b1a009c2eb141613444ca8127064a113c4628983131615ac32a88e1052a0e1433d87bb002624a21c2c6530699004e27f8503026a195447084cd0f2a1cdc11781f90b92244c009869e85d70bac505898709a225fc1928127070a0b4c29d844f124a195427e84ff0a0623744ad81e70026243c34682f70472088e2ec86010ca617044a581cb0816288415e4013899a2ac434d8403002619741ee84a705a2088c10b862c824f0c9422784cd0ca6049a1c2c3250e1a113a166c2210599048611c87028127048404943078e9609920e7c1cf0595024e049845085d70bac329832485d7113c175850309fe13f419284e9060e13443608a0b123e245c490891904d21164205853b0caa1b04465856b0bb220ac300869f14da170453a81f70cfe1a3411c8a4f0f1623943dd8ad685d7113c1928307024f049c1c985d900aa219434f41278bd61a7c175805d0956024c0fb8025024e07442e083850c46180422885350a5e26940ab849890cb048425546f9801e2ea220ec7950e6e10743c54307860e0c9201fc6f9007d20ae2ec839307232ac434f4083920e08e446a407d810601f4432836b072101ae1a1864100d5092e12584268727100c415403f807e0e4a541c107096127460058a98933f0b341658107133d20ae2ed8013105527261e38548933f075c02a482b8bb60ebc26583dc824f176426684050d3e0e642978127092612ac09c815a8edf0d1c2e885488dd304e408f815a8dab1014240852e8c3703341b9803a8aa7030401b439588a20e5422543bd8dd21dbc1de43fd85ba08e415e43bd871e0e441de83fc863b) (ReplayFast.packedGroup 6 0xc9a1fdc5711461047e11b83fa8023004408f49eb8a2629ba251c5710945128620684a0938f18341c2829d14521aac28d89c693b7183435585010a161ab40a589c78b1615a43aa82210b8e29b41e789e887c719b413080bb01720f8a03cc57300f11ffe33887fe822719bc089411b8b02046a4dec67116111f9604287e486cf0a4c1b345bb8cde2b5a101c5bb0405015e33880569367003c52744a38cda128a4d4c66f157500a62388028867711dc19d44a18d0e12824d0c66f14e523260428aa490f708dc43d42c788ae0b1a253c615094d21de3378ae8824b1a2409248618ade27aa139c50704e50e76202839c8cf7021433d485d85762b6242bc5010d55212e12289a0908f19cc58c476b8d421daa3e1c3f30f85085628382148007081400148078d1a281c4ca47638ec6014c1a747ed8db626323b1c053140e113a396c2f30d5d1c4e2ea834c8d7f112c4de84508d2b26cc4794665927e245c44a837111d1186e243844b0c36112231cca3911c1014e324864b00a5014642383c300a10fee04f827d10c104b647d812d114d0f2e24a81b8860f1254157868283730ac434140e591060a0c44540e392861b4c48b405390ba014c07284830896020c3e28b2d016b1014071868280a7014c4a6891110ba020c0dc89970ec61f144ae8981131202d449d81a9047208be32788de8353115c205866d0a76291205ac4910d0606a405a41b980a60542072c4830896218c443405381ca217402985df0f8904b611f82dd04fa2f02072c05315320394029885d010604b4485886707f6240c47e8b0d0d5617bc11489a911fe124418389db0d0614cc13b864f056a12cc43b887f05c61de4158888e825b014c1ef81b900a608bc3fc80530f8a193c42e852509362c3409686aa845f14b40dc80e500a6217404183cb092a08ba1e5c52d0a761a2431c86b70ada1fb453b41b980a60f7c42e8491060e14b40dc885d092203940298083045f1a0c15882af045e10420dcc05303720f7a1b8c23f05062ab20dcc85d092206e4183c05301061a0c32782a70e2506e602981b910ae25620dcc1b904ee14b429d80e500a6193c20586890d5221fc3818735056a094404f88910da222820dcc85d0922020c34140e596d6014e072885d0106014c241844b165a1014071c1a90a6e14bc094813b02b5014e42e80e513f2020c07182a3054e0aa402989091206199446488ad111e116c014837080a703940718ac705520a9c151885d13f21aa40dc897b12ae236445e889f0816116c11c802900a624d419b8491100d06e618380e501c60a8c154885d13f209dc04181b9056a281c2f280b5147506e629d80e501c60a8c35482a710ba27e429281b916f629820dcc0e501c6217424882a3055227e413b866d140e28ec4e340e390ba03944fc8277010606e448589090cca23f4471853b01c6125415782b10352232443f88ad079623fa071c8fd1206242c041888f01c60dc647f84910169038e22d834506d6038c57788ad0efe0ab44fa8a15119106e639681b9060f247c35d8a07130506e642e80e503720c1c48c8a070d76257a183c53b0d1214b44fc808308160c1c15782b110fe1e2c3a187a10352198c22b8370835310140d4852f01da2f2c1d2832f0d290c1e29d86890a5a09dc0418a53016a1b2c5a78a7710960c1c43f823f055a1afc47340b5880a14dc297812906b6056c03a80b50bba18c2529c689161a1aac305864f056a0c5c354887f027a14cc29b84b3080a1de43658b4e837314ec344852d10ba03944fc8083092212540dc8919140e1aec53b41b988a612443448495169e14ec13b8525140e29dc425830710fe0ab40dc4307881614ec3c587430f422f7c1b888e681cb039447e8a07050f1aec4894029852600a20dcc3070d1214ec5298a77037224ac530889311ce22c4205823f060602dc1438bc6860f251453188f1113a24cc4c188bb08160c0c1b58306969f223411f8b4e81cb039442e4a7795e624f44af88a711f60dac5ba49f9922e1aec503894e81cb020c341849509061244229864f056a281c2f28a7713f2039253bc91f0d76260a4fcc2390d1214ec4fc8a3b169e0a3c48c8a7712292d3e29d8893112e29de2058a4596b20dc251dc2390d5228ec48c88911832245251dc53b04721a2451d809f04a21cd438186bb15e528ee35d88a693f32ddc4a7488384f209f4448485d904228aa0eac23f178a2ba20e9c48703a6050c0a381d509612086503842e86e3102c29d870113860d142b884a306e215242f78a448f932454448809f085516d629d8345098d13be2be88ba89bb250c35c894e882322fc486898512fa236c4918a0914ed047e06684108107047c3248082898f2e5421142a191c224f44628af317b5020e150898901060f7e2da89848543047c32582a0872b1bec00580a885430a84326811e8543047c5ae82a1072a131a150ca3b09ba21fc041811f0a5a0a842d784ef1222260446188f911be09ec0c7892714120f7a277ca99023e16bc38942a196ba020c2b5849b09de203c440898f1302253449d895d0542149454b811a89df020c26e852d147621fc5ae811f09de2514484893311e2235c4aa82dd123e09e45158b0d07321aac30a8317027a0f4c24a889d016e1f223cfc6d312dd13be26e852d16ba28ec041856b0f3e13bc3f6ca9713f11e7e54b8b7c89bb))))) (q (q (q (ReplayFast.packedGroup 6 0x7ca0a0c2030599000e26580050736041c4cf8003040a050420b826a899701842658acc870b19243e24335866a04742e142e182020e1418d41c38b5227640e180570c0218ba16fc94f12be24a447d88e1114e0b8c08f405192ba253440789971102249c47c88df114a29542f0845b05c20b7c3a189f500a2269252ac92705fa2aea069c50301a525d648c88e51122102c17d46db82d225d40a044ef94aa24cc277897a8d97262c4a7893d1252260c47d88e1118a0b8c537823716ad1a1627f8503158d07ce3be89d10e1a20743b186db10aa102c01441a98d7607cc4904125940a2aec09286cb08162a5434286bb124224540d4891e958f09a442886bb02692a5611b888b119a236446b80b706d60d142b88a94957725744a688df023e2292502c8f913d71aec4724385843618ba02bc26910a2207436d81350f7e1df402b885485a313343e241df854e28142c5826e83a71cd421f41c1846e070209cc35b1599000e1da802506b6000c540406380c6042c1cd8ac900d9018e039807500c5034e0858073061606bc1688bb5073603141ad81df01a5020e04186a90a22014c288864910de04e41c286af061e0c344ea89eb03a504e603a813893d70fc44f54aad89c62c3a552c2270b8d2a8e01d803708a127de06482a913ee2cca543c231033e072243bc907123a23bc43b88b89507244449388c310ee23e23e4c989130214ec3e444098812265a166c2cd059d1026204813494a30c240d944758c62189c10e8234888725344c0893b068a197a0afc487054e110c23a815f0a52033c37d49eb95fa12c23e4c57113b91afe3e4891e88eb110c1538a0508a21afc137819b09620c2c2c5810d14a1110e153815f13d60a9c0af844288db11d4495846d112511d62348475112929de48f88f110ee22ea539c2a71601110e28785130886138c50249eb8a1e144c00689ea82bf0c240af4a6f84f20a044544a6184f22a1a178c44900f612a2102c20505e127de2c582708def00dc01c82708b1f102c2c7417989c61bec4fb87be805b1bdc37e802d02f206ea521c691085d25d608382d0894f0c4435740838c92020c5154139862204e202dc4a7021a016a09cc10b159204e23f6c30f0f6e0c440078b8c827301cc28b806302711e9e187831104d1018e1da8062894f18540ee84a7076a171a0d7c26f035e09d2310c393049d020e3248083085d07461d98a8303a1136636386f8881324a447d8279046e0b8c4c1898b118a1e9c2e4820083bf0ed40ef806c81071924339808315ca1364503851708111346344868d132d020e268808311ba188432a89928c4326b4268c08305690c9e44e88f101ab0354521837084470c4c0b8408381f2020c19385010a0613fc0f3890f12b6261c31082230a7613444bf4223932a249417b82d50d1a08e419286c504462632193c0f912ea2494041844f0da6264c3f684df154503e604180f9064e19242808a611316248435d898894c3140429d8a310c96260435d891e864f020c07c8501064e262c49086bb0c9226220dcc5ab03710c9e04180f90a020c9c529c9130c92293e47e86bb12210c9e32483268fd312445dd4327810603e428084ff0a0613a43f4832712be0fee48c86bb12b90c9e2f2840b0f8a0fec5278927132e260434682f7024e1dfc3ea82c70d4e24ec2f78405064d293e5188a458d7628ee325891e9463192c4c143fb8f8a102c11c8a3107f6249c4cb868d024e1c0c3bf8735058e07e449d89d911850fee24a840b04720b7434483fb10ca1c0c39a8a3b0d7624542d487a913b21a0c2e488af04ee1e9a51dc929127a07e44ec88c494631f1420582391462249c4cb88a505aa1a3451cca1314e128c6205823905ba1a241fd87030e6a278435d89151122124404f825104ee2e4a4f0c92914e2229a432c1350d7609a23d4c5a9080a1ea2419c91f14e222723f4c917129e1aec4a640f981f219243f4881513111fa6324853b0c9626043f4896e8fff18bc57586288fd314ec369891e8f8f002c007800d0c961eca3cfc79f123d102613484090df103e607c897112421f1c363898a8f8f24844b886d302a11d4e5dc88a68db7002c007875281f3020c07c85e50a5a19b428a8517103a0c4c0b8895312321b6c4ac47638016003c00687c68ea7003440c40f981f21aa6324842e81f3020c07c81508ceb175c53644df90ca05c207cc0f90b4905b65ad834c81f32da434880f9085d049635d891881f309143548689047213a42fe85150a2e1ab4179858b01c61d8c20587030c8e1e2c3b887350ea61dfc1fe8125058e072c07c84df100e28c42d4849713b21a0c13b82a90fd2278412885c702de025c1da816d0c961a2420586470e961c0c39a88331686097c056802f012a19d43ac87fe946316c449844df848a1aa411c8a7109be2ee2403c89b0da6224220ac41506da1c2a3b1c9530da62462041c053130e28c4041853b1471020e3b18a3100a62494310895b1296020c4038a398ca225fa403c4cd0d22243c16a85250472261c43e880b0936201c4c686c5132a215c2f786150c26046c0f389391472228c5388735136a0dc456f88f69473124c0ab8532900f133416a82390816201c0d4870312721cd42028a710a5e124c4514a3180a60c94514ca0705d1285624984051629130e05084c3084927e60508424822715cc08943278bae) (q (ReplayFast.packedGroup 6 0x13b44b546db865e2b4a365c9530816250a317caf3020618821f3c5fb0c510e0e1c183e700ee18ba310c62107d624fa256c4ad10ba2b42359cb270e3e0992342c209084e196649d8345130118ee20184748c5f18140ff462187d62bfa258c9270976245a0afc15f14b9102625886050811186e2848a1c8c33120c21745cd816e19c423087da810f173404346118b9616422fac2e30b2117ce1b283690e0d179625b896b12ee12d44a645e188da24c4238889a8bbb2cd4138826f0a1214142c5427f84fe08dc2c287e483a316740e845938cfe2a92290c1490a3b147408185208027040c00943eb881a102c4a840d7802a060c32c8199001a035c1bb868081af00dc06b81830336071a08cc3eb07ee14da047c08f023226e22b2c281031e1c9c4d44517881a25b2067c44b018e033a215c683024b145c153842b024a12b449482ad11c223ec11b894f0562229c48982d514e2047c4af85650c6e1cf44ff8003013e13f45bf893d08e2109c32581a888570ab4470894f054e23ec11b82b1114e027c494827712da10342c989790c92265c54782e3097629c431c87350e7a10ac3e289ff0e06192c2148723066e06a41bd839c8b2724a436985918c92265a2b2c8e111f608dc49488a7129e049448982d514e21cd44da887b015a287c28bc6490f9d10ae32788e1054e23ec11b894f0562229c04f89290c96260c324853b132e262c3d582e3097606844bc8a71042a1cf45bf89ff085624f2280c0f7084d089614782e309761de210ec91908b2245a0d4c94f0ee6260a081c103043a06a411244ff8fb22442112c21d0a02285c112821d0a021aac35786150bfa079c27f82e885070a0c4514225843a140450b821d0a02089451445158d5617f427945118bba20b43144225843a140450382250d5e13fc27986d704d113fe10e84cd149513ce0078a2087371bec271839a89bf0a2c4304225843a140442b82290d5d087608184df00060a7430686ab044a087226fc4df1616145428b84ce89bf27c426f826a872f0e5c4ac44cf83ce2c8437c44cb86660e0a264c785087512c62c88560842321dc4b840cf8016033a0d6c9f50e6e188421140898bea02220b5c16b0359063637386fd0dca063405c82108113064c044418d80ca1b7405c818c894b0b24478449b92720d144bf4443928626bc4b7441789e6304a20ac3830ad110262c980528737215414f89d0817b138c395402f805e02f20d0c59d0341089608180030c2a145c28a8511044a0884069872b0b8e166c4db43978ce223d21c3c2a5008a2a1a1acca7712110cd602287ee823b212c4ce88dc82131eec33d4103866a281c329864d05d1009601284a909560ebc081811d02110d3e2a08414866b1404326865313e10bf60c48a2c85e32d4c49042df8ade0b362bc8932856f20ec37c426b86b20d3a10ec5150a2e1d52102c8631585080e1898ab283eb2cbc48540578b2a015a0d0c611034107460d182a7109e2bea0e1c975122d016e30885c68073000c09280390a2e0c442f940578c06159201cc1250006070c28885150072166c02d81d100ad016e00a800d070618645834057824a070c001851500b6003c271803b0e5500e609281c30a2a000c02b803903a3016c0054057801a1edc30c8056807304940e185150006016c00780388387000c09281c303a20776306875483a30494513800283870c3c35941a993b6000a0c2ca65001905a65798098824b049400183850b2a06940b48a65030a00320b4c003024a0e142ca81a50c9217ec52681690a0610ba0d3c92705fa23e20b4c0d302d215920d2c3f307ee15820c2c10b02962b220b4c61103ba171c51a83b50075057e10e82190ac5051e4be88a1117e00a449b4141929e1d4c4af41258d52000c0928384827308dc5ca41258bf604e4087c1d70bba170207cc05f163d034e029858b13aa158a01cc0390076159a067c00f001a2a8a05ac8d7046e23c204cc94f127a238446288a70052260a031c00d007602641cb40578ac6069c0b58b650ac9014e2b388170ac101461f883ed0ac1000e04180030a02281c002c0030c92020c2808053161a1aac3098311061e1edc3d3800f00160adc4284003810619cc15a800301f213f402940038106014427e84830896192c02b80030b5202d2001c0510106120c27e80570a52112c00286fb00c6192c327864900060404265813910e6061402e82050281000e27e8002800b042c0a3800480c7193c324861b02be033c26481a502d21b6c16540578106014427e888700f612c4085848305e20d6c08784cf08960cd4041805109fa221c03d84b10216120c178835b00ae27540fa40578c9213f4327800280a3193c3248083070a018c27f850301a6014424885a9080a1a0c3f782e103860acc07687e9094a0d6a028c0d30106018c28184ff09d20e1415d864b0c9e0ad4324805109de110c390840880a3034c04180630a0613fc1c2864b0c9e192429285ab03be015c2f2849b036608040ee82f305c2047402882df07f218ec169812516ed034e0418063070a1924528868480c70e1415d864b0c9e192404181d10996034c09c81d70bba2a044dd820114ce0e1c1ce806303be110c0d486ca83bf16ac1e5406383a2015c292849b00c60bcc02881a905bd034e325864f0c92020c52880d3001e1bec271838706ba077c138839d0552) (ReplayFast.packedGroup 6 0x5c0f382910dae13cc25e84b9096608b43ac804b0056138c02c869f05a6009c0aa856f0b761eec3ca873704a207c404e871280b3077409a800d001e002c0818349006a12ec3ee8269002e079c36b85d909e500d6134800f001600340ee813500b205e43d687fd03620e6c16a8019002e079c14886fb09c60a7c20d822d006a1b3426786d70fba13cc0e28215103a2d2c3bc80970efa0a94054852b01dd01660f981dd026a040c1a4840d002e079c134822d001a003c005803b0eb200ac12c828500b21eb418b823f0d9a133c36b87dd142213cc40e865501aa21543be82d516960bbc3d981ad0f7619ec2b58585142a1d8a127c269002e079c007800d00160d8a02cc01703ce09a413281dd026a09a400b81e7001e00340058059020617642fe86ad0b8216fc16183b7079a1a7a0f9c1dd026a005c0f3826909d21b5c28a41c583ba04d4007800d00160064134801703ce0a44501815502060d24206803509c61ff40bc87ad0d561a3c16a81f314e2093c3be816f054a071c31281c484cb1b3442841f3802e079c04287350e0614ec328870c83bb09a400b86c103cd018e32982b680470cec04f802280af10142d683a4802f003c006800b00ae005c03181f30269018e32788550c96003c006800b0032018c40e81030692104c0ee81550cda015c00b822d0eb200ac3d9853b0ada09943d7870313fe1e4c3268151103226cc50d820907262eaa132c1030692077420442438f0a10e20eec24303ba04d2121c00d001e002c02b801703e71adc60f412f84722ada031c00d001e002c02b8017025e120c37c86cf183d015e007800d0016015c1a9836880af19340f987bf103a19c4006800f001600ec01a80630ec60e5428e82690486274414086f906fa125c3be80b70d8e04d40818057069205542e6818f0f0e1d2c396826486fb0034007800b007600d403187630b520e8a121c0630ec619341b4881d048627643be436980c61d8c2d4800d001e002c01d8035073d090e006800f0016193440c803b006a018c3b183950df209a40f987bf0d8e04d4081864f06920df442a40638c9a018a0b2caef046e2dba031c1f30f7e08b4007800d0016012c01588190c961ecc1a280630ad616542d5815500062744337853b069210341ec841f0d0e12ec2bb8799084616d42e881650ee2090c4ef875f140e2684274836906ca0eac24e441f801e00340058c1e87b30034007800b10ca307a031c00d001e002c40c864b0f660d140f987bf045a0f641a4840d00c60554337853b0c9e215411b864910a21a1c25d84c688131a1c0a843d9801a003c005803b149a000a1d6c3d900c211d21cfc48707450df625a84eb179d07ce32681f286a711f41d641f3801a003c005881906fa2ab415386fb09c6278c42a83530efa027c134828f007600d40f9881d073e000c2048395090e147c2244409801a003c0058819069210344e886fb09c6278c42a822d0ec627f43e3439f801a003c005803b09c616542b341f3801a003c005881906fa2ab4153813506a61df413486fb09c6278c42a803b006a10cc20f8409073e07ca20fc135001a003c005881902aa000c1a484f7083e12ec60f441f8cd2027c116800d001e002c01d80350b1e0dac3b1839f89b20e56248839e86fb1bec27189e310aa09a41a9877d051e08b4007800d0016040c02b878f06921eb43fd815086a7003c006800b05521bda157c17d0ac908b6009864d0026114c006800f001600d440c837d103a116c3be822d0c9e0e52116c00d0016003c01a803b08a6004c40c837d103a115437c84570ec60e7c00b845b0efa0d4c13b82a9055e0ac413487bf10aa274411b822d08be169c2cd87b302aa05f40c7853b036a1ca43ca8737083d117e009800d001e002c40c837d103a00d401d845308ae1d8c1d1c64b0d010e7e2d48bbe86fb114c097c00f001a29aa009c00d0016003c009801703ce114c36487dd075a207422c8c208027079c229800d001e002c009881908b211aa009c1e708a60034007800b00761bec009844d025d004e1d181e708a6003c006800b00260df41d6845e86fb114c006800f001600ec01a8461073e0eb41be439f880a0e7a230c453001a003c00584610efa119c235c3ad103911860aa846109b62144366826888c30cdc007800d0016196c42a846106fa168c2d687b313a20a540be820f0f3a1cfc5aa8523003209a412782e30ca61f72230c00d001e002c01d86fb08fd0e8e0f3800d001e002c01d86fb07461d8c1be846f08ee206423f877c8747079c229800d001e002c01d80350df60e9420286f908be11ac4f2881886a7114c006800f001600ec01a856b0746055423081e70ade15e42ba835288c30e8c0aa800d001e002c23080170ada1f1a230c56b08a60034007800b007600d437d87270ec6192c34089e50e4e1d8c229800d001e002c01d80350ad6192c1d181550f6615cc3d883a5080a1be440e89d908c21df2393c3a302aa15c43e343a38ad6018e007800b00c50d4e279870d0ec60e8c1d28353080a206423586f8825f0034007800b007600d41be845f080a165c1d240d7825e1392061c489008a0aac06380c301ae00ea0c2c94f0982265a01bc0c70186061401b4053888e05240294721890e0dec2cd8449034a014c0a4844c8e3f1f5c353470788b603520adc52f0a6e04a40ad44ed932e))) (q (ReplayFast.packedGroup 6 0x8dc11c88f5121a0aa42328374864719344a48273126e11a422b897312b2177c191442d93ea0e5c326800512ce25244c784bb081a09cc49b8423068a1042054c2370b69004606482a90092004432780a886eb26444c7864d129209cc49b8397130a2834325897d0aae25641b1c0c90bb90c8e2f6898e855f263c3438a8d0206259a139c9d9124622fc13988f506ea0d8c325897d072e26142b9853b05e60c8c32786ad11b617bc157436386c622fc1cb898504e623d40c789230182193c46d82e30e2a1d0c39b843f02fa1046325897c84e709cc1b182a908222b14216830d0d5e1ab4286850b102d10462d2836284e722fc486844713221044325897d06c61a2449180c1072e26142d2864f0c9a09cc46d8677025d104606083970c9e192c20844478c92179c4c7439786c617b41cb836283a708dc0be870303a50e5e4ed85a486eb248c4c886bb06c719244c74115810a26344c886670cd219ac4c2895911ea0454055c2a909162cd44d18363106202aa1b1c48b13460e0459a814b13ed0456042898d0c9e0d8c042898d1322030446d8115129219ac47a8667130a18dc0e8814686c70214325898c822b0214326898c815702ac2238af081a7052c06940c1818211dc4c840c181822614336847f12b103060608085131a166c0e88363072d0306042898d0b36040c4b388bf0c92192c32682b506c6263c4be894912b20e5c25d81150182228453489fb177103062cd82a904de03040628b2506e911fe042898d0e422614337835311e911de042898d0cce19a44c2872112b111ae158859d0d0511961868b3281cb039444688c7051e2392230c48b018e2b721b1c3631449117e1bf8560887b0c44005400f88da1e94211800f1139107e452894d083e24ea1e9c13d07a5107e46f88c30052260206fc9171122232c06f891a8833184c30a800a81cb039444188ca881324a4334891887b30a743068ad50296147401387e307e62a4a1eac2390f5d05c65fa804b02e10c861b5832114f10c0e18182ce879f25ec1e7893487a30bd416743cf91b222f4014889e8717258c2068944836f1d1c26b86ef0e861e5429d818f134205f40db838b041d0eae4a0868f07550f364708983122624a4462898b0eda04ba1e4c9551206234448c88b5025e255a1ddc933119a23fc4588915025e24d21d5c945120222cc4a388cf025e245a0aac15511a10e965fa81710446012a1d1c891119600a448b4095812a01b20b8c171073f0cb4357437986f21ab21cdc00b0a3a182c355437d921623fc2bb890086d3244c11c88e083eb145c4a7403590fe1ce401a81f486c7121c2cd837b16e2014e1fb805286770cec3564359892614e2007c00f11290d4e41f886b06932aac005433d82961472196c50b06590cee1fb851c865b1434005432789921eba18dc1e913150bee2ff860100150bbe09e813b04e90bae105833d0dc50b3e11f8bc5164d0b0e2e085c7079e0eda044c66f0111050e16782cb02860c6a0b6c79513ea05b215bc8d512a6226c5dc85b905f50a7e188830f00150a6628d800a852b184c00542698a821062132c37f049f11242828053889a014c2244241908e256c4518465127101c61e789e9048101be0a58a3e80db01b4038806f001509062db8560845b17ec1ea420989760a6a0f9c5db0806189a0f4c325132a12642fd85990bb217042df86270a220f241e8831f0d3e2ac433f89ec83cf068c2cc89ec83c3253c46288a711c2026414982ea83bb027c238817d04f608dc55e89f3060907163038605001505e627b896a82e71a34347895f020625420b3c6870ea21e343e882bf057a127434c8167065a0eec0f4819682c314ec4ed889e82bb242c49088f306e2227a0aac897116a24b449f802912a9044e2028ae081df240c11f88ea80af124c022805681870dcc06140d58d1a1a3c4948103123502f60228b350192135409f815c8033146c28c8018811f28640054063881a13dc0b0405994e20704472404b862a002a01dc91b170622da01ac7450f2214ec1ac402b92aa247c1938908804f0e64319400f868a224a006c8ff125a224c495870711cd002e0ee8135001a003c005803b003202f40aa4019802e079c13480190d8204d200cc02713a2005c0f3857b045a1bec007800d0016040c1a4802b0cf61eec00c8413081a207440c847900c500ae01389d1002e079c14c82688033003c006800b002e079c01a87b30a760214081834900b22144343878b003221543ca802713a21f7c3e689f50af608b43ac804b0056196c40c84bb04121dbc211833f01aa05cc2a3808f0d3103560818349045a003c006800b006a1ecc00b81e70d9213cc3ca802713a215ec29d876f13ea08243ef87890eb2012c015854b0b9217f42df85c107520edc2508061022e0784373824102f101663ca800f001a002c01a87b30a76005c0f381030692009c4e8857b010a08b43ac804b0056194c32a881910aa0a5400c867b02fa10743e0820f13ba1a3c26b833f0f5a05e4089843c806b09a400b81e7001e003400582ee804f09a400b81e704ca003c006800b1842077409a8103069209a400b81e7010a08b4007800d09c6002c206803509761f7436b824f09e6215414880190ca21ecc02c81790f5a1a3c01381550a76269a02cc1dd026a003c006800b02060d2401a84bb0fba093c42a801904d2) (q (ReplayFast.packedGroup 6 0x30c26a86090fd9009e06d8649130223c432780b5123e040c4b1811b11ae00c42ef8b13016e009c4aa84bb0ce2089444e81b9023e165450780d31405047e45d84a5027219244c0880911ae247c4788279016a200441c88710206258c4bd803501e60ce40b3411b8d1e0ec425340db953219cc37840b78206258c1c58413040a2552018c9db0061026e33887f280630ec409c86a1090612343178491092a114c2928031125a24fc44b895702e6023c296864f11a2027c04d864b14c5026e29d834514020f52018c08f0c9600c203ec2d5023d00c624183b102721a84246862f09221254018893312f623c444e836b15de1e1c3a58371123d00c6241852d076204e4350848d0c5e124424a8453020600c4324807d0a7602dc4fa80db013623a447688f9068a082204dc4530906123424a8491006201f429d852d0d4218bc21e809a81b724bc473868f105502de350862f016d01f6350862f020624d44a3889f068a01f405bc77f0137281c27483568063120c1d8848d092212542298103006224d44a3889f068a01f43a1815c80fb251c4fa829b17020c8c32a88d88063040c241849509221234350862f076204e41cf852d08a614943fc853b0a160d5c27480db047e00c43ca878b13de20bc34786ab10d224bc4a085ef023500c61d881390206114c241848d092a1244350862f0a5a0e7c3fc850b01b608fc1ab84e90a760e5c17987430ece1e8403e83e5071a1fd4495892f11261a3c27c80b70f5e0c9c13389ff06da1924018809b0d090e3654b84a281b714ec47488e711da22341a2836b0d1e10ec28687670f420e341c784a301b6187c36f450d8a761e543c584e110fe195447c450b8a76120c296848d0922114c3bf87830f2a1da426b843d11d2239c1a2836b09460e3430f8548887b1e1c3a5877f076204e43508483091a18bc24a8103047e1e2c347889906e2246a1cfc52d14f6261447a839f0a7608fc5b7439f8dda25621bbc8d912ca251c3fd889e833322a445b88b30ff622220c1c989128e089444f40f3831e0f42061cae5073d029621e86ae80270dcc1bb804508a6030c07980f5014a055c0c181990025141e2848810802f2b94571801680bf017c20183d7157d029e05380f28533146414c44ff880a296a0c5c0850826118c0c544f38cde08dc50981c089ab2b94268c32d0d550fb61f983ed0951133e33486e0877f12ec2c742eb8a26143c005403786fe0e0401b4233865a1ac2027c23314b500fe02783c7077e0bac59b803e896b12144d144a18bf627b4288867e867b0cf448844798a0e21ba1ecc5d30dcd014e512837b00a626c21bec8fd0272243c1be891116561b5c53a890d06f2244a1bec139121e0cf636688fc862b271c1ec41398272133a143c3ef067904e647e8649122204e418a8286827304e42ca84a0841b0dec27e84488023122c00841398c9604e2102c507040a11e209cc64d09e624040018905081a242c484853b10b220941be82b50116054425d8139111e276445684d1041a24342d484a0827304e448185df096904e632484d9056a134409c8bb886fb000c482890109aa13fc0a88901081a242443384bb06f913fe27f88fe89ab23fc480890909aa13fe2348457120e177c48144d5800624144808649122212ec26c88ff068a10344858577084617243b88a410ebe281c2fe84e90d5a127431183a90ec21352279c499122513ae0bb84b11749138e20284db8b5a2b82253c4a709b324441398103105d129e26c849912260de4253890c89b319244874379874a17f42ec89cf14da0de418b417b8b02173c0bd8b4489ab146428d8a84862b12d418a88e289a312d4471864914a613fc18ac223065a1abc35583150c122a12267c8fd0c922444368890c896b2da425a44c98c9a0aa4055848b01922ccc001844d166a0fcc0a5851e896b24443248b2b121d12261a28b80817b0a9424480bc84a708f404e8252896318f432086450839023e047886b073d129e36b88fc8943096447e84991226040c482864912221a1c36989070bbe240c57b84130c9e192c32682b510fe1f9c4848901044a223c1e588ad03a614ec4ed890a8933293c3248a7485d7149c2a5854902ee0baa23fc48516690c8629d8320831b19c40c642a1955e0a82008c0ab002110ce337855a86af10cc1ab43218cda0c82011c473004506de2c481b6802b005436d434f8cda0d3a23bc237137911b633786fe882f040c21540cd8ce2105a044c56d011101b6066806c8147028c03640a7814e01b2052c0a500d90436086806c88cb12c448d44478dae252221fc4f901761d3221cc96b12ee13ac4ae442d800a2282121c62112d623e44a688d3114a25743a480b708b613dc12141a7834e265a208c91b081a245a00cc46d0bc2250a00bc019094e005a04bc097015a03ca1abc52d0d2a0d5c21c8a79016e224a047c86b062a023a1d8c39706220c3c04743978d5e1ab41bac61506590c8e1d88946830b06144bc427389a2210c488411589022922002c39704e6193408a848b092a25644b98937000a259c2758949130a12d43758410822b19241cb832301160452191c323072e19340028967129209cc49b8985085a1dfc3d0837512b20b1c03384e91322192c355897d0bde128a1bac64f11b60c8c1cb864d000a259c4a4898f09760abc2068273126e2614325897d0b6a) (ReplayFast.packedGroup 6 0x260c4c885910976172c455412d806a0ac415388a702ca23ea08cc481041903b617d85c08133026442240b58a76255204cc6cd1051020e01389ac80b3101c2e5879e804f1934012c0250c9602d43e6868905ba009c02c8983006a25b44a784bb0d32172c4c8806b8b5610aa02cc0250c961d3c3e689f50d120b743488245001a179434c85c900b201ac2fe86ad05e62ae41fe406b9006172c0354059801a038a013c0250c9602d44fa8083001a038c4fa80b50c96009404182dd001a1cdc11c802709160d4c02c8806804f0b7405a864b13ea00940418691001a17943e686890d32172404c84530e9e091414d84430d9e009c50385fd0d5a0bcc0a583fd0a3a072c1f785c28133003422989f5092e121c3178425013e201a041c45312da253c0fa8119097625e43d28423114e125c0d440258c9602d439b87cd05ba040c01a80ed0b3a193420b894f004a253c01a89830d120b744c885cb0d3217dc0418491092a07444af81a90259009608180350342167404c81e70bf6293447d83ed038204d44538b6d004a125c1da87c281a706940694119891a120c24a894f0976050205ac64d016a000c35d86a10e6e27d416e8691047210bc48b8a3b0d6e248c2ca81330d0609dc1288827013e22bc08c8890826712442418495122a24642448890816b1aec3e6868905ba1a440af841108ca246c48b869914761aec3f88829016a04ca0afca450d76059c49041338ba2174c0af874f0e6e1a2416e8239024e2e9429e8545032e073412a813282cf1aec34482390cce14ec208878a82bf048c43e86cd10b5048e091886d0da6216a091c00d110a1aec42d41198b3a0f2a02ec06100ba139204cc10301320b4436140998206026447d8035096619242d5864d0c9e105c08c8495085d046608188e10c92265c01c891305ba0da401a85ab082e229c13e86190c7103b6326800281331934081803500ef0744001405f9232017c0e14073951e00e4139406b804e25ca01bc2b7128500d6354864d00e626443248997006a24f4462894f00ee03b42ca864b0c9e260c52c82b502fa01ac01b89dd0f3a1cfc0f080ab11f612fc4944037849e291c1328641013200dc2fd89ed03e6287c22583b703560852035c8c500e6264403b80ed056a192c4c1817d0b2a1a0c13b803503522964327894f0c92265c49e8885102621343178aaf02d227f4154809d014223ec494823705c612fc4d5873b0e7a14f429f89c313fe1b9459b806b07b103b64a78649132e00d44c5800312da12ec32780ed146224f4462857d129e14ec15040ed8c9e238400181f50c922a3c4c58077006a23143258983035202640be853b041e1e4c07480eb85520d8a074c8fb0e46059a03bc035092a120c327864b02d101ce2c8861d0185017e27b891a808f0b2c1858309001500d600a800d070900562d4840500be0eb402f864d008e12442d48683080a00543f4852f01da055c0ac8b23072a002c19787a906560d7200ac05f0c9a12442d48683008e0aa418384050c9200343258431002a0cbc0018395151e035c07480ed089a14dc01a8077023207fa02fc5a9080a017c0af85fb03fd017e2d4840509221a0c0238bcb01da14e402f864b073a14dc1f980e901d6193415483070c9200340018a8f13d2035c272805d0246061c01a83730a12025400582e11592164c0ed40358e4613a4310852300e607ac0ff83cd0bde00d202fc06107b611d201ac4ad006a1c7a023c4050b5212440238395074e0cbc02f864b0c9a0d720b3c2370e05047e238811e82c32dcc5a6877e82bb1ab434b86aa823f027c36f411b8be22622041c69109062834241847d096e020c259848b090e16544f685fb149a046c2208445004a2d2208dc64f02361a440c284e70fa61ae426e8679113622e40ee864b0bc5046e25b8083096617dc2ce81a1148e0bac00585fb0049044e2a186730b0e15bc18d40db85d2030e34887c5001a169205ac2450d42102433588e503a222bc05586370e42193405a40c18c9a00e2052c36b122900ee35586ad061e0a62018c32d0149009e4b3842d1786236a006c64b001a0dd4013800d00621abc1148a07052a01d41e94027801a0dd41d882b5027208e435085df0c9a18bc327800d072e08a401380310206023c4ed85fd062e14b40a8813d105e1f9c29984b30076276407280c10fa20f7c34c853b0236172c5b587790859030611c86a10bbe18bc01387390e8a1e441288665013e058201dc7e7018200d42e5867c801b193c0618139004e040c35089db01b6023c3268649056a177c0a8808b0d5a1aac31782dd105e0bcc274832d001a00ec29d883d100a21d44b2832312ae24840b3818313b200d201dc103105e04e416e86a10c5e1e441ea878b0e061e343e887850e861cd408983ab007612ec24e8699075217243b0411385ba16bc4ec81c30cca1b4402c81130859046e475893f079213cc4ec8896801b040c417813905ba1a8431780270062046c29d878b0e86003408f891911d624fc1e486d109e610b40dc8896801b198c48a800d0da2077c002411f827220bc29d83d50f0a29e41638b3f0756245c0ef858c823720f4402887512ca24d44a3832312ae0d1422b84c7153a1dd40b340c1924622fc060812f1309036e061808f10fd030e35686ab061e0cb205bc6ab0bd60cb205ac3a31229009e04780db004e)))) (q (q (ReplayFast.packedGroup 6 0x26240348a0c829b07740a6817708d6230a0bbc14d11f2192c326894d0cb224ec4c08589045e249c105859513da0624325898102fa09ec11b8151132e1fdc3a187470f2a1bbc59b81b50b9208ac0d7414d91f2192c326894d0cb205440398981132e26240018095081a05dc461822f031e14ec335827b060605320bbc93b0c9a25340bb846912ee05440ee81df0f8905de0ee88f90436230c15a864d129a05440018095081a192c4c089890a76265c3358659127601cc407823703c21e2c2da87030f42179425c879303be1f244c7817f02ee207c1b280a0843719344a6815100060254206864b1302262429d899711f219ac32c80730362063c32788df0cbe09ec18141dd8c9619344a6865911f2229449d847103ba08bc0a889970cd619344a6809f046e07820eec22f11f2229449d864d129a192c4c081dd004e230a0f0c1510c9a01cc4a6864b13022624001853b012a10345cb41198232000a0dbc151085d05ae10f816a824700340a2812282a307840db859b02a106de0db81e183c204d40a841b7801a25dc49d81b712ba11740818149082610e40f0856b0b5616842ca88c31302262429d84d30cda0c8440d818f0bde23e43558145124e04e4060812f045d06de0f085fd03c208a44c48927127600343558ae30d5a00ec14c804b043623e43ff85ab0b42230c5418981036e08ba114c595026908961b08a2e83c3249c006883712ed028604e80a103c1048e35781230d55085e34884e91042036a10ac3270f42096c51641fb8f761ee413489b50381072648a86c11279066e13184351459029e02282a5042a01542af834b0392066c2a980a68393071c0fd81c8842b0d441ff83a6841f2c8c290851d027e03d20a4c649029225aa072c29301c90256339809512d600d435d891a835f16541f3414992361aec01a800d0da625820a2c30d0d5a0fdc111878f029205140d741958d5a0a1c2df418383061c940ca420d8bd21a7a105c7c5001a28aa025c313009508260af8acb0e0508163dc8a410f82135c219843a83ff1ae401a40b5816a255a0fac6bb006907860c2817283030d144ee854903de060204cc06502e501ae45f86b7118500fe04c806b007d021e035808682db0264035816c83b7026403585f283ab02640358bd2839b01ac04c8500830301ac0c0418d813201ac0c641ad80d602640d641c180d60f8a017c06b005d06fe03585d4805b01ac01641ab80d602641c941a580d602641a641a180d602641de414d80d602640a640f7813201ac07b407980d6026403c403380d600ca0cec099081d065e04c820a830f0264372418581321b720c1c09900d61c22032c06b013201920bcc06b0dc505ce03586fc82d3077c00a416582ca261a0b3c8ef11ca1b4c32488f882cb243c49288c103aa23da0afc3a1121d030606084d882831414284800a81330264414815f001a19240a0415f906a192436988488283213435d884881cb11c404f830481971ab43558a6d05310266422882901321b6441a4099908a039442680cb006202641bc884881cb1b0441440cb90821b5c41440c1905e1a3c4b540a395ea24b4237893e812b19244b4407d82f22572013c59d004e05043248a4d0f89009e32481410c9a074432782b5006a16741b0809501ca028c57c87c513da062401380c100fa031e0d3824280fb01f435d88911232245c48d8465154d01f6475888d11d223b404f845b09ee0efa013caf9027212b4013892711f222944a6807d12b9009e0138743098a27aa051c37f0702028c0a083848147068400581410b3a27b40ce86490196186c217409586c207440a081a10b3a0ac44ec815f0ac606741c281df02ca117c5b1848b08c2031c2258145027e025407a80a3037e0f8411689e882cb1924326864b006a2be451983e90d76246448b891f122a24741a284f1098205820afc6490bf61f120aeca330bca257421c88f9129a19c432c816082831674306815c82470c44304839a808301ac00d8b79008101ae035812310f904d6301815c824b055c29c406b826a21b4092806b10f1049609288850062216c3668379110100c626a8ae50c1200c209ac6d910b504ce2828528825b161433d41258d82216a091c1230c92220208fc5fb0b8103a62fd85d90b8218a42888217046901ae36b885a806b00d432686a90c92124403587c4806b192c326894f0d5200d40d480e904ee0ab41588125054e23844538483125223ec11b895f0bea2f02074c03501d219340d4894f0d5219244cb811f1322077c327806b03ce229c470848311f608dc13e892912be0b8c5e0411f8c9a00d4074859d025a193c08f88e0825b1aa401a81f50c5e120c20b411f8c9a253c49e89971306172c09688a708e2010c354803501d2074447d85810b3a06a413e811f013e18d421387710eee26d44e18551026605bc24181c712be062416d412d806a03a42ce83cb0d5103a64c1864d129e24f4354898b000615c429d81f5025a257c241806b132204d432482b5132e01cc2e584e1023e1e4c453836301d104d6326894f127a00d415682b111c2229c308811e826710ac01a406b80d600d2096c64d000607d44b68983131614ec49e85710352253c354803508ae0dac33681330c92077c2d5864f132e01cc453804311c212ec0968b810f321dc40b789df05fa071a099c98b127a19344a7800312da) (q (ReplayFast.packedGroup 6 0x14e24881690b521a0c029864f0072003429181eb027e03e406b87e880a7101403a815b162e274c5914041883600e40a480190077003c390800d00761c8c24885a90d0609dc15a81690d22106c32784bb081a0e2403980350a4a00540d886bb124223943f8891f112208dc29d809f09e61c0c3c582e505ce1dc439a87110e8610a456780b3068e03dc0bc8041015e1c7403f80dc807729cc00a4019801e0034008c76b0069003e32780c30032003c00884c102060524206810302921a1c50385fd09d20a6401d80cb0d5a08843f385c90b8e1a641d487ca806f17f4065400f80a6246402980790c96003c01b82170032040c0a486870022130415a805912421bac48f40598a5a248422a81030292103448a89d9115e247c47287f104f6016203cc2b500fa106c00782170032040c0a4801117861dc4520807880fb003c01b852d042e006408181490d0e1034008841b111a227c44582370c96227429d878b0efe01e636981c280b308dc1a7853b0eba05f43c587010c8e1c0c263836f0e521dfc3d089c30e7e1dc41a380cd04a6130c03c40378102193c02c8217006e003c00c801108361a4409a807c8103193c01b841b00b2085c00780110d22165403ec6cf03b101664e38018806f00dc00c8011141e031a01bc019002200dc2ca80c6806f034c56a400f8032003c01b830d062900de00c829d001f0164151800f04ee006404b841b08a6040c0088691010200dc36980de80b3006403e80970116040c0a48687081a00442608083061a04e4327864b056a1f9c11c80ab0fa21a6404a805881571ce43c888150a7620ca041c01900fa020a04bc00f092e025c2d88010812f003c24b845300fa085c00c80110982106c05580970d9e001432586b50efe1f3404a40978032004404b80c78d9e001204bc037012e04e2055c07d0032040c0a4801109822a843ba87d10d9e001401b8139012a025e16e82b4812b040c0a486870d32172450385fd0329022e0458018801f1a4400780da81071abc4e5833a801f006401b81390c9e192c03e825902060524343840d08361a4415a808b001e16a4341827705520a9c2cf81990ff60ddc06f812f1045003e00c813901061dfc11c864b042e040c0a48687081a0044260841b14661ad404a800f154206e41dd40958ee21c0c29d881481031a4406d407d86a60062029c6d3002100de0a2812a803307fc0084017919a027c4494011802201f44b940118022005c24385a9020a106c32582b500a625bc00189710a7605242068019113600dc47784f305c6247201bc011002e290c243874104460d2200cc5a9090e014c4b8864b12de0ad448e801911de0aa4341401985c614ec082866f03a606e445c4017802216a4082841b12a6085c3658017000625c425b866d003225e4327864b056a25bc29d8037092e2764341891d11720aa417181d311dd00de4b8853b12a619b420d86cb113600dc5dc88ef13fe048c1ea813880331aec48e4017802216a41aa813512f1004620d8691123a193c46a807d12e6004444d80190f4610bc14782e30836040c0a484b7081a1fec5d08139046e059c095830d141e0512008c64b0836193c46a807d12e6290c0088103096e24c44b78081045225c2008c229091625c40dc8011002e04e410880250e8502064a982170dd501f6368891c80ef1924021c151132e1934021820b00fa193c0db8169002a1c840e88af900ee031a03ec1b70416010c15a864f092216a43418169114a1014326894d02a2000c04a840d0c9626044c4853b153601cc4cb8927002a0a9c47c81a7046e13cc121878b05aa1d0c4888a61015a045430d800b05c206ca03bc64d00d3009c0014063868e12e454e40498faa1e243eb8775097a109408b849e8087193c46f814d00860aa432589810102012458d806300d2122c0648b3313462cd41388a890d2501a603b864b0c9a253432c893b130205444cb895d00fa19a422b80970bca1bac0b0898906c201a204bc93b0c9a253422b814d00860aa40a88077012a192c32c8997092a025c34185950f91018e32589811276230c2c48049029a010c154864d129a054403b8095081a19644cb880f131e283424a80630156257422b80970b0615343f5817b0a7e02844fe828d124d025e2068793012e1e6a031c04302a2192c4c0864d127601dc04a8a0d092a230c2c4814d055225344cb8989023614ec031811e8103053402182a902a201dc04a893b0c9a25343258981132e07444c4853b0ae2020408d8a0d00c6125408fc36312b902060218077029a24ec326894d0c9626040a881df12ee179427686eb09922572021c64d129a054403b8095081a05343258659127626044cb880f114a010c238864f11be107c014809f084e1dc43bb877b13be270c37981d1153626240f087c90a7615c411d823d02de05fc1248247023e06243ab8a2d0ab20d942fc819703b6249c399814f06020204194411f854e071c2d5820a812f29044ff87b5012e109a03bc64b130224ec0a8864d029a01dc46185890c9e2c6c01c813911be08e4001894d0cb201cc4cb8927163a0a3416a81f90f2e1cec3a889c3057a1b1459b81cb131e172408f414d8c9a057401c8003029a0774245849502a228342fd8595094229344df85c682bb05340ee849502a2122c32b864d12ba192c4c0893b129a17940ae86eb06c2) (ReplayFast.packedGroup 6 0xc227409b80061ef204bc003109502560018a0a8117000c56d408380060b02040c003064901fe0018b8480fb000c15c40798006230203bc003101501d6001892480e7000c47b407180062632035c003127101a6001895a80cb000c4a5405b80062372028c003114500c600189868057000c4bf4029800616ca013c0031331006e01385d9003617f435580cb0329009e001801b13e1007e29d85bb046e302200dc003003e17f40818053074a2fa423d805100d2009c0188233141e00ac00d892511fa247c4728919047e14ec2b784130f1600a43a187a10f76245420284db051222bc430818f0335006e00185fd003e0e945f48051004e00c4507802b046601a423d810300a6016c032891112ba23e44c082f508260a1429d801b01e6101426d88c280cb1b3402dc0030bfa007c1d28be900a2009c0188a0f005608cc034847b0206014c47b895b121e25fc20982f50a76006c27181648057000c02d40278062000c01385fd074a0e64015805b85e2261a01bc53d0a7e0632015c10315aa052c196858b04421cac02d83330585009e00182f30bfa2fa41d2847b003e040c029855517ea0a7c1bc80690036101401388f702be256c492890f12fe104c29d878b02ca1d0c1b8802b1145009e5fa829f06f20cf42fe8bf5053e0de45f48ab50bfa007c1d282f317ea0a7c1bc801b17d2040c029841300061014034855508f6009c11f8037123e14ec3c587430f7601942498041051211b445740418b5a0cd201bc23f080a01a42aa82850d9a260429d80f30136230c452802b8b5a011424987ee80372fa400d40298a76104c0c5846306d601c200dc0030206014c01580d900d211ec2928037003600a4405815f12b624e4492890f132625fc209857105ae14ec16780610f161c0c3c88193032202ec05c875b0f261d441a182bd057e03ec020871b02e6054c0f2832880831cbc0c281630fd500a600d806905be010447e891f122a246411f802880830b7c035804108262d02035c53b0d9a2602020c00300d211ec5a080410d9a24ea020c46306d6010201bc00300d600dc47c406b800601a423d810300a601ac16f828511fa247c48a8919047e14ec1b5841308c601c63c5821480d7000c425811d0206014c034847b1016057c4ad8939124a243c4c9897f08260dac2b882d7050214ec3c587030f221e843c98751145a0d0c15f819101f6060432d894a805700ac001828b11ee0a0c492402b80e201a4015801b803623e2015c00300d600ac166897e80e3000c2098ab512b500ae001824108f601ac4bf8801005624244aa867b09ea08fc0fd406b8006090429d806b0f72137c0af895b0136228a035c0030aaa11ec4da8a410e06082435980ef047e097446488fe804f009c47c401f803e17f44e7867509a1007e2fe86ab003e17f42eb819480d3000c03480530d0e2a3c03589930bfa2b04157406b80d601b600182e880d701a40608a8f000613544f840698006040c192400d808a16b41528103080a124c19680150a6e14bc1d3812907ae0034272406580062494448828b08ce2182030c23f178a0d02021c10300a5001620c81008007193432480430006038c002891680bf08e407e87911609017609c890e806b00d44ca404786be17142e0814307e2011a02cc2911805014e0a4896900a6246a02ac23d030d014e02986d912c1014e0a4896912361b5c0a489691236259c36686c112d625b4028c03106f1012e03287e103410106102867a807b185c005400d891e16b400640398d5e2734025401b803600de01388f6805314ec0c540278d9a239200fc5d7006d006e326867311d2000c37a40199412217a00bc19305f2097a007c481001d004600d801f0375003e1bd859715220994036844c800b001403b400d814e0e1c0054005801a07d2001c64b0c9e0064007800d006a1aec35b80110d22106c0398005002e000c2778149081a009c24a82b5122a247c45789210aae14ec0be8667123227743c98703046e03ac5024027856a003c00680350022006434886b7000a005c20d8003029210341e786bb0a4a009c4998331113a22ec04f803d05261a143fd87710ef604e4520871700ce03840aa8a63015a1134225861b00f6141417d81110015009e48a88910836000c0a4840d005222ba002c8db000a228449b897d00d6051c04f847102fa0a4c3228a7f0609005e01380190022003c0068035083617ec2ca89ed0ac20ad434183610a22114c24a84830082275c33f803902920fac25d81550cd213dc2c78161002e027c1a2889c8083014426540278032003c00680350d76004420d876b1196245448f88af0b2a27b40be85890312009c15483a3112219141b340278b2a17ec2b081f313da0acc24a851100aa05640b585c113ae01c4199835b17160e0a00cc0270c9e003c00680350d760044348841b00e6000c0a4840d0976006415382b10e4623944658915123e010405489208033003c00680350d76004434880190b56245448f89210d06155c24183fa8083224423889148077018431d40258b82214c316401582ae031407a40118c96003c248800d006a106c0088139003205a42d48683056a00943bf8015054e00ec03486bb00bd00ee20d800f0032046401d814880231a4420d800f001a01040088039092205a4202864f00a614bc29b815b00ba1ba4094813d1861))) (q (ReplayFast.packedGroup 6 0x7c20683d50f22191c1e8806109e6017c3c287510fae1cfc0c9808b057a008c52b80ff017e058c398870e803f0174039865500b608dc2ec801f015e1d4415e800d039600be06e80ec801300ac29d865500b608dc2ec8077007e0804345840d0f22191c3c587030fae1cfc3a5877f0f261dc4236826100f202b401180690282288c225806b0172114c2428571175a1534067805103de0022011c68b09ee00bc353806b0bde10142d68626802f00ac32a805b0bb2194c03280750bf600942e0805d01a6072c25082d5057a15ac2cb85990ea202e403c817d0f2d004e04d80c10ca6005c32a80c3006e007c328804f1252253c47d898b11c2260c20682370a76008c489868f025e1e2c46287bb0025008e4c1853b0caa238411b856f129e204c2ec861d0d2208040a08023015a01243dd87b90f2a1cdc4da81f1049a29841798705063e1b5434f893d156229f41dc81be809319ec0248473127a01144534023929e288c225893d0352121401188a6809f030400b8037003e1a2c32a80c30bb2026c32986c1122e247c47289211196103429d856f046e09fc3c589150e861eec202867b08e6224402284ad08da22bc2d6804f0c560c7c0a086d4808b12042ec82010196029201bc0c10caa030c2ec80170136194c2fd802517f61704328837d094215ac2cc816b0ad20d8401b8983118a24a44a788e1127a07e44e28048806f0df406180d30d82245c48f88cb122a22bc1a2846f009205f43dd87c101421e5439b8ba50ed227f43f58b37166227041e0801c8027194c4a780c113060124430893d08a611cc20285ad114e015c022837300260e9c1ae8a5f006d007e06c80db00fe03ac36a807b003d0126237812c806f2bb4106401f8092114424280d0802f19440608655018618743298691002e12b443f801f102624a44a789830c5e257c47d891311c20b54063845908ee19ec3dd87950e6e0334126805903f2231405d898b0a7606944e481be803f195400b887f095a030c04d86530d82126406987f1122e247c48c80c511ca232c00f8a9f0161007e06085d90bf617040e5801f006e19ec2b585850c4e1014064403788161eec3dc89f50e6e1d3c3c589b51482018c59e82bd087e0b6401b401f8bb217ec2e080d9012e02cc34f84a103ee165c33f8414802f030432a80c30136194c012803f086e007c4098929129e260c317895f11f6262c063853b08b208dc43087bb0f821ee43ca89f50e6e135c4da8a4103e2018c12683e502ea005c04c401f8d821a2c48b891f018a2394490840d003d00362ec80d90d3e00341be403f8bb2036401f8390804b17ec2ec8b67021e0c7c34f8ab1080607cc2cc80248163194c3608499122e247c48c80c511ca248411f840b0caa15bc3c580c30211020e229808302ae14dc29c869d03d5012606d8448804301a427b868b0fae1e0439c877500ca020c02887b50092027c5c080b11676008206fc3c5078e2a72069c68d094d033e2068347170d01fe06d807e80ab08ec02a4089921a25644c288f501a61a3c4f382690381014e04485bd002d00fe01f8053019e037c17d40d78522000206ac68f094d034e298890c819f0384059857f01c502ce06985be812f183c04b40a58282033a04bc0d70b7d01fe06c80ee80fb12cc60380d8809711fc2838b510a6500f6202862d0c4e07f42d682348073101432e803d09fe18b41138038807b101432e8231043200e6202865504ea09b403e80e706b100be27b82c6801b2d1c0754009813e0a3c1268abd001205cc2a3819d084d001e02d809700fe2d7c03c4001919600e40618b29052e224406a803901862ca44658297112202cc13b8001122a124c003800d01010006059801b0072232c14b88910166030c01e89211652029407884630af2021449480810002133c3c1865301e6245a000c0390186266c465807f052e00f449080b3165222440528081125203c423185790c3a1494042827701b2194c48b80f30f0629e446484fb09d204dc35280ad0002081c01781570a6a0fe40258651123d012e2518a37138100be06c800b080214d40ac80910d3e03ac13782c506310006025802f0eca00044ef81830ab903ce04089291386135c328891f0a76128c4ee86a50d46091c38540f18816104c48b80430ca60202052c361096a015c052891881ab006448c404d81aa048201bc641006d00b6026802c80a712bc02940ef8952014a075c4ab00a5038e086805281c3041c02940df8216014a06ec50300a5036e27e805281b3133402940d78766014a069c3b500a500fe1d78052806f190c01b402d878600fa008c0110059004e1558012819b06b45d04049881a0122050c6370961005e3378016803b0074050402180420752065c481026503260e4806a818f044c01a40bb803602ea062c21d00e902f65458034816f04f45a840b38072030c0478660807b00e459480c3017a02cc33080b7040600f205ec27701862ca446582971122068c07881e70cc102ce0e28b5e8073029c00ac01b0165001e01c80a70b5a0e1c0228015080a285400583f5000d00e62d68387008a05c405e820f0071006623f8141033e0062006c5ad070e003200cc0c9054a09c2001c0030031030e001811c8183000c35e40138006004a05dc00303d102e6001849a8167000c13540af80062b9a055c003159502a6001831c814f) (q (ReplayFast.packedGroup 5 0x18c2008c0c10bb200da007c0690bb2080401f80070062195402d86510056194c03280750c3a1a4434f82d315620ee4201800f007a17bc17d81310022124c092401180ca1034345853b00a228e40328051013e0a3c03484f7081a1a2c03b823d0476008435382ff0066133c2c7877f097a27d439b81cd04ad003e27b840d0d1600ac29d807700d602e403386eb0ae21dfc25e8795001e15340bf81be800f195402d865100ea17ec012800700ba0bdc11c8016801f1e544fa878b0496153a000c0030182194c04285d90caa194400089831252253c470801108a61164239800f003e257c453898b122600e400c840d0d1e04bc4624011800203043288983018e195447080bd0ca6253c49488130bb2000c30e86910cf61eec4fa87370026244c1b482d5167a07e44f08059118a079c00c898b12be004406f81be8027194c0608655000202f43288983018e19ec3dd87890e6e27d43ca88e1129e24a440985d90c3a1a4415d8025007e262c20680cf003a14ec00881bf03c6016459d817f063e18fc4ee854d0d3e24f419b833f08422ac4202805507ba1c641d4808c802314ec39b87950a9615240d2816d035608f42598c0d04a1000606086510caa176404280030ca600a4008845308de11cc009801f0d82247c49088fd1196000406288910a7615bc11c8019115e05f401c840d009a2aa201cc0d901b6012c34f401f8182176400f8037863e1a740eb8046803f176410084530ca6007a016c2fb0079004e060800303ce03a42cb80c88023030400180290ca21954042802d0022034c36087f1123e248447e88cb000215bc29d886104721eec20e879513ea1cdc275812702fe05f459e840d081606740b988af01b224644e4801901b61b5435f40118052194432a85d9010a1874348803f04021a2c20686c10fe2247c49088cb000215bc29d88610f761f043ca89f50e6e2e943c586ef019e0074009823d0d3e06941698ab1037e07b40f7840313ba153412b8915067e027c01e8185112200442ff804509260104457402d8182000c01486510caa1874348802503ce03a4594856b0b2e0df433d87bb0f821e544fa87370ed21b043f8891f119622bc48a8b3d02fa2cc40728b450426094c01681be8053194c3608916803f1a7c55882ed08062afc29c852f02ae050417d803d0145003e22c846f12be003c49e400b8902141c20280cb00160c2400f85390072024434d8b02803f0c7c34e81ce803b103425e89f8802712cc18f807d0846078c19f801c801300a401d40038182026c009803501521944039865500b608dc06185d90ca6019403a802b002e00c429d800900ba034c16a800300f2) (ReplayFast.packedGroup 4 0x801b00050006000806c80070204000c6510006005400040038002023c00080430ca6000c032840d005601d403b8655086e01cc06182370036276c1d88071004e00c4055805d01aa014c29d87030f220bd416a87930e6a1d441288a57057a093404e8163034a1cbc04340038002023c00086530006114c00d8479018a111c22c8b108007001c32a8001086e035c04280430d42194c00d80270cf61eec3e084d7076221fc06a800b14222fa400285ef00061e2c206806f128a08944a34003800614ec00489848017009c33d87bb0f2a28f43dc8a41136a021431780890f7229043dd80850f1602d400488f112f60b244f381fa801314ec59c400793b60002001c91f0dae25f2000c0a70ca60304001800100ea00d403285d90ca21954015805b000e0254018853b00120174069823905aa002c006840d025e191c03c873f003229c4028400d81b200e403f80db0d3e120403d809301d5002e32a805b00ba0b5411c82f701a600c429d85d900d202bc20587510fae049c09782bd0efe01e40e58023005e0032004c0c1000200d400380950ca21764329806500060804008869f1562100c0048069001e115c041802d00d5002634f8ab10806002c0a0847f001214d45a880b705de04ec406826f037a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h96 h117 h122 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3925,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),Z2045,(R u117 Z2836 117)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4011,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1380,Z2254,(R u122 Z3094 122)⟩,⟨⟨(R Z601 u5 5),Z4079,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1544,Z2411,Z3375⟩,⟨⟨Z866,Z4151,Z866,Z866⟩,Z1789,Z2659,Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3948,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),Z2135,Z2888⟩,⟨⟨Z440,Z4028,Z440,Z440⟩,Z1404,Z2301,Z3211⟩,⟨⟨(R u70 Z667 70),(R Z4096 u96 96),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1595,Z2433,Z3491⟩,⟨Z931,Z1848,Z2684,Z3786⟩⟩,⟨⟨⟨Z163,Z3971,Z163,Z163⟩,(R u57 Z1231 57),Z2201,(R u57 Z2926 57)⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,Z1453,Z2341,(R u64 Z3271 64)⟩,⟨⟨(R u71 Z723 71),Z4114,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1704,(R u57 Z2502 57),Z3572⟩,⟨Z986,(R u6 Z1921 6),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3862⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3992,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1345,Z2230,(R u57 Z3001 57)⟩,⟨⟨Z551,Z4062,Z551,Z551⟩,Z1493,Z2377,Z3319⟩,⟨⟨Z792,Z4132,Z792,Z792⟩,Z1746,(R (R Z2641 u113 113) u123 123),Z3641⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),(R u117 Z2788 117),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1116 7),Z2060,Z2840⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4015,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1384,Z2258,(R u57 Z3112 57)⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1571,Z2415,Z3385⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,Z1799,Z2663,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3953 u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R Z2142 u58 58),(R Z2907 u128 128)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1411,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨⟨(R u70 Z674 70),(R Z4101 u96 96),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1608,Z2462,Z3509⟩,⟨Z939,Z1852,Z2690,Z3830⟩⟩,⟨⟨⟨Z189,Z3975,Z189,Z189⟩,Z1274,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z510,Z4049,Z510,Z510⟩,Z1468,Z2356,(R u64 Z3275 64)⟩,⟨⟨(R u71 Z730 71),Z4119,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1716,(R Z2562 u58 58),Z3578⟩,⟨Z1002,(R u70 Z1935 70),Z2753,Z3868⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3997,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1353,Z2234,(R u57 Z3011 57)⟩,⟨⟨Z561,Z4066,Z561,Z561⟩,Z1505,Z2382,Z3328⟩,⟨⟨(R u65 Z824 65),Z4137,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1752,(R (R Z2646 u113 113) u123 123),Z3656⟩,⟨(R u6 Z1067 6),(R u71 Z1993 71),Z2793,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1127 7),(R u57 Z2074 57),(R u117 Z2845 117)⟩,⟨⟨(R u65 Z396 65),(R Z4019 u96 96),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1388,Z2266,Z3158⟩,⟨⟨(R Z628 u69 69),Z4088,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1576,Z2420,Z3432⟩,⟨⟨Z913,Z4164,Z913,Z913⟩,Z1824,Z2674,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,(R u122 Z2160 122),(R Z2911 u128 128)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1421,(R (R Z2328 u105 105) u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,(R u65 Z1673 65),Z2483,Z3522⟩,⟨Z951,(R u117 Z1890 117),Z2694,Z3839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3980,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1292 u58 58),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z521,Z4053,Z521,Z521⟩,(R (R Z1480 u89 89) u125 125),Z2360,(R u64 Z3279 64)⟩,⟨⟨Z758,Z4123,Z758,Z758⟩,Z1730,(R Z2567 u58 58),Z3593⟩,⟨(R u117 Z1034 117),(R u70 Z1944 70),Z2770,Z3876⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4001,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1372 u89 89) u123 123),Z2238,(R u57 Z3015 57)⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,(R Z1533 u96 96),Z2388,Z3337⟩,⟨⟨Z847,Z4141,Z847,Z847⟩,Z1768,Z2650,Z3707⟩,⟨(R u6 Z1077 6),(R u71 Z2000 71),Z2811,(R Z3913 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u71 Z1142 71),(R u57 Z2081 57),Z2850⟩,⟨⟨Z424,Z4023,Z424,Z424⟩,Z1393,Z2273,(R Z3183 u58 58)⟩,⟨⟨(R u6 Z650 6),(R Z4092 u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1584 u96 96),Z2425,Z3445⟩,⟨Z925,Z1839,Z2680,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1223 57),Z2193,(R u57 Z2922 57)⟩,⟨⟨Z490,Z4040,Z490,Z490⟩,(R Z1427 u96 96),Z2334,(R u64 Z3267 64)⟩,⟨⟨(R u71 Z714 71),Z4110,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1695,(R Z2487 u128 128),Z3566⟩,⟨Z976,Z1905,(R u117 Z2730 117),Z3858⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3987,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1322,Z2226,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z527,Z4057,Z527,Z527⟩,Z1486,Z2365,(R u64 Z3283 64)⟩,⟨⟨Z778,Z4128,Z778,Z778⟩,Z1742,Z2616,Z3613⟩,⟨Z1041,(R u70 Z1950 70),(R u117 Z2781 117),Z3896⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4007,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1376,Z2250,(R u64 Z3059 64)⟩,⟨⟨Z580,Z4075,Z580,Z580⟩,Z1539,Z2395,Z3352⟩,⟨⟨Z856,Z4146,Z856,Z856⟩,Z1778,Z2655,Z3713⟩,⟨(R u70 Z1093 70),Z2011,Z2824,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),Z2051,Z2837⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4012,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1381,Z2255,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z610,Z4080,Z610,Z610⟩,Z1547,Z2412,Z3380⟩,⟨⟨Z873,Z4152,Z873,Z873⟩,Z1794,Z2660,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3950,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R Z2138 u58 58),Z2891⟩,⟨⟨Z448,Z4029,Z448,Z448⟩,Z1405,Z2304,(R u64 Z3213 64)⟩,⟨⟨(R u70 Z668 70),(R Z4098 u96 96),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u64 Z1596 64),Z2434,Z3500⟩,⟨Z933,Z1849,Z2685,Z3789⟩⟩,⟨⟨⟨Z164,Z3972,Z164,Z164⟩,(R u57 Z1232 57),Z2203,(R u57 Z2927 57)⟩,⟨⟨Z504,Z4046,Z504,Z504⟩,Z1456,Z2342,(R u64 Z3272 64)⟩,⟨⟨(R u71 Z726 71),Z4115,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1705,Z2541,Z3574⟩,⟨Z994,(R u6 Z1923 6),(R (R u117 Z2750 117) u125 125),Z3863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3994,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1346,Z2231,(R u57 Z3002 57)⟩,⟨⟨Z552,Z4063,Z552,Z552⟩,Z1494,Z2379,Z3320⟩,⟨⟨(R u1 Z798 1),Z4133,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1748,(R (R Z2642 u113 113) u123 123),Z3645⟩,⟨Z1057,(R u7 Z1977 7),Z2790,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1118 7),(R u57 Z2067 57),Z2841⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4016,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1385,Z2259,(R u57 Z3117 57)⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,Z1572,Z2416,Z3386⟩,⟨⟨Z902,Z4157,Z902,Z902⟩,Z1803,Z2664,Z3735⟩⟩,⟨⟨⟨Z88,(R Z3954 u96 96),Z88,Z88⟩,Z1163,(R Z2143 u58 58),Z2908⟩,⟨⟨Z473,Z4033,Z473,Z473⟩,Z1415,(R (R Z2325 u105 105) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1644 1),Z2468,Z3512⟩,⟨Z942,(R (R Z1875 u5 5) u53 53),Z2691,Z3833⟩⟩,⟨⟨⟨Z190,Z3976,Z190,Z190⟩,Z1277,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z513,(R Z4050 u96 96),Z513,Z513⟩,(R (R Z1476 u89 89) u125 125),Z2357,(R u64 Z3276 64)⟩,⟨⟨(R u71 Z732 71),Z4120,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1721,(R Z2563 u58 58),Z3579⟩,⟨Z1004,(R u70 Z1938 70),Z2764,Z3873⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3998,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,Z2235,(R u57 Z3012 57)⟩,⟨⟨Z567,Z4067,Z567,Z567⟩,Z1516,Z2383,Z3331⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1754,Z2647,Z3658⟩,⟨(R u6 Z1071 6),(R u71 Z1994 71),Z2794,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1129 7),(R u57 Z2076 57),(R u117 Z2846 117)⟩,⟨⟨(R u65 Z405 65),Z4020,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,Z2267,(R u64 Z3172 64)⟩,⟨⟨(R Z630 u69 69),Z4089,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1578,Z2421,Z3433⟩,⟨⟨Z916,Z4165,Z916,Z916⟩,Z1825,Z2675,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,Z2170,(R u57 Z2919 57)⟩,⟨⟨Z480,Z4037,Z480,Z480⟩,(R Z1422 u96 96),Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4106,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u65 Z1679 65),(R Z2484 u128 128),Z3546⟩,⟨Z955,(R u117 Z1892 117),Z2697,Z3840⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3982,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1293 u58 58),Z2223,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,Z1481,Z2361,(R u64 Z3280 64)⟩,⟨⟨Z761,Z4124,Z761,Z761⟩,Z1733,(R u122 Z2581 122),Z3596⟩,⟨Z1035,(R u70 Z1946 70),Z2771,Z3881⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4002,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1373 u123 123),Z2239,Z3052⟩,⟨⟨Z577,Z4071,Z577,Z577⟩,Z1534,Z2389,Z3339⟩,⟨⟨Z849,Z4143,Z849,Z849⟩,Z1774,Z2651,Z3708⟩,⟨(R u70 Z1086 70),(R u71 Z2002 71),Z2812,(R Z3914 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3942,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),Z2117,Z2857⟩,⟨⟨Z425,Z4024,Z425,Z425⟩,Z1394,Z2276,(R u122 Z3202 122)⟩,⟨⟨(R u6 Z651 6),(R Z4093 u96 96),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1585 u96 96),Z2427,Z3469⟩,⟨Z926,Z1842,Z2681,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1225 57),Z2194,(R u57 Z2923 57)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,Z1428,Z2335,(R u64 Z3268 64)⟩,⟨⟨(R u71 Z717 71),Z4111,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1696,(R u57 Z2490 57),Z3568⟩,⟨Z977,(R u6 Z1915 6),(R u117 Z2736 117),Z3859⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3989 u96 96),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1330,Z2227,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,Z1487,Z2367,(R u64 Z3284 64)⟩,⟨⟨(R Z786 u96 96),Z4129,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1743,Z2618,Z3615⟩,⟨(R u117 Z1043 117),(R u70 Z1951 70),(R u117 Z2782 117),Z3897⟩⟩,⟨⟨⟨Z315,Z4008,Z315,Z315⟩,Z1377,Z2251,(R Z3076 u58 58)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1540,Z2399,Z3353⟩,⟨⟨Z858,Z4147,Z858,Z858⟩,Z1780,Z2656,Z3715⟩,⟨(R u70 Z1095 70),Z2028,(R u117 Z2833 117),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),Z2054,Z2838⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4013,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1382,Z2256,(R u57 Z3106 57)⟩,⟨⟨Z612,Z4081,Z612,Z612⟩,Z1553,Z2413,Z3382⟩,⟨⟨Z892,Z4154,Z892,Z892⟩,Z1795,Z2661,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3951,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),(R Z2140 u58 58),Z2892⟩,⟨⟨Z450,Z4030,Z450,Z450⟩,Z1409,Z2306,(R u64 Z3219 64)⟩,⟨⟨(R u70 Z670 70),(R Z4099 u96 96),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u64 Z1603 64),Z2435,Z3501⟩,⟨Z935,Z1850,Z2686,Z3817⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,Z1269,Z2205,(R u57 Z2928 57)⟩,⟨⟨Z506,Z4047,Z506,Z506⟩,Z1457,Z2346,(R u64 Z3273 64)⟩,⟨⟨(R u71 Z727 71),Z4116,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1707,Z2548,Z3575⟩,⟨Z998,(R u6 Z1924 6),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3864⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3995,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1347,Z2232,(R u57 Z3003 57)⟩,⟨⟨Z553,(R Z4064 u96 96),Z553,Z553⟩,Z1499,Z2380,Z3321⟩,⟨⟨(R u1 Z800 1),Z4134,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1749,(R Z2643 u113 113),Z3652⟩,⟨(R u6 Z1060 6),(R u7 Z1978 7),Z2791,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1120 7),(R u57 Z2070 57),(R u117 Z2843 117)⟩,⟨⟨(R u1 Z373 1),Z4017,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1386,Z2261,(R u57 Z3118 57)⟩,⟨⟨Z625,Z4086,Z625,Z625⟩,Z1573,Z2418,Z3390⟩,⟨⟨Z905,Z4162,Z905,Z905⟩,Z1820,Z2665,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3956,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1181,(R u122 Z2155 122),(R Z2909 u128 128)⟩,⟨⟨Z474,Z4034,Z474,Z474⟩,Z1416,(R Z2326 u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1659 1),Z2470,Z3515⟩,⟨Z945,(R u117 Z1881 117),Z2692,Z3835⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3977,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1286,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z516,Z4051,Z516,Z516⟩,(R (R Z1477 u89 89) u125 125),Z2358,(R u64 Z3277 64)⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,Z1722,(R Z2565 u58 58),Z3589⟩,⟨(R (R Z1027 u5 5) u53 53),(R u70 Z1940 70),Z2765,Z3874⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3999,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1370 u89 89) u123 123),Z2236,(R u57 Z3013 57)⟩,⟨⟨Z570,Z4068,Z570,Z570⟩,Z1517,Z2385,Z3333⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4139,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1760,Z2648,Z3665⟩,⟨(R u6 Z1073 6),(R u71 Z1997 71),Z2805,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1130 7),(R u57 Z2078 57),(R u117 Z2847 117)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4021,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1390,Z2268,(R u64 Z3173 64)⟩,⟨⟨(R u6 Z635 6),(R Z4090 u96 96),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1579,Z2422,Z3437⟩,⟨⟨Z919,Z4166,Z919,Z919⟩,Z1833,Z2678,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1210 u96 96),Z2179,(R u57 Z2920 57)⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R Z1423 u96 96),Z2330,(R u64 Z3265 64)⟩,⟨⟨(R u7 Z703 7),Z4107,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1687 u105 105) u113 113),(R Z2485 u128 128),Z3563⟩,⟨Z973,(R u117 Z1895 117),Z2699,Z3841⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3984,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1294 u58 58),Z2224,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,Z1482,Z2362,(R u64 Z3281 64)⟩,⟨⟨Z763,Z4125,Z763,Z763⟩,Z1736,Z2594,Z3598⟩,⟨(R u117 Z1037 117),(R u70 Z1947 70),(R Z2777 u53 53),Z3882⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4003,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1374 u89 89) u123 123),Z2241,(R u64 Z3057 64)⟩,⟨⟨Z578,Z4073,Z578,Z578⟩,Z1535,Z2393,Z3341⟩,⟨⟨Z850,Z4144,Z850,Z850⟩,Z1775,Z2652,Z3710⟩,⟨(R u70 Z1089 70),(R u71 Z2003 71),Z2813,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3944,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),Z2126,Z2859⟩,⟨⟨Z431,Z4025,Z431,Z431⟩,Z1395,Z2297,(R u122 Z3203 122)⟩,⟨⟨(R u6 Z653 6),(R Z4094 u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1589,Z2430,Z3470⟩,⟨Z928,Z1846,Z2682,Z3783⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,(R u57 Z1226 57),Z2195,(R u57 Z2924 57)⟩,⟨⟨Z495,Z4042,Z495,Z495⟩,Z1450,Z2336,(R u64 Z3269 64)⟩,⟨⟨(R u71 Z720 71),Z4112,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1699,(R u57 Z2496 57),Z3569⟩,⟨Z982,(R u6 Z1918 6),(R u117 Z2742 117),Z3860⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3990 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1336,Z2228,(R u122 Z2998 122)⟩,⟨⟨Z548,Z4060,Z548,Z548⟩,Z1488,Z2369,Z3317⟩,⟨⟨(R Z789 u96 96),Z4130,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1744,Z2619,Z3619⟩,⟨(R u117 Z1045 117),Z1952,(R u117 Z2783 117),Z3898⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4009,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1378,Z2252,(R u122 Z3092 122)⟩,⟨⟨Z596,(R Z4077 u96 96),Z596,Z596⟩,Z1541,Z2409,Z3372⟩,⟨⟨Z860,Z4149,Z860,Z860⟩,Z1783,Z2657,Z3716⟩,⟨(R u70 Z1097 70),Z2035,(R u117 Z2834 117),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1110,Z2059,Z2839⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4014,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1383,Z2257,(R u57 Z3111 57)⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,Z1558,Z2414,Z3384⟩,⟨⟨Z897,Z4155,Z897,Z897⟩,Z1798,Z2662,Z3724⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3952,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R Z2141 u58 58),(R Z2906 u128 128)⟩,⟨⟨Z451,Z4031,Z451,Z451⟩,Z1410,Z2317,Z3237⟩,⟨⟨(R u70 Z673 70),(R Z4100 u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u64 Z1607 64),Z2450,Z3508⟩,⟨Z937,Z1851,Z2687,Z3823⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,Z1271,Z2214,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z507,Z4048,Z507,Z507⟩,Z1462,Z2353,(R u64 Z3274 64)⟩,⟨⟨(R u71 Z729 71),Z4117,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1710,Z2560,Z3577⟩,⟨Z1001,(R u6 Z1925 6),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3866⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3996,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1348,Z2233,(R u57 Z3010 57)⟩,⟨⟨Z559,Z4065,Z559,Z559⟩,Z1500,Z2381,Z3327⟩,⟨⟨(R u1 Z811 1),Z4136,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1751,(R (R Z2644 u113 113) u123 123),Z3653⟩,⟨(R u6 Z1063 6),(R u71 Z1991 71),Z2792,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1124 7),(R u57 Z2072 57),(R u117 Z2844 117)⟩,⟨⟨(R u1 Z376 1),Z4018,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1387,Z2264,(R u57 Z3124 57)⟩,⟨⟨(R Z627 u69 69),Z4087,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1575,Z2419,Z3427⟩,⟨⟨Z907,Z4163,Z907,Z907⟩,Z1823,Z2667,Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1186,(R u122 Z2157 122),(R Z2910 u128 128)⟩,⟨⟨Z477,(R Z4035 u96 96),Z477,Z477⟩,Z1417,(R (R Z2327 u105 105) u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1670 65),(R Z2482 u128 128),Z3517⟩,⟨Z947,(R u117 Z1886 117),Z2693,Z3837⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3978,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1291 u58 58),(R Z2221 u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,(R (R Z1479 u89 89) u125 125),Z2359,(R u64 Z3278 64)⟩,⟨⟨Z745,Z4122,Z745,Z745⟩,Z1727,(R Z2566 u58 58),Z3591⟩,⟨Z1032,(R u70 Z1941 70),Z2766,Z3875⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4000,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1371 u89 89) u123 123),Z2237,(R u57 Z3014 57)⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,(R Z1528 u96 96),Z2387,Z3335⟩,⟨⟨Z845,Z4140,Z845,Z845⟩,Z1763,Z2649,Z3696⟩,⟨(R u6 Z1076 6),(R u71 Z1999 71),Z2806,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),(R u57 Z2080 57),Z2849⟩,⟨⟨Z421,Z4022,Z421,Z421⟩,Z1391,Z2269,(R u64 Z3174 64)⟩,⟨⟨(R u6 Z638 6),(R Z4091 u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1581 u96 96),Z2424,Z3439⟩,⟨⟨Z924,Z4167,Z924,Z924⟩,Z1837,Z2679,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1220 57),Z2191,(R u57 Z2921 57)⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,(R Z1424 u96 96),Z2332,(R u64 Z3266 64)⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1693,(R Z2486 u128 128),Z3564⟩,⟨Z975,(R Z1900 u69 69),(R u117 Z2729 117),Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3986,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1295 u58 58),Z2225,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z526,Z4056,Z526,Z526⟩,Z1485,Z2363,(R u64 Z3282 64)⟩,⟨⟨Z772,Z4126,Z772,Z772⟩,Z1741,Z2615,Z3610⟩,⟨(R u117 Z1039 117),(R u70 Z1949 70),(R u117 Z2780 117),Z3883⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4004,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1375,Z2243,(R u64 Z3058 64)⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,Z1538,Z2394,Z3351⟩,⟨⟨Z854,Z4145,Z854,Z854⟩,Z1777,Z2653,Z3712⟩,⟨(R u70 Z1091 70),(R u71 Z2004 71),Z2823,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3946,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),Z2132,Z2862⟩,⟨⟨Z437,Z4026,Z437,Z437⟩,Z1403,Z2299,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u70 Z661 70),(R Z4095 u96 96),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u64 Z1591 64),Z2432,Z3471⟩,⟨Z929,Z1847,Z2683,Z3784⟩⟩,⟨⟨⟨Z162,Z3968,Z162,Z162⟩,(R u57 Z1229 57),Z2196,(R u57 Z2925 57)⟩,⟨⟨Z496,Z4044,Z496,Z496⟩,Z1451,Z2340,(R u64 Z3270 64)⟩,⟨⟨(R u71 Z721 71),Z4113,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1701,(R u57 Z2497 57),Z3570⟩,⟨Z983,(R u6 Z1920 6),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3861⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3991,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1344,Z2229,(R u57 Z3000 57)⟩,⟨⟨Z550,Z4061,Z550,Z550⟩,Z1492,Z2371,Z3318⟩,⟨⟨(R Z790 u96 96),Z4131,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1745,Z2639,Z3620⟩,⟨(R u117 Z1048 117),(R u7 Z1967 7),(R u117 Z2787 117),Z3900⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4010,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1379,Z2253,(R u122 Z3093 122)⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,Z1543,Z2410,Z3373⟩,⟨⟨Z863,Z4150,Z863,Z863⟩,Z1786,Z2658,Z3718⟩,⟨(R u70 Z1099 70),Z2038,(R u117 Z2835 117),Z3924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
