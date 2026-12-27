import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2462268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136904835915977) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3244337) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280857) (lf 98967321215016) (lf 136901614280857) (lf 136901614280857)) (lf 16040730831)) (node (node (lf 647185) (lf 140203907735783) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 3490135) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823216705583) (lf 139650862661696) (lf 69823216705583) (lf 69823216705583)) (lf 122610110881991)) (node (node (lf 30238650343447) (lf 8121147449) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 1089543) (lf 7449468971) (lf 7449468971)) (lf 46734143692867) (lf 14832853197)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524820) (lf 15301640199) (lf 103366442524820) (lf 103366442524820)) (lf 128106595147973) (lf 13134568226422340206628))) (node (node (node (lf 873787397950718084) (lf 9150634525732254580904) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 3211577) (lf 99517413499043) (lf 99517413499043)) (node (lf 11584834534455804051498) (lf 102266661453876) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16174948559)) (node (node (lf 139273) (lf 9372022478413690945710) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3457381) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 105015911309471) (lf 131955623329876) (lf 105015911309471) (lf 105015911309471)) (lf 66526426865737)) (node (node (lf 118208171532435) (lf 2089179) (lf 118208171532435) (lf 118208171532435)) (node (lf 26941189365801) (lf 12885426181) (lf 26941189365801) (lf 26941189365801)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 93696104730989123407757334) (lf 11274616849) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1486230763086635074) (lf 61029942616103))) (node (node (node (lf 1237127) (lf 139104396091627) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 3457347) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723839311901) (lf 116560447045686) (lf 68723839311901) (lf 68723839311901)) (lf 51133264076883)) (node (node (lf 10134659219) (lf 132507192074417) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 3408241) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4362575905) (lf 136354072559706) (lf 4362575905) (lf 4362575905)) (lf 14564368537)) (node (node (lf 84628054252200188107210772) (lf 2089087) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855234388183685070992) (lf 16107044869) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 10805829783) (lf 3408153) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558569) (lf 14630469649) (lf 35737953558569) (lf 35737953558569)) (lf 7315497035) (lf 1071984270166769830))) (node (node (node (lf 368645) (lf 9298240007368016167084) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 3342667) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100905971885) (lf 126456320278586) (lf 139100905971885) (lf 139100905971885)) (lf 121510330671253)) (node (node (lf 99516071190675) (lf 811059) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 3187075) (lf 12684992683) (lf 12684992683)) (node (lf 869299194036617376) (lf 16913350780) (lf 869299194036617376) (lf 869299194036617376)) (lf 12765570287405265141786)) (node (node (lf 7969822186296669536392) (lf 8389599345) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 12080021511) (lf 33538661834789) (lf 33538661834789)) (lf 8486466154191170060422) (lf 999920078052524192)) (node (node (lf 10805829785) (lf 3211559) (lf 10805829785) (lf 10805829785)) (node (lf 94300641436780481776779288) (lf 92369177608216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906611405) (lf 62129454227529)))) (node (node (node (node (lf 548883) (lf 132506789388489) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3391797) (lf 29139809902627) (lf 29139809902627)) (node (lf 136901614182553) (lf 109962437656616) (lf 136901614182553) (lf 136901614182553)) (lf 14966972615)) (node (node (lf 9961593105864873607174) (lf 140203907735727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 3440987) (lf 92919941079177) (lf 92919941079177)) (node (lf 96114251527134608856825886) (lf 125357748158536) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 122060287959238)) (node (node (lf 47832446984211) (lf 136904835801273) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 1089553) (lf 11879702699) (lf 11879702699)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 1916935) (lf 1499191) (lf 1499191)) (lf 119311039013061) (lf 130307766132933))) (node (node (node (lf 303109) (lf 131407546245291) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3506491) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819341499) (lf 117659824472116) (lf 12819341499) (lf 12819341499)) (lf 16174948553)) (node (node (lf 1187977) (lf 7584211025) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3408231) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200551833759) (lf 119861129461846) (lf 140200551833759) (lf 140200551833759)) (lf 14564384981)) (node (node (lf 7895918115861830975622) (lf 1794235) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 14227767301) (lf 62126769446953) (lf 62126769446953)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 12684861589) (lf 3326223) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 12214255633) (lf 101717107859607) (lf 101717107859607)) (lf 129206375243971) (lf 61029808136231))) (node (node (node (lf 40134926082057) (lf 130307900350669) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 3211591) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 95509714830349899919622172) (lf 126456051843126) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51132995624981)) (node (node (lf 1220629) (lf 132507057660081) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3424627) (lf 1417261) (lf 1417261)) (node (lf 106115691421873) (lf 15705342052) (lf 106115691421873) (lf 106115691421873)) (lf 16711885001)) (node (node (lf 88520954929301) (lf 8523604031) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 16912449541) (lf 3959857203) (lf 3959857203)) (lf 113812943986883) (lf 9371950412022486253726)) (node (node (lf 12819095707) (lf 3162395) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136297) (lf 15435874321) (lf 66524279136297) (lf 66524279136297)) (lf 6241755205) (lf 1908841))) (node (node (node (lf 9887797121271134814212) (lf 1957999) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 3244369) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9298023808194401697948) (lf 138550948364346) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 120960574849172)) (node (node (lf 99516339658901) (lf 8121147495) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 3416479) (lf 15906250925) (lf 15906250925)) (node (lf 5033730115) (lf 139654083887216) (lf 5033730115) (lf 5033730115)) (lf 1810525)) (node (node (lf 32437673631771) (lf 3162371) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 12482723847) (lf 33538661720085) (lf 33538661720085)) (lf 48933166964745) (lf 120960776274080)) (node (node (lf 12953329821) (lf 3408169) (lf 12953329821) (lf 12953329821)) (node (lf 136901614297269) (lf 105563317338136) (lf 136901614297269) (lf 136901614297269)) (lf 5436465223) (lf 57731139051561)))) (node (node (node (node (lf 1335429) (lf 128108474212521) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3522869) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150449853405433495704) (lf 125355600674856) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209)) (node (node (lf 1302663) (lf 140203773485263) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 3342685) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691405471) (lf 136352864600136) (lf 106115691405471) (lf 106115691405471)) (lf 122060220711062)) (node (node (lf 84023517546408279781031942) (lf 136904768684216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 11274616837) (lf 11745452199) (lf 11745452199)) (lf 97926090784102505085681668) (lf 16980353229)) (node (node (lf 4093911069) (lf 3326217) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 16643981319) (lf 34638307680279) (lf 34638307680279)) (lf 8560262142083443769540) (lf 129757943210180))) (node (node (node (lf 1351813) (lf 62129722662989) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 3277117) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311931) (lf 15704948788) (lf 68723839311931) (lf 68723839311931)) (lf 5704933443)) (node (node (lf 1204243) (lf 7584194609) (lf 1204243) (lf 1204243)) (node (lf 1342097980676988962) (lf 3539303) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 9371810785588751483038) (lf 131955757547606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 14564384969)) (node (node (lf 1253401) (lf 8389500989) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 14630469637) (lf 106114751783081) (lf 106114751783081)) (lf 8412670172896167501956) (lf 14967070927)) (node (node (lf 1302559) (lf 3195157) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 12885426193) (lf 101167352037526) (lf 101167352037526)) (lf 981897982156300482) (lf 108203214782563847118569510))) (node (node (node (lf 110512261243017) (lf 139104396091621) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 3375433) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472891) (lf 138550679928886) (lf 139101174472891) (lf 139101174472891)) (lf 12544200349672429731908)) (node (node (lf 46732801122323) (lf 8892402629997261095088) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (node (lf 106115557171377) (lf 139653278580836) (lf 106115557171377) (lf 106115557171377)) (lf 9150562459341049888920)) (node (node (lf 101715631349911) (lf 17114587327) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405347) (lf 139271) (lf 3691405347) (lf 3691405347)) (lf 127007486189767) (lf 14967054545)) (node (node (lf 14966841503) (lf 3178785) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023605) (lf 16107044881) (lf 66524816023605) (lf 66524816023605)) (lf 13758980293) (lf 57731273498665))) (node (node (node (lf 1286277) (lf 69826438291535) (lf 1286277) (lf 1286277)) (node (lf 22542605918217) (lf 3424597) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244535) (lf 117660629778496) (lf 35738356244535) (lf 35738356244535)) (lf 52232641470535)) (node (node (lf 6641530511650192507012) (lf 8523800663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 3359103) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570650179) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 3227907) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 13422362631) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 99135754527527676485877828) (lf 6913024067)) (node (node (lf 2617548835) (lf 3522857) (lf 2617548835) (lf 2617548835)) (node (lf 101717107875993) (lf 119856968712216) (lf 101717107875993) (lf 101717107875993)) (lf 7449731147) (lf 66527500509225)))) (node (node (node (node (lf 1597575) (lf 136904835670185) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3473719) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064487963) (lf 136350717116456) (lf 33539064487963) (lf 33539064487963)) (lf 14027448525)) (node (node (lf 1695903) (lf 9372026984762366017742) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 3514795) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117047) (lf 119860995244116) (lf 140200686117047) (lf 140200686117047)) (lf 48934106603545)) (node (node (lf 100615985504407) (lf 2072811) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 12214255621) (lf 16040452263) (lf 16040452263)) (lf 125907571876035) (lf 9298154428528259072156)) (node (node (lf 6241624093) (lf 3260685) (lf 6241624093) (lf 6241624093)) (node (lf 65424633159703) (lf 17046683655) (lf 65424633159703) (lf 65424633159703)) (lf 8560262142083443769480) (lf 1062977070777794724))) (node (node (node (lf 188423) (lf 68726792429613) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3408193) (lf 1368103) (lf 1368103)) (node (lf 68723570860077) (lf 139650057355316) (lf 68723570860077) (lf 68723570860077)) (lf 5839151123)) (node (node (lf 1812127763) (lf 132507192107241) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 3211631) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738356162593) (lf 125358956118106) (lf 35738356162593) (lf 35738356162593)) (lf 119311441666201)) (node (node (lf 48930482233367) (lf 16980484285) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 15435874309) (lf 132503030833321) (lf 132503030833321)) (lf 47834058006599) (lf 17114587351)) (node (node (lf 2080595991) (lf 3211543) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558581) (lf 14227767313) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173398212802) (lf 128108608413863))) (node (node (node (lf 237585) (lf 139104396091565) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 3539273) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557138589) (lf 116560715481146) (lf 106115557138589) (lf 106115557138589)) (lf 12544200349672429617172)) (node (node (lf 46732801187861) (lf 974947) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 3449251) (lf 7315234853) (lf 7315234853)) (node (lf 7121298999747529801888) (lf 138553901154406) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 12765570287955625001034)) (node (node (lf 101715631349897) (lf 8523849793) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 10200743943) (lf 1482805) (lf 1482805)) (lf 127008023044291) (lf 14832836769)) (node (node (lf 35736342732825) (lf 3178789) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953443865) (lf 16912449553) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 66527500755017))) (node (node (node (lf 1679533) (lf 132507192090855) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 3359063) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956063) (lf 15705047104) (lf 69823350956063) (lf 69823350956063)) (lf 103367511432038939215151126)) (node (node (lf 7822230220957885309060) (lf 7986667575) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228259887) (lf 3473791) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 12839352759550854397980)) (node (node (lf 102815008792731) (lf 3293443) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 14362001415) (lf 103916265447573) (lf 103916265447573)) (lf 99135754527527676485877768) (lf 59930162520101)) (node (node (lf 3422871587) (lf 3260715) (lf 3422871587) (lf 3422871587)) (node (lf 106115288703129) (lf 131951596797976) (lf 106115288703129) (lf 106115288703129)) (lf 100949364644900102929465414) (lf 128108608659625))))) (node (node (node (node (node (lf 286725) (lf 136904835915945) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3260721) (lf 11476983971) (lf 11476983971)) (node (lf 106115288604825) (lf 100066832859176) (lf 106115288604825) (lf 106115288604825)) (lf 13893198023)) (node (node (lf 385055) (lf 132507192058063) (lf 385055) (lf 385055)) (node (lf 89464347826477860678565896) (lf 3539287) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823216705567) (lf 116561655005256) (lf 69823216705567) (lf 69823216705567)) (lf 122610110881943)) (node (node (lf 47830836387863) (lf 8121032793) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 1106053) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 16980353243)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167217803412) (lf 15301927012) (lf 101167217803412) (lf 101167217803412)) (lf 128107132035271) (lf 13134550210374361710628))) (node (node (node (lf 1089541) (lf 9150666052579047833768) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3359035) (lf 125905692565667) (lf 125905692565667)) (node (lf 11584834534455804051482) (lf 105565196386356) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14027432137)) (node (node (lf 270353) (lf 1974385) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3506533) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551866551) (lf 136353669906516) (lf 140200551866551) (lf 140200551866551)) (lf 48933972287513)) (node (node (lf 118209782145171) (lf 2089147) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 12885991488) (lf 35737416622121) (lf 35737416622121)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730988573316399126) (lf 11275477032) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 113813212455107) (lf 65427989127207))) (node (node (node (lf 1368199) (lf 132507057873101) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 3195205) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810925) (lf 117659958689846) (lf 68723570810925) (lf 68723570810925)) (lf 48933972369477)) (node (node (lf 10403094675) (lf 132507191877809) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 3482023) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 4362477601) (lf 138553095848026) (lf 4362477601) (lf 4362477601)) (lf 136903762026697)) (node (node (lf 84628054252196339615170568) (lf 8523800687) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497320592) (lf 16107217008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 12819112095) (lf 3473689) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558553) (lf 14630920282) (lf 35737953558553) (lf 35737953558553)) (lf 5436448837) (lf 127558852591782))) (node (node (node (lf 630789) (lf 8855504637150434525356) (lf 630789) (lf 630789)) (node (lf 6715398561535624495238) (lf 3359055) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100905971869) (lf 15704997946) (lf 139100905971869) (lf 139100905971869)) (lf 120960776315076)) (node (node (lf 117108257235091) (lf 679987) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 3219847) (lf 15906218155) (lf 15906218155)) (node (lf 869298094524989600) (lf 17047568510) (lf 869298094524989600) (lf 869298094524989600)) (lf 14967087323)) (node (node (lf 7969822190145161576584) (lf 8389599297) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 12080701492) (lf 33538661834773) (lf 33538661834773)) (lf 8486466157489704943750) (lf 122060556402848)) (node (node (lf 12953329823) (lf 3227943) (lf 12953329823) (lf 12953329823)) (node (lf 106115288719541) (lf 98966247473176) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 62129454227497)))) (node (node (node (node (lf 548899) (lf 132506789388457) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3424565) (lf 55528088969251) (lf 55528088969251)) (node (lf 7084382990303170461848) (lf 116559507521576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040714439)) (node (node (lf 1302673) (lf 140203773485287) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 3490139) (lf 128104447402149) (lf 128104447402149)) (node (lf 96114251527134608588390430) (lf 126457259802696) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 122060287959190)) (node (node (lf 47832447049751) (lf 16712007896) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 1187973) (lf 11879702695) (lf 11879702695)) (lf 55530505183301) (lf 14832804045)) (node (node (lf 1946378261) (lf 3178761) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930775) (lf 1917063) (lf 34638441930775) (lf 34638441930775)) (lf 128107132035269) (lf 130307766132901))) (node (node (node (lf 565253) (lf 1071986469458493610) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3522875) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295844155546) (lf 119858847760436) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855378520966094717072)) (node (node (lf 1319057) (lf 7584210993) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3424615) (lf 1400875) (lf 1400875)) (node (lf 7084410014100092207262) (lf 125358687682646) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 119311441764553)) (node (node (lf 7896026202252887867526) (lf 1144052859522465978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494582086001678942224) (lf 14228168788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412634141899923931268) (lf 12913288357382577569822)) (node (node (lf 14832345237) (lf 3391763) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 12215001142) (lf 105015642742935) (lf 105015642742935)) (lf 129207314784459) (lf 108203214782563847118798918))) (node (node (node (lf 79790579942186610048679940) (lf 130307900350637) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 3227975) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557187765) (lf 15704965174) (lf 106115557187765) (lf 106115557187765)) (lf 46734814781461)) (node (node (lf 29138736029715) (lf 132506789224625) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3473779) (lf 3288703019) (lf 3288703019)) (node (lf 106115691421857) (lf 131956697071716) (lf 106115691421857) (lf 106115691421857)) (lf 14564270233)) (node (node (lf 84122774184073) (lf 14093884494345342271550) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 16912523388) (lf 3557187619) (lf 3557187619)) (lf 118210990497987) (lf 14967087321)) (node (node (lf 14966579355) (lf 3195163) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136281) (lf 15436226662) (lf 66524279136281) (lf 66524279136281)) (lf 7315497029) (lf 62129454243941))) (node (node (node (lf 1286289) (lf 69826572574823) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 3342673) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9298023808194401632412) (lf 139650460008506) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 990910679573102740)) (node (node (lf 117108525703317) (lf 8121147479) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 3441021) (lf 12684992677) (lf 12684992677)) (node (lf 5570601027) (lf 138555109113976) (lf 5570601027) (lf 5570601027)) (lf 51133398294605)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (node (lf 93089501971846011145191444) (lf 12483354682) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 57729259986953) (lf 6913040483)) (node (node (lf 12953329817) (lf 3424553) (lf 12953329817) (lf 12953329817)) (node (lf 106115288719529) (lf 109961363914776) (lf 106115288719529) (lf 106115288719529)) (lf 7449747535) (lf 66528037642313)))) (node (node (node (node (lf 1597573) (lf 136905372803273) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3359031) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405299277976) (lf 126455112319016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62127843434569)) (node (node (lf 1433735) (lf 140203773485231) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3277151) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200686117051) (lf 138551887888456) (lf 140200686117051) (lf 140200686117051)) (lf 1777753)) (node (node (lf 87421443301523) (lf 136904768684216) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 11275378728) (lf 12819226795) (lf 12819226795)) (lf 97926681079912863791333380) (lf 16980353181)) (node (node (lf 6241394717) (lf 3178765) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 16644104312) (lf 30239992635415) (lf 30239992635415)) (lf 7969930299079227113608) (lf 129757943210148))) (node (node (node (lf 1613957) (lf 62129722662957) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 3244351) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504365) (lf 131953475846196) (lf 33539064504365) (lf 33539064504365)) (lf 5704933395)) (node (node (lf 1543675923) (lf 62129722499121) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 3244397) (lf 96218878664867) (lf 96218878664867)) (node (lf 9371806279240076607646) (lf 136353804124246) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16711885015)) (node (node (lf 13745439023113) (lf 8389369917) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 14630821978) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 17114587355)) (node (node (lf 2214846487) (lf 3227925) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552431766) (lf 12886089792) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053955576194228418) (lf 108203214782563297027211302))) (node (node (node (lf 6198790635083801870468) (lf 132507057823949) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 3408201) (lf 127004935774371) (lf 127004935774371)) (node (lf 103916399665325) (lf 139650191573046) (lf 103916399665325) (lf 103916399665325)) (lf 12544200349672429731860)) (node (node (lf 29139004497941) (lf 1085498367919390896) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 3375481) (lf 4094042157) (lf 4094042157)) (node (lf 106115557171361) (lf 15705358438) (lf 106115557171361) (lf 106115557171361)) (lf 1794139)) (node (node (lf 119307280507017) (lf 140203706269886) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691405331) (lf 1187847) (lf 3691405331) (lf 3691405331)) (lf 127008023060679) (lf 14967054497)) (node (node (lf 8191210140627843104918) (lf 3211553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339638497305) (lf 16107315312) (lf 31339638497305) (lf 31339638497305)) (lf 14832738507) (lf 66528037642343))) (node (node (node (lf 1417349) (lf 69826438291503) (lf 1417349) (lf 1417349)) (node (lf 57727112241189) (lf 3473749) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956091) (lf 119859653066816) (lf 69823350956091) (lf 69823350956091)) (lf 52232641470487)) (node (node (lf 7822122132367603810436) (lf 8523800631) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 13422878792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 99135164195684672269221896) (lf 6913024035)) (node (node (lf 2885984291) (lf 3162411) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297257) (lf 125354526933016) (lf 136901614297257) (lf 136901614297257)) (lf 6375989319) (lf 132506789404901)))) (node (node (node (node (lf 1335443) (lf 9150666052579048063176) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 3506487) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064422427) (lf 138549740404776) (lf 33539064422427) (lf 33539064422427)) (lf 132505178595533)) (node (node (lf 1695919) (lf 9372026984762366017710) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 3375461) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200686117039) (lf 125358553464916) (lf 140200686117039) (lf 140200686117039)) (lf 66526426882121)) (node (node (lf 118208171548823) (lf 2072795) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 12214902838) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 1826911)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 93696104730989123407855654) (lf 17046757502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8560262142083443753096) (lf 1892455))) (node (node (node (lf 319495) (lf 13429734148748914294828) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 3522881) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (lf 6107586627)) (node (node (lf 3422740499) (lf 132507192107217) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 3285391) (lf 129204227498147) (lf 129204227498147)) (node (lf 4362592289) (lf 126458467762266) (lf 4362592289) (lf 4362592289)) (lf 136903762043033)) (node (node (lf 31337759301641) (lf 16980353213) (lf 31337759301641) (lf 31337759301641)) (node (lf 132504104607917) (lf 15436128358) (lf 132504104607917) (lf 132504104607917)) (lf 56630151028807) (lf 14967038111)) (node (node (lf 4228112407) (lf 3227927) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 14228267092) (lf 31339772813353) (lf 31339772813353)) (lf 1679437) (lf 131407143297191))) (node (node (node (lf 368657) (lf 139104127590605) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 3162443) (lf 100617059360931) (lf 100617059360931)) (node (lf 139101174472885) (lf 117660227125306) (lf 139101174472885) (lf 139101174472885)) (lf 121510599237829)) (node (node (lf 83417800140907063963435012) (lf 974931) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 3473785) (lf 7315365933) (lf 7315365933)) (node (lf 869299194305118384) (lf 139653412798566) (lf 869299194305118384) (lf 869299194305118384)) (lf 12765570287955625000986)) (node (node (lf 6789122479188201341064) (lf 8523817073) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286643) (lf 10201653272) (lf 33538930286643) (lf 33538930286643)) (lf 127008023109831) (lf 14832771233)) (node (node (lf 10625612834976808796176) (lf 3227941) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 66524816023593) (lf 16912621692) (lf 66524816023593) (lf 66524816023593)) (lf 15906513101) (lf 66527500754985))) (node (node (node (lf 918828892453732484) (lf 140203907735787) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 3408215) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 34638576148527) (lf 131954281152576) (lf 34638576148527) (lf 34638576148527)) (lf 103367511405016791359471638)) (node (node (lf 1237015) (lf 2039929) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 3506559) (lf 7449485359) (lf 7449485359)) (lf 13624729795) (lf 12839492372788972978204)) (node (node (lf 102814874558611) (lf 3326211) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 14362402902) (lf 101716973625493) (lf 101716973625493)) (lf 99135754527527676485861384) (lf 57731139018789)) (node (node (lf 6644097059) (lf 3309867) (lf 6644097059) (lf 6644097059)) (node (lf 136902151184565) (lf 136349643374616) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 136905372803303))))) (node (node (node (node (node (lf 548869) (lf 128108608430249) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 3309873) (lf 93469629776035) (lf 93469629776035)) (node (lf 136902151184553) (lf 102265856147496) (lf 136902151184553) (lf 136902151184553)) (lf 14966972619)) (node (node (lf 647199) (lf 132507192058031) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 3359067) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216672815) (lf 117661166649416) (lf 69823216672815) (lf 69823216672815)) (lf 119311441649815)) (node (node (lf 47832447000599) (lf 8120901689) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 139269) (lf 7449468967) (lf 7449468967)) (lf 55530505150531) (lf 14832853149)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366241058964) (lf 15435874311) (lf 103366241058964) (lf 103366241058964)) (lf 114912455614601) (lf 13134568224772871192612))) (node (node (node (lf 73733) (lf 9150666052578913616040) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3391803) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584825526706189451290) (lf 109963242962996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132505178579145)) (node (node (lf 401425) (lf 7584211053) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3539301) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551866527) (lf 138552693194836) (lf 140200551866527) (lf 140200551866527)) (lf 66526426865689)) (node (node (lf 118209782210711) (lf 1925339) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 13422362629) (lf 62125695688745) (lf 62125695688745)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 12684894365) (lf 3260687) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091751) (lf 12080021521) (lf 105015777091751) (lf 105015777091751)) (lf 120410416455883) (lf 57731273252903))) (node (node (node (lf 1630343) (lf 132507057873069) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 3342661) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723570810909) (lf 119858981978166) (lf 68723570810909) (lf 68723570810909)) (lf 48933972369429)) (node (node (lf 10403111059) (lf 132507057856721) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 3359091) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 96716463925156082222497824) (lf 139652607492186) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 119311307448473)) (node (node (lf 84628054252200188107210760) (lf 8523735135) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497287824) (lf 16643981317) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 98531217785703672605851654) (lf 140202699579599)) (node (node (lf 14966595743) (lf 3490073) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023607) (lf 15301640209) (lf 66524816023607) (lf 66524816023607)) (lf 6241787981) (lf 1071984270166769830))) (node (node (node (lf 368669) (lf 9298240007368015970476) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 3178833) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7084401006900703232156) (lf 131953878499386) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 120960776315028)) (node (node (lf 99516339626131) (lf 1666396739890462770) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 3375485) (lf 11879686309) (lf 11879686309)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (lf 14967070875)) (node (node (lf 7969822190145161560200) (lf 8389533761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 12214255623) (lf 29140480991253) (lf 29140480991253)) (lf 1646665) (lf 122060556337312)) (node (node (lf 106113677893785) (lf 3260711) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974313) (lf 100065759117336) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 66527500738633)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904835899593) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3473717) (lf 55528894275619) (lf 55528894275619)) (node (lf 9150449853405433594024) (lf 117659019165736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040845519)) (node (node (lf 1433745) (lf 131407411994831) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 3195229) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691405495) (lf 15705112648) (lf 106115691405495) (lf 106115691405495)) (lf 118761685827734)) (node (node (lf 84022336846697872777953286) (lf 16712007864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 10200743941) (lf 12819243183) (lf 12819243183)) (lf 55531042054213) (lf 16980353237)) (node (node (lf 4093878299) (lf 3211529) (lf 4093878299) (lf 4093878299)) (node (lf 31339772698647) (lf 16107044871) (lf 31339772698647) (lf 31339772698647)) (lf 128107668906181) (lf 128108474179749))) (node (node (node (lf 1122437) (lf 1941613) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3178813) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 125356405981236) (lf 1548349) (lf 1548349)) (lf 5839167571)) (node (node (lf 1450129) (lf 62129856716849) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 3457383) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751548590) (lf 126458199326806) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136903762043093)) (node (node (lf 7896026205551489900678) (lf 2072701) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494649641645491191824) (lf 14362001413) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8412670170696942895236) (lf 12913288357382309134366)) (node (node (lf 14832607389) (lf 3490067) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168998) (lf 12482723857) (lf 104465954168998) (lf 104465954168998)) (lf 120410416439491) (lf 108203214782563847118798886))) (node (node (node (lf 79791760533807327459983364) (lf 139104127639757) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 3260743) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557187757) (lf 131953610063926) (lf 106115557187757) (lf 106115557187757)) (lf 48933972254741)) (node (node (lf 46730922074131) (lf 1085498367919587536) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3506547) (lf 3020251173) (lf 3020251173)) (node (lf 106115691389089) (lf 136354743648356) (lf 106115691389089) (lf 106115691389089)) (lf 16711884953)) (node (node (lf 101715094462613) (lf 17114718431) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 17046683653) (lf 3557187603) (lf 3557187603)) (lf 127007083520195) (lf 14967087313)) (node (node (lf 12819095703) (lf 3244315) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542185) (lf 1916945) (lf 35737953542185) (lf 35737953542185)) (lf 7315628109) (lf 66527500755045))) (node (node (node (lf 1417361) (lf 62129856897103) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 3375445) (lf 1384489) (lf 1384489)) (node (lf 9298010295745849426076) (lf 109964048269376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1761367)) (node (node (lf 117110136316053) (lf 8121147447) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 3473789) (lf 15906218149) (lf 15906218149)) (node (lf 6644342851) (lf 139654620758136) (lf 6644342851) (lf 6644342851)) (lf 68725718605909)) (node (node (lf 50031738724379) (lf 3195139) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 12885426183) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 48933166948361) (lf 6778806339)) (node (node (lf 7084274890716363292816) (lf 3457321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719513) (lf 116558433779736) (lf 106115288719513) (lf 106115288719513)) (lf 5302214727) (lf 66528037642281)))) (node (node (node (node (lf 1204359) (lf 136905372803241) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3408183) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531963) (lf 15704850472) (lf 1531963) (lf 1531963)) (lf 12396716465226540220432)) (node (node (lf 1695879) (lf 140203773452495) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 3318163) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691372719) (lf 139651399532616) (lf 106115691372719) (lf 106115691372719)) (lf 48934106603593)) (node (node (lf 100615582834835) (lf 136904768684216) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 12080021509) (lf 16040452267) (lf 16040452267)) (lf 112713432342723) (lf 139103053717709)) (node (node (lf 4093878293) (lf 3195149) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 16912449543) (lf 34638307581975) (lf 34638307581975)) (lf 8560226109437932765320) (lf 127558718357668))) (node (node (node (lf 1105927) (lf 68727060930605) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 3277119) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504349) (lf 136351522422836) (lf 33539064504349) (lf 33539064504349)) (lf 6107619411)) (node (node (lf 1812111379) (lf 7583965233) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3309933) (lf 102816082665643) (lf 102816082665643)) (node (lf 1581121) (lf 138552827412566) (lf 1581121) (lf 1581121)) (lf 14564384921)) (node (node (lf 31337759301653) (lf 68726792364093) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607919) (lf 15301640197) (lf 132504104607919) (lf 132504104607919)) (lf 47833655337027) (lf 14967070879)) (node (node (lf 4228128799) (lf 3277077) (lf 4228128799) (lf 4228128799)) (node (lf 104465886920854) (lf 13422362641) (lf 104465886920854) (lf 104465886920854)) (lf 1053962173398221003) (lf 131407277777095))) (node (node (node (lf 7379382255801213173892) (lf 132507057823917) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 3457353) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399665309) (lf 105565599039546) (lf 103916399665309) (lf 103916399665309)) (lf 12544182333624451366932)) (node (node (lf 46731190542357) (lf 1085498367650955440) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 3408249) (lf 7315267629) (lf 7315267629)) (node (lf 106115557105825) (lf 131956831289446) (lf 106115557105825) (lf 106115557105825)) (lf 52233044189211)) (node (node (lf 101715631349909) (lf 8523849849) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840803) (lf 1105937) (lf 3959840803) (lf 3959840803)) (lf 118211393151171) (lf 14966988961)) (node (node (lf 1318945) (lf 3244321) (lf 1318945) (lf 1318945)) (node (lf 66524279119913) (lf 16643981329) (lf 66524279119913) (lf 66524279119913)) (lf 15906480331) (lf 62129454243913))) (node (node (node (lf 1417373) (lf 13503521126143398363182) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 3490133) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356211743) (lf 125357211287616) (lf 35738356211743) (lf 35738356211743)) (lf 47834326425623)) (node (node (lf 7822230218758660702340) (lf 7986798679) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 3408255) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 68725718556749)) (node (node (lf 10404368998033204142098) (lf 3260675) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 14227767303) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754491495030974873608) (lf 1876069)) (node (node (lf 6644080675) (lf 3195179) (lf 6644080675) (lf 6644080675)) (node (lf 136901614297241) (lf 126454038577176) (lf 136901614297241) (lf 136901614297241)) (lf 7449731143) (lf 136904835916005)))) (node (node (node (node (lf 1597587) (lf 9150666052579048063144) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 3522871) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576115739) (lf 139649252048936) (lf 34638576115739) (lf 34638576115739)) (lf 14027448521)) (node (node (lf 927837191354318982) (lf 8855513644349823500462) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 3391845) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200686117023) (lf 126458065109076) (lf 140200686117023) (lf 140200686117023)) (lf 48934106505241)) (node (node (lf 118209782161559) (lf 2072763) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 12482723845) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 93696104730989123407855638) (lf 10200743953) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1663051) (lf 57731273482311))) (node (node (node (lf 581639) (lf 13429788193594314162220) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 3547567) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738221977645) (lf 105565330604086) (lf 35738221977645) (lf 35738221977645)) (lf 6107586579)) (node (node (lf 5570256915) (lf 132507192107185) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 3309935) (lf 102816082649251) (lf 102816082649251)) (node (lf 35738221944865) (lf 15705260122) (lf 35738221944865) (lf 35738221944865)) (lf 14564368585)) (node (node (lf 48929945346057) (lf 139104127525053) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607913) (lf 1916933) (lf 132504104607913) (lf 132504104607913)) (lf 56630687899719) (lf 17114587343)) (node (node (lf 6375596055) (lf 3277079) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 14362001425) (lf 31339772813337) (lf 31339772813337)) (lf 5436448843) (lf 130857454854342))) (node (node (node (lf 630801) (lf 139104127590573) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 3195211) (lf 127005338427555) (lf 127005338427555)) (node (lf 139101174472877) (lf 119859250413626) (lf 139101174472877) (lf 139101174472877)) (lf 121510599237781)) (node (node (lf 83418980732527781374738436) (lf 974899) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 3506553) (lf 11879686315) (lf 11879686315)) (node (lf 869299194305118368) (lf 16108044400) (lf 869299194305118368) (lf 869299194305118368)) (lf 12765570287955624935450)) (node (node (lf 7969714099905612644488) (lf 8523817025) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579237) (lf 11274616839) (lf 31339638579237) (lf 31339638579237)) (lf 7896134315035445444742) (lf 14564335777)) (node (node (lf 10805829789) (lf 3309861) (lf 10805829789) (lf 10805829789)) (node (lf 66524816023577) (lf 17046683665) (lf 66524816023577) (lf 66524816023577)) (lf 14832738501) (lf 57731273269289))) (node (node (node (lf 253969) (lf 132507192090831) (lf 253969) (lf 253969)) (node (lf 89464347790445215167578120) (lf 3424599) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 34638576148511) (lf 136352327729216) (lf 34638576148511) (lf 34638576148511)) (lf 103367511432038939215052822)) (node (node (lf 30238247673875) (lf 8121147497) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 57349) (lf 3154468903) (lf 3154468903)) (lf 111063963566275) (lf 12839492372788570325020)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 14630469639) (lf 103915996881045) (lf 103915996881045)) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 6644129827) (lf 3178801) (lf 6644129827) (lf 6644129827)) (node (lf 101716973658265) (lf 138548666662936) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 132506789404873))))) (node (node (node (node (node (lf 286739) (lf 136905372803301) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3375413) (lf 1351717) (lf 1351717)) (node (lf 136902151184537) (lf 105564391079976) (lf 136902151184537) (lf 136902151184537)) (lf 16040714443)) (node (node (lf 647215) (lf 140203907735759) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 3391835) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823216672799) (lf 119860189937736) (lf 69823216672799) (lf 69823216672799)) (lf 122609976533143)) (node (node (lf 30238650327059) (lf 13872496543862660726840) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449600047) (lf 1187845) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 15436144742) (lf 846777897163456660) (lf 846777897163456660)) (lf 119310502125705) (lf 13134568226422339960868))) (node (node (node (lf 172037) (lf 16040960235) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3440955) (lf 99517413531813) (lf 99517413531813)) (node (lf 11584834533905444192282) (lf 116560312827956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16174948557)) (node (node (lf 663569) (lf 62129856946257) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3359079) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (lf 66526426767385)) (node (node (lf 6715326495144419672198) (lf 1925307) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 13422862408) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 14832378013) (lf 3293455) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091735) (lf 12080783412) (lf 105015777091735) (lf 105015777091735)) (lf 120410282221763) (lf 61029808365607))) (node (node (node (lf 1122313) (lf 139104127639781) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 3162439) (lf 56628540203047) (lf 56628540203047)) (node (lf 95507501207548606221221916) (lf 125356540198966) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 51132995625029)) (node (node (lf 84672462880915) (lf 132507057856689) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 3391859) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (lf 136903762026649)) (node (node (lf 84628054252200188107194376) (lf 8523735103) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691421747) (lf 16644087928) (lf 3691421747) (lf 3691421747)) (lf 98531217821735768159698950) (lf 140202699579551)) (node (node (lf 10671579287) (lf 3522841) (lf 10671579287) (lf 10671579287)) (node (lf 31339772715033) (lf 15302008932) (lf 31339772715033) (lf 31339772715033)) (lf 7315529805) (lf 130857387475110))) (node (node (node (lf 630829) (lf 9298226494919463764140) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 3211601) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9298023808194401697964) (lf 136351925076026) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 118761551593620)) (node (node (lf 117110136283283) (lf 8523817079) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 3391869) (lf 12685025453) (lf 12685025453)) (node (lf 4765294659) (lf 138554572243056) (lf 4765294659) (lf 4765294659)) (lf 999920078253801626)) (node (node (lf 1269787) (lf 8121098305) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 12214919222) (lf 31339638464533) (lf 31339638464533)) (lf 40136939708425) (lf 122060287901856)) (node (node (lf 10805813401) (lf 3375401) (lf 10805813401) (lf 10805813401)) (node (lf 101717107974297) (lf 102264782405656) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 66527500738601)))) (node (node (node (node (lf 1204357) (lf 136904835899561) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3506485) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150418326558640242840) (lf 119858042454056) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8781650092566125297862)) (node (node (lf 1695889) (lf 131407411994799) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 3277149) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691405487) (lf 131954818023496) (lf 106115691405487) (lf 106115691405487)) (lf 999917878962077846)) (node (node (lf 84023517438318590189256710) (lf 16711876792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 10201636888) (lf 16040468655) (lf 16040468655)) (lf 55531042086981) (lf 14832803997)) (node (node (lf 2214830101) (lf 3227913) (lf 2214830101) (lf 2214830101)) (node (lf 65424767508503) (lf 16107233392) (lf 65424767508503) (lf 65424767508503)) (lf 128106595131529) (lf 130307497435301))) (node (node (node (lf 1220741) (lf 68727060930661) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 3195197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222026805) (lf 126455917625396) (lf 35738222026805) (lf 35738222026805)) (lf 6107603027)) (node (node (lf 1712273) (lf 7584194641) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 3506535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9371810785588751548574) (lf 15705227350) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 119311441764505)) (node (node (lf 7896026205551422750854) (lf 8389501021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783085) (lf 14362386518) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172895966150788) (lf 14967070935)) (node (node (lf 8117414157133615939732) (lf 3178773) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465954168982) (lf 12483436602) (lf 104465954168982) (lf 104465954168982)) (lf 129206509461699) (lf 108203214755541699262988326))) (node (node (node (lf 79791760605864921497911300) (lf 139104127639725) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 3342663) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557187741) (lf 136351656640566) (lf 106115557187741) (lf 106115557187741)) (lf 51132995510293)) (node (node (lf 29139004465171) (lf 1085498367919587504) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315234859) (lf 3539315) (lf 7315234859) (lf 7315234859)) (node (lf 106115691323553) (lf 138553766936676) (lf 106115691323553) (lf 106115691323553)) (lf 136903761928345)) (node (node (lf 119307280507029) (lf 17114718399) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959873587) (lf 17046741118) (lf 3959873587) (lf 3959873587)) (lf 118211393167559) (lf 14967087265)) (node (node (lf 14966579351) (lf 3277083) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542169) (lf 1917073) (lf 35737953542169) (lf 35737953542169)) (lf 14027432139) (lf 57731273498697))) (node (node (node (lf 1679505) (lf 62129856897071) (lf 1679505) (lf 1679505)) (node (lf 31338833174565) (lf 3391829) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (lf 48934106488855)) (node (node (lf 117110136348821) (lf 8523800679) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 3539325) (lf 15906349229) (lf 15906349229)) (node (lf 5033746499) (lf 139654889193596) (lf 5033746499) (lf 5033746499)) (lf 51133398294557)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 12886007872) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 57729259970569) (lf 6778806307)) (node (node (lf 1335331) (lf 3506473) (lf 1335331) (lf 1335331)) (node (lf 136902151184567) (lf 117657945423896) (lf 136902151184567) (lf 136902151184567)) (lf 6375989323) (lf 62129453998121)))) (node (node (node (node (lf 1335431) (lf 132506789159081) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 3424567) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638710399003) (lf 131952670539816) (lf 34638710399003) (lf 34638710399003)) (lf 114912858317001)) (node (node (lf 1433759) (lf 140203773452463) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 3342687) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691372703) (lf 117661971955796) (lf 106115691372703) (lf 106115691372703)) (lf 66526426882133)) (node (node (lf 118207768879251) (lf 2089213) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 12080685108) (lf 12819226791) (lf 12819226791)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 6241361941) (lf 3244301) (lf 6241361941) (lf 6241361941)) (node (lf 65425170161687) (lf 16912539772) (lf 65425170161687) (lf 65425170161687)) (lf 8560262138234951729288) (lf 129757741613220))) (node (node (node (lf 73735) (lf 68726792429645) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3350935) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (lf 5839151171)) (node (node (lf 3422724115) (lf 111225344864161882050265136) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 3342701) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356260913) (lf 139652339056726) (lf 35738356260913) (lf 35738356260913)) (lf 136903762043081)) (node (node (lf 31338296188951) (lf 1711436585126035516) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751766697) (lf 15301910628) (lf 106114751766697) (lf 106114751766697)) (lf 56629748359235) (lf 14967038159)) (node (node (lf 6375612447) (lf 3162391) (lf 6375612447) (lf 6375612447)) (node (lf 1515577) (lf 13422960712) (lf 1515577) (lf 1515577)) (lf 1053962173263995074) (lf 131407277777063))) (node (node (node (lf 7379454313395251101828) (lf 139104396091597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 3490121) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557138605) (lf 109963645616186) (lf 106115557138605) (lf 106115557138605)) (lf 12544200348022960848916)) (node (node (lf 46732801155093) (lf 1085497268139327664) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 3424633) (lf 4094009381) (lf 4094009381)) (node (lf 106115288670369) (lf 136354877866086) (lf 106115288670369) (lf 106115288670369)) (lf 51133398278171)) (node (node (lf 101715094446217) (lf 8523849841) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 1187975) (lf 3959840787) (lf 3959840787)) (lf 127007486173379) (lf 14832836817)) (node (node (lf 35736342749209) (lf 3277089) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279119897) (lf 16644186232) (lf 66524279119897) (lf 66524279119897)) (lf 14027432133) (lf 62129454243881))) (node (node (node (lf 1679517) (lf 13503584177088541343790) (lf 1679517) (lf 1679517)) (node (lf 57727112224777) (lf 3539285) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (lf 103367511432038939215151174)) (node (node (lf 7822230220957683957892) (lf 7986798647) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 3441023) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 14228185172) (lf 103916265447589) (lf 103916265447589)) (lf 99135754527523827993837576) (lf 59930162520133)) (node (node (lf 2886000675) (lf 3244331) (lf 2886000675) (lf 2886000675)) (node (lf 106115288703145) (lf 15704719384) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 128108608659657)))) (node (node (node (node (lf 1597603) (lf 8855486620552901755048) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3178809) (lf 125905424130211) (lf 125905424130211)) (node (lf 32439015923739) (lf 100067638165556) (lf 32439015923739) (lf 32439015923739)) (lf 132505178595529)) (node (node (lf 1187857) (lf 9372026984762365821102) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3424613) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015911309487) (lf 15705210964) (lf 105015911309487) (lf 105015911309487)) (lf 66526426882073)) (node (node (lf 100615985488019) (lf 2089195) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 12483338298) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 93696104703966975552176150) (lf 10201735192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 50033081278531) (lf 57731273482279))) (node (node (node (lf 1122439) (lf 132507057873125) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 3359043) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311925) (lf 109963377180726) (lf 68723839311925) (lf 68723839311925)) (lf 1744981)) (node (node (lf 82814444134824463330082835) (lf 132507192074449) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 3342703) (lf 129204361715875) (lf 129204361715875)) (node (lf 4362575921) (lf 131956025983066) (lf 4362575921) (lf 4362575921)) (lf 16711885013)) (node (node (lf 48932092846103) (lf 139104060407996) (lf 48932092846103) (lf 48932092846103)) (node (lf 7084346957107568115856) (lf 1917061) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687883331) (lf 17114587295)) (node (node (lf 10805829787) (lf 3375385) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136309) (lf 14362484822) (lf 66524279136309) (lf 66524279136309)) (lf 5167996997) (lf 130857454854310))) (node (node (node (lf 237573) (lf 9298240007368016167116) (lf 237573) (lf 237573)) (node (lf 127005875298467) (lf 3244363) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472861) (lf 125356808634426) (lf 139101174472861) (lf 139101174472861)) (lf 119311307415701)) (node (node (lf 86321931657363) (lf 811091) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611234469) (lf 3539321) (lf 11611234469) (lf 11611234469)) (node (lf 869299194305052832) (lf 16644915320) (lf 869299194305052832) (lf 869299194305052832)) (lf 12765561280206010400794)) (node (node (lf 7969822190145161576596) (lf 8523751489) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 11275395112) (lf 31339638579221) (lf 31339638579221)) (lf 8486430125394151096454) (lf 122060556402896)) (node (node (lf 106113677910169) (lf 3162407) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279021593) (lf 17046839422) (lf 66524279021593) (lf 66524279021593)) (lf 15906480325) (lf 66528037642341))) (node (node (node (lf 385041) (lf 132507192090799) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 3473751) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823216705591) (lf 138551351017536) (lf 69823216705591) (lf 69823216705591)) (lf 103367511432038389123694614)) (node (node (lf 47830433718291) (lf 8121147481) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 1105925) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 14832853205)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524836) (lf 14630838362) (lf 103366442524836) (lf 103366442524836)) (lf 119310502125765) (lf 13134568226422340206660)) (node (node (lf 11208532131) (lf 3211569) (lf 11208532131) (lf 11208532131)) (node (lf 136901614280873) (lf 139648178307096) (lf 136901614280873) (lf 136901614280873)) (lf 14966989007) (lf 132506789404841))))))
set_option maxRecDepth 524288 in
private def p2462268 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x371e582800315fa022412689a313c72b444f14087800a1f241578239026e06e407d805f160a000457e8b2d06d62d146e38b19022235cc4dc89bb137a2c544b7897312ee272c4d189e502e60d246e28a071312288c043808906063736210842f1642372e1f7890c810f08e41b58b450f92000c57e8087049a37263ee8db71649371e11c836b168a1f241218b3913f22c943f78b411b471efc43c8b3c9b1336d4486436b8fb6368c59c4005855e08e409c8137037203ec0148027004a00140828b1906d62d146b98b151b120a0c4f4897f14120ec41f78dbf964213041ba4dbd9ae6371458a4d9586920dc26c4c239163236f417b8d73162a017c01480270006000457e8d8911ba23d41b8824d140e27844c4896f1446272c0b98a4b0841362611c8b191b7a0bdc6b98b1500be2c140008afd1b1202244d0896f139605cc1a48a4b1b2a10846ddc989144536262f28a331b122c72519ca33076936262f287a5164212f425c8d73162a0d246ca8af31b751e965838aff07de0ecc24b849501390dae0028139026e00a401288eb06d61e92519cb0715fe128424f809c86d70bdc0028105027204dc0dc8b0515fa36240dc836b098623ac5198d81931229365698906946706e402f8b05000229e46cb8175091735e44e4436b85ee000c57e824d1b02277a002c2af047204e409b81b901f6017c01480250006000457e836b163204444db89b9137626f44b5896f12e625dc4e58a3313ca29340b98005168a35cc58a83491b8a281c504898912fe288c4f4828305ee292c6df824d084223bc25c848a9b8b0d246e1c029004e0dc26e0c3ef121d36fe11c8d73162a0d245258d95131236ec6dec46f09720ecc1f78b2094970c7c0ea8a4a9b770c7c0ea8a230842292e21684bd16420fbc2714005965a00ac0148027004a00140018afd1496236c4748b39049a021c17b8547050627a44f7897f130a29bc52b86550aee2ca46cecb251ad3154c6c24a4b805200946b487a58506107e20f89ec86d72cb41578239027204dc0dc839307320e54121823f167236743d28b4513f22c9418f8b2d1672075402f8b05005600a40138025000a000457e836b011226844d1896f12e6272c52581730a8e15dc5288a53131225fc5118a091b7610821b5c31f03aa00a40138d6714a2294c4c4897f144628246de842106d62c7458a8d711642112c1fd84e29b7b0c7c0ea8029004e36ee21684bd1642138c6dac3fb1b270dc458a4d8d8fea242a3d2c0fb037204dc09c8239047e0e641218d9d16722cb420d8b250f4a2c1457e8d889b0715dc6bfc98514ad1e961cc8139026e1e8e6b38a55083f260c56d8906883700ac01480271b26154c56a8d8512fe2ca45378a9d0caa237c3c18d7e855f08e409c8137037203ec014802705fa0abc20f841b1b0636341218b191b6a1f243cf87dd0fb61e943d18b25168a35cc58a836b140e262453c8ac51b6e2cb46dd867311c936ee33b862d165236e6361890a9b6f1adc4854db5963206e4157841b083e04e409b80fb0052009c012828313d227b44bf898314122b6c1b58b151ae62d146d9c8e9120d36c62a086770bee1eaa6c6cd8303720bf4030800315fa36ac6c64daf8cee36b64a58a7d15b22bda6d5cb39047204e409b810507322cb46ce87c91b4636945a24da99642369e1fd890c9b4b1acc4854da38f921fc46d0cb251b3f154c3e14d9d965a2ce4582802b005200940028afd050627b44f78983130a2b6c52b8d93164a359c2bb80890a8e268c6cdcad11495364e4fc8d929b332c9429e85769b2f23d431a871d0a8219da6cac029004e281c569836b162a35cc6c9c907168935d61f18d749b1b09346c689e09b2319dc6c7c5330f8536364b789f50561362e6b38b249b0706e46c14d89811236044cf4d878c5e19526c2c6ab0d19360e17e806100060ac44f98d8192d635a26bfcb351afb1fdc3e14d7b8d621ce43b34d439a8628226bcc96b13a2076a6b3c02b004a359a6bbc62f165135d622d84e29ae70fa41d84d7186522d046b7c6b31adb1fec4854d6b88b62d226b4c9d100be2c1426181da9acf15dc2f4857a93f3154c40087c2855f018402f8003000205cc15789cf157627e26b2c349086e0db26b1c3470776090c1b887af1ac3281c6afcaf3154d357628687829ab71dac3c04d598d9a243a6abc0e70cc93556293865f070a116422b807a9aa71ab43454d518f2a1e4c2ef885500f5353e3ca87930bbe14a26a5c60b1a95353618d88830139352e18d809c9a932a9c6a3caf313cd351654e8d4395d22b526a0ca191a7f2b0c5564d3d93062a8269dc105073934e61db8d3784860e6a698cd3114f134d64bf8a0906dd34ce4bf8a6f0ca534c64c48a6c9a5f1e5c3c8880f045d34b63498d2b8f92242a68fc00d042a347a694cae313a5349e4d08d2580d226564b789949a4725a40064d21801a347e034896915c2264a68ecae112d1346e5698d1995e6284a68bca5b15c2299268ac84f109a01ea689c5530d11344612282471a1f0034044896d15c62682686c96f1a1726840444d0993022baa683c5330f5d341608e868c9a0709643e14d0181da199a67fc22b0f2933f61e88c3c99f730f467cc3db180533de61f869b188533d66798c3d07a2307a679c3bf078a308a678ccf1199a335c3e58ce499e333c466387d3199533c63e687df19a9) (ReplayFast.packedGroup 6 0x34645034e0f87fe24326fcc02b00521acc6f18b4d1bf223841a38b151bae383c4078815166a2d043c1886b153a1eb470ac97f155137e601480270736284c4c48a0706e22c546eb8e0f1032203c5928b350ed637e26f1c6b31c29021e5968005027204dc0dc80fb00022bf40438111136e25ac4e88de29c330f8c1d74e178d52385639c868a9bc7017c5828de29c270cf42704e0b8fb6107a043c087162223b402f8b050002384c4c48a131c160e6a20fc029004a107c13f42af855e27b2709cb0715fe00ac0148027004a279c536827f0f921fb43ed87f116822ce459285531b0a1ef4594888511061954317809d16621d0c348408780be2c1400080871c170d3c0b989c912d627446f1c9df03b5374e4ef8b2107ee112c6ef87cd1ba536864b1824b1699021e47681d50736284c4c48a0715a6021c6d08b3913be2c8412b8029004e0dc458a83f71b7e2d344aa895b16922d0422d8dd9867a138a6dfcb0715fe36fc3a28747013936fe5838aff0d22156c3dd809d093a254a6d0ce09120d021e48387c9010e2ce46d089df93be37a26c8c6a90d15277e4b1824b922e2d22043c9070f9200a401387d30f9a2d0459a808716420cf46ec40878fb22c943e98de31681001607d8005010e04141258b19162208e423783b307d612ec590424b81f604dc09c8005010e04146df87c916322c441258b450f3f0fcc486424b81f60014043810516322c44125823907320ed41d88b1507d60d245908b1d094637a2125c0fb026e04e40028087020a092c6df4673885a138a125c8eb0f922c645888239037203ec02f8b050052009c001800115fa0e6458a8371140e26245118a79158a2bc4339824b1672277c4f0896b12de27444e5817302ea18d46c8871d1b8e076c17e842f084119ce475879f0f42239431a86731662252c4908b4c9b7f2c6458882391b7e2d141f983b09b9b1c4c03d4dbf96322c4411c88eb120e2b544bf8a090052009c1cc83b1162a0fac6df4a1186e227964c38a10810f00145888239026e06e407d805f0006000457e8b2d010e1f247058b19022226e44de839912de25dc58a89cb13ca05cc124824b06920c0c17e8e09168a3714503898914463732705c087165a001409c81370726382c7078b449c23101419e82a69c1f1f246d24e0b8f922c4411c8e091672382c6d0cb210fd62cd43f28da08fd71f240158029004e00943e187bf0a66154c59287eb16820cf444087a3169a2c541b88a0912fe294c4aa85731692184442888d69c1b1ac43464e0b96721f2411c87c30f7e154c59287eb168222046f44e098f9207543e987cd0fb22d0459a8b251bc62c84702c33d1c09381e22e807a9c0b2c1c57f80230d6218a446a87670ed2235c39b873b10a6215404e807b063606b426f4de383aa1ac46f14087800a2c4411c8137037203ec02f8b050006000457e8087163204444db89b9137a25ac4b7897713a2272c4f2817304920c0c17e8399162a0d246e28a071312288c210842f03b5380e014802711d2241c56a8dfb95d228241b8439987ca0ec2043cb2d000a2c4409c8137037203ec1c98399072a021c5a28da51032203c4018b25166a2ce43b58dfa9c0319546ffc98514e937f654e87829bf71acc6fcc02b005200943c18a9d1bef25fc52985771beb14cc3464df38f0637c632a8def95422b0c5394ded94ea37ae54c8a0e9bcf10144864de594a637765748a6e9baf0ffc4884d0d9a7a2832043cb11165a021c6eb8239160a2bf46ee8b39048e3794592890715b6260c52a8de71ace34326f3c24700c2017c0018001139627d40b982b1120e2b4c4c48a231bcd37a64ae8b4c9bcf13042104de59bca2cb26f0cde10d15379635881d512ce2d046f1c62912ba1d9c6f0c739169937763df895d12ce2d344408b409baf08e46eb8b391bba2cd44058967168137661b88b150f470fdc11582a088372bcc578408796422cb4588823900be00a40138001010e2c740b989cb12de26843d1841b1672241c6ee8ad5166a25fc5048371162a0fdc2258dda8f4708e45828afd0f46375c04482471671021e5908b2d162208e40148027010e376420d8b39120e2b4c56a898912fe288c504842106e210b458a83f71bba377e6ed8b349bbb1dac6e94ddb84560dfa20dc02b004a106c592890715b6260c52a8d8f0aed3766588823900be2c1457e87a31bae2ce412380891af2267a6ebc02b004e00943fc841b166a2c946e9890711be2b5456d897f130629bc52a86550aee2ca429986a90d1937566af8ad29ba700ac01487831b473514483408785fa017c5828d79010d1e8e3d18da3167136f629d87aa9b4700ac014890715aa2b6c4bf8983153a29546b38b2510222cd4519c76b0f05021e0308003010d1e8e20d87a316491e9652a82af95862b6a043c9f30561001611c8137037203ec15780050f92021c0828b191b462d143d285e5047235cc58a81d500be2c14014802700022bf45198b1d02e6272c1d883b512de0fbc23784a313422c845a68089060a36f45788989140e0dd421f8dcf923a2d226dec8f112961c6c38f895f12b22cc45a08b490e0618843b24a339ae62c546de8349140e26245118dcb164210bc6e747a59ae62c543d28a3316422c742178dbd0692281c4c48a231b9f373c2104dd18d7e242a6e7c46f0769368e3e482390fda1f6c5a08da31671)) (q (ReplayFast.packedGroup 6 0x38760028e1d1cfe0edc1e58df916893a065298a9d95d22a7273fc02b004e00940a389bf138226244bf8a1314de0e6c471834f0caa2c745948e7f168a3a044918b4c9d0300940138147137e2624509839b069e373e58e89551b9d39fe3568e7a9c3b03ec349813f1cf62d1435286a716522c9470e8e2f169938763498e7b168a2c1c011895512b62d245a08e1d0e1a18a458a87690cc6116c0f48521127e39f642c807a9cf700a4012890f12160fec20287c9162a2c441a3827f073639e668c89e69cef2b74738ca99138904de59680fb026e39c45964e7596521a8c59287391cd139c63498de11ce239ce4ae8b449ce31a4c736ce6d16521a8c592895f168239be409890a9cdb2bfc6a9890b0d1a1824735c95912be2d245a088130ff61c342af84f70cc539a62a9868e9ccf14843314da98d2636a2732ce55121536a64858e55164a1a8c6d44e55847227e472a4de99c5e37a256bc98115ad398e57089c89cc3257c5a04e578ff6205471d8b389cab2ce440c8e3b84862c42717c6a51b5104de58c83c3000a009c0128137028d364e48d8b30826f26fc4c48a1301f604dc6c98917169a23cc23b839b069e38fa09bc0fb072604dc6c9cb4912c625647178b448f3b1acc3454137922e2d344ae8b450d66270c4c189ed138225fc5048029004e243c485808716220ffc6c940878f9200a4012824305062ce419487fb168100160dc80fb026e04e40028087020a38ec3ce4e53805600a40128e4b121a243c59487c90d8609fc5928b110aee14f47198b389ca320bc3e58d5a9c4b0fbc4868b070046116c6b9837f09c607fc14582e50682201c118428f851e394a3cecb211632075402f8b050002076c4e889d312d625bc4cf89c9151a05cc0ba86351cae12645a6871f0f3a2d147128b49005239447248d651629389601480271cbe2c541a48e548f3b12645a68e2503aa12645a688f108de00a4013879d1cbf2c1c57f8495092e0274011845b07c6138c1bf83b105ca07fc14282310682099442886210fe635344664e5796422c6401480271cae2d141f78e3909ba2c542168e5106e9395e72b8b491cb639764aa8b4c9cb7247c59e4e5791d618d45908b1900c6017c5828029004e2bf44968e59162a0d2472b8371140e283c4c4898514f22a1453a8e4b0dfa396c38f84810db219dc2f680889cb7245c5a64e5988b60f8c26e4e578c6a245c5a6871f11d600a40138e190f3b2c541a48371140e28244c4897f14f22b145788ad50cee23944a589070a661e7443487c90f7a2ce272ace5106e1394e13c8b109c77021c0828b19000a04e409b80fb0052009c4ef8b451c762d247248b151ca210fc1ba4e51805200945048a0f12fe26144f48a751c962ca435f890f12160fcc3e48e4f84fe2c42726cd3f0f5d392e01580271c7938ee07d8029004e38ec7248b1506e20d2471f4e49805600a401380251ae60fa4487890d0d7e1b243e48b29164a18b432a8a6f12fe27a4529827f1c8f15dc588853d04b22ce2722c8871c8718844694e418a4e01ea71fc91d163938ee0158027141e261453a8e3b16220fcc48786bf165238f631686549c7728244bf89e90052009426182789c730fa41d74e37941a09fc718c98313d934ae4728a0715e62b1242ec9231639146e28d86628917217403d4087810e11bc59680fb1a5638c4590848b163238d61f783ae891706e407d848a9c67200c6f3448b80be2c140008de3169a11fc24581729c632cb407d8e031c5f378c5a64e038372017c0008afd08e611dc0b9811113962b8c4dc4d2b810e2cb40028139026e06e402f8b0500022bf47018b39097634ac6bcc1111af226da695cb4508de07540dc816701f62c1c57f88ed072234ac588841f0f921fb43f88b41164a154c3de88851106027439d81d29a572d14590846f03aa00a40138d2b162a0dc4507898514ea38b45a6847f12b6255458e8b411692114419e84de9c5b24845988d871b5138ae2ac86909c072d142378005027204dc07d84bb1642382c5888e0316320fac1d74e03826e04e40028b451c162c4407d81b909760e447014e2592aa2d22705c8e91c15380e5908b4503aa34ac58a8e030f921f4c3e687d91682381659a8e05164934ae59083f71a5535c65748ae69a572c8423781d502ce2c1c57f805f160a000457e81db13a225ac4cf89c902e611fc23d8b4d01121ce42f281d309c20cc404e4087965a021c5a28005027204dc0dc80fb00be000457e8d71163204444dc896f139605cc7128d2b162138a6356890e9a5700a401380250d66389c58a834906e228244bf89e91a5609fa713c3e9121d361e01580271b0d38961f98df98d66243a6b8c1d5160e35c447988f7169a37e459c4e218d5a242a6fcc6b30e721d9c34787630bfa154c2ec890b0ff618aa6d4ce17165135c670e8b151bf22c447108b391b520e6c47088e31ae22c841fd8e250f922432712c02b0052009c012827f13d225fc5378a9d0caa1e0c5948b350d5a388e3fa89109ae300ac01480251ae209e435989ef130a295c34685330aa62c9448587c90aed36a60148025142626244f3827904fe35c43e48da89c4337240158029004e009413f89e713d226244bf8a13154e29bc1cd88e111c61ebc32a853316521ab43464dc98f9237226fcce1d162a37e459c8e1f9006383a70ec029004e0d1c1b8839b1c37) (ReplayFast.packedGroup 6 0x105a724c4991c3138fe71f8b489a1318a446a49cb9a12282a147c003020a2c64002897301f60a3c1db89cb169a360c59084991bf638e41d98989162a2a9c1e9890d1622200c72488f51671360e1db802b004a0f3c1ec8b15162235cc12c890d16721f2440c88f5164a392429e8d83155d39866848a70939703ec0028003020a2c644b9828f076e04c44e58b211bf626245538e61162a0f4c5888e9191e2243471987c9103220544078b39164a2d0459a853d1d1f21ac746c76b0f55398647880fb004635cc71c8e27092a24347248e6116721fd43fd825f1682255c5a48e2508b61d641bf893f1d170bb41184e6195fe008c3cd8265003607fc1bf838308b21afc0794e498f9208e412c8819101e2ce45928b351c8f14f4701c76b0f5d37ee1db813114a222cc58a83d31622377e51c890c91672a6c52889e7005600a40128d731c72389c11c8495121a1f2451c8b1104fa366459c88010fea1fec5928b35168215ec45987869b332bfc015802500461e6c132801b03fe0dfc1c1845901e61b0c6cc4a398f9200ac0128e331032366459c49cb876e0f64588890d102a398220cce4b16510a3e0148027004a051c4e1898313da29546c48b15072e10b420c8b4d14722c841f7849909b60ecc18f8239051e243220cc025004e051c4e1898313da29546c48b15072e27044bf8a090052272c59083ef1b9e2c7420c83709b9f12341d74d9584b21efa6c4c02b005200946b983e9047224343e48e6504fe391c5924a3992462c7421789b71629272e4ac8b49123a2c744db8b15085e0e5a4dbcd73047239224b9c10516321a4c34f869d027e2d14592836b805600a4012890f12160fcc1f787c9102620044068b1116422d0459c8b3506521dac14181378f06044654e89e8800700140dc80fb00be000457e8b2d026e0e2408889b7137225ac4b78a65139605cc001836b160e2bfc4b983b707be0f5c1ee8b11162a2c841cc82551c32126424b8b4d013a25544ad8b491682116c39b8621067a0dfc348828b1343182c46a4973804e00940a389c1138625fc4c18a0914aa371458a89df1642386424c8b4d12b62c1c57f8063160a00ac0128e19092a125c04e85e50e6e185434885330a9e15cc592441d8aa61ef220bc7cd1bbd0dae001800100be06e457e8137071204444dc896f139605cc4dd897313462cb407d8b0715fe2c1401480250d2604fc35286a71c5e2ca45928b4d1b0a154c345860916721cec04e82f3011221c41b5846f083a105c70183af076a2c841f183eb04722c54588836d0fb638da1b5cb0715fe1a4c3528b290d161a9c5928d850c121cec04e871b1c5e2d344738029004e252c5788989140e0dac24a8e19090b365458a436b9c5e2d344ae8b208007017c0dc800115fa04dc1c48111137225bc4e58173165a001407d8b45000611bc20b8e39162a0dac1c883978052009c012814706ea1fac4e0436b81f604dc5a2800308de38e458a800100be06e457e8389022226e44b789cb02e6105c5968029004e0094349813f06ea28244bf89e9121e0fcc1f78b111642380c5a68e751672372413f82390769000e5a2805f0372000457e8137071204444dc896f139605cc596800500060dac1c8c3b71bf10e2e18b809c86d7009c0128147138225fc5048dc5162a0af63598e2680072d1402f81b900022bf409b8389022226e44b789cb02e627d40028693027e37043498b4500c2000c5908e27162a37141a4842f140e28244c4897f144628e421084c505ea0ac209bcb2d000a06e407d8027004a2c6409b8b2106d60e2c1ca8397072236245a282bd028e27044bf8a6f090a240e7168b4c890b11fc6e742bd88de059c02f8b0500022bf435286a71c5e2ca45928b4d090a11fc58e8173139625bc4d080890bca1a4c5838aff0052009c6c2868b0a66154c2a5873b1672027443882bd162a0dc45038989154e240c3d842bd95fe008c225842b057a008407380c69b132c840148027004a37ec0a389c1138625fc4c18a0913da36243e4827f162210146fc4dfb964200a401386931c3a2c547278dfb13d12726030805f000205cc4e4896b1d1328b42244e4f8d2600a40128da5121e1f242028e4e9ccb00a401287c91032393a70ec3fb121d1fae5748a0886d7001407d8027004a0e3c70e8239071a0e4c4fc81471382270c4e2897f130626145048a6f14aa2b743f58b4d1cca2d1439c836b164a1ac43454e658056009472b8b251b121f242bb85330e721acc3474d898052009c6c447eb9cca1fac5a24e3b8fb2241a3f5c2391c762c941b5c90706d61f643f28b1116721fac59a4e3b8d6238ec743cb291d0b361c5988e838e5e1a2a732c6b31b6b00a40138db5121d395e35b8e6493f327e45a68e2f1b522d124fcc69313f22d1435286a7165238ec5924e558c52205c19e88d49c772c1c57f80231b0a1a2c30485530e762ce404e824316220cc44aa895b16922d043868629102e1da433188d703d2148473e49f98d2608e472b8b290d462c9472a89f912262ce42028e3a9caf00ac01480271aa61c6c487890b07f610143e48e57162a2c445a0824316721fd459a8371140e28344c4898315e22a844a588a50f0d0e3e07d802b0052009c01288db11ba23dc1c788ed11e62ce45a28b4d1cea051c4e0897f141229bc1b88655162a2ca473fc3fb1c5139d63498e171ce9))) (q (q (ReplayFast.packedGroup 6 0xdc45048a0f12fe26144e08a5315aa29d40a3890702720dac5a2810101f6277c4818b2103aa018c02f8b050056009c4ad895516822d240ed89d312de2a344be8b39135222cc59449a980560094354870d1ad21a343b48a39164925f63e4897d0f9a1f647028b1084970dac5a2824b16320e4459080fb162a2cb470c8499169a2c1c57f8497092a02741f183b113520f7c588895b12aa2d045a48621067a116c39b837f0d220a2c6a588d493af08ac405883f0f2526a61b58b4504962c641c88b2101f62c545968e1909322d3409c8027004a255452b8b49028e075472f49778fb61fc4511439186d62d146d0836b1ce5092e07d813906d62d1458a810112ee2d3412589df16420f2c4768b2d00be2c14013802513ae051c0ea81db0e7227444b5899f0722241c4b087c91682280c59c897d13522c442378a4b87ee384a501c88112a6126c6df87be8723385c59487390056009c0128ad515b625fc4c18a6f14aa292c1c849a983aa0f2c47689a91406241c4b087d916822c943148d7a94070f2c4be8b1111da2c1457e8ad315aa2b6c4c4897f1306284c5378a5507360e4470482470d62362c04449d7938225fc5378e2c92ef04e41b58b45162a04044ef8b21079623b45968131160e2bfc030805f160a009c012802314ae051c0ea895b12aa2d045a481db08b6275c4bb8a0315422c44029897d1672353420f823f065a36aa6a6c7c90fe22c9435886290aa61662550c3f71bb1295e4e0897f14de256c4aa8b411692116c52b8b291b0e364a52bcb0700461aa43868665127e03bc6b54a4b8d62196459286e90d221d9451cc5330c2215ca511cd9d167126de225837e93530f2c4be8b1111da23841a78dd3163925f61218e0a916719646c386fa897b02244be89a88723385c743436b8722041458c813901f60dac1db8d83164212f458a83d3162200ac014890d147238cc3e4880f14a62ce459a897f0ed637f225ec0fb0722041458c836b076e04e46c18b211bf626244878aa7004638e46b9890d092a12645a68e91097a2d2422d8e2506fe1d640ff893f0f163a2a25ec0fb0722041458c836b076e04e46c18b211bf6262448781310d7e2ca45538e3909322d34748890d0f9212546b98e4b14de25fc52989b6890b10dc211436b804a009c09c80fb0722041458c800302060dac25e8b2107de373c58e8485028e22cc58a83ef1b9e2c741a4890d0f9200a4013802506e2281c5048a0f131225fc4c28a2313d2294c53a8e531bbe08e458883b3050611bc525842291670e440828b1901f604e4081836b097a2c841f7890d0f9200940138dcf163a12140a381d5026200a470c8d731166126424a823913122d347128aa71d222d24588827f13de261452b89b79b322ce43fd89571681121601480271382270c4bf8983141227b452a8d89090912f601480270d7e2ca44db8b151c9629d44c28a0f06ea10fc2178e3e86d72c646a68d6703aa389c58a802b0052009c012890f12160dac1f987c9164a2c4425e828313d227bc4bf8985141229bc52b83750af610fc3088b490ed21ba43868659165112f63e48029004e12f41948375168228343fd880713062ce459a8aa11465353658c8d4d1acf37045904d4d804a009c0a389c3130629544f68b19005600a4487890b06d60fcc3e48b251622359c2bb827f05060c8c29e8dc687232cb41c88d4c9b530edc4874d4d965a1acc596813901f635345908e1d162a370458c83471b52260c5068db49a9b03ec09c8b2d1bc23534594895f1682242c3e48813164a3a1401580251bee29ba6a6cd530d1a182470b8d4d169936a648587c90d1a14cc015802513da29542bb8b2506d6399472b8b189a9b242c57f8e6a93e313dc2af4973868e0dc21cbc3e9122104e64b98b2d02722d141cb89f1164127e6429807a93e303ec7178b4d0d4e2c943528b290d2627c21c7c38f15bd27c65838aff0046361434586090e7602744ad895516822d2431483350e1a1da433181e90a42160403d885911ad0e5e09c8b4501f637a4596438f84fe04fe4c389f082732cb409f8693072e2c8470e8b151b822c641a38139072a393c4f4897f141236d209cc69301f604fc70e8b1502720e3c1a389f91cf50e5e596813f01f60e5c58c8d4d1b522d326a6ce751a9936a6349895f1682242c3fd8d4c93d72b644f54d4d8d26389c0988aff00460dac59286a31652354c34687370abe007427b86670cc61c3c0784397965a1a4c07d8d4d169a36a473a8e1716722ca447b86a3164a242c39c8813101a20643478b41166a2c44299876b072d353634980fb1cd90e5e01480251b920ca413e828f9a921eba002cdf11ab9000e00281b901f6000c0828b1912e60a3c1cb8b44946700ac0148a32939314943c8439793be2c841cb83b707be0f5c5888b1507332c1c57f80231c320e6424a8499092e2d3404e895b12aa2d045a4833d08b6397c310837f03d20a2c113807b10ae235a4e2c85311ad0e5e4ef8b21004e00940a389c1138625fc4c18a0913da105c58887ed162a37141cb8b1d1392248c72e47ed87c62c1c57f8029004a38641d88495092e08e404e827f04f21f243ed87ed063e2ce45a086211a9a235220bc025004e051c4e2898515ba27044bf8a0907d6105c58a8dc51b9e2c726b5c8571cf9105e1f588eb1c320e64483849904b22d3459c89551ad6) (ReplayFast.packedGroup 6 0x3c2c024868d04fe14cc1474f1790d220b44694f15815e02a43e487e70b3614945e34f0f81da0592770c73917be3c345ed8ee11dae1ab4487873917be3c347878bda9e2702bc056890b0f921fec4698807179620b477f8bc69e231ce47868bdb17be3b5c47388f317ae2eac356890f1e1f0fbc4ac8bb29e1b1c3476b4f0b81162d5c0378b0b024e0074060852b0ccd37d607d8df49e130d1c1b64f078a66348a782c0c91e013c0e07383849a9304746a44f0189fe199a77fc2131ab5277e4ef8a129dfb084c3c14efb815e02b446a4ef9815e02b477bc7fb11a93bd6416877e9de719446af8a6c9de3035c1b84eef84861eb270ac24311ca1eb470a8ac69ddb2bdc50bcad9142d3bae57b8aab95b22aaa774c21306da34346ae4ed7979e246476b4ee792322f3a772c3710c9a1e0a756c8e7015e02b405589070f92256c5e988d7127a21442718bc708063ab2771c11d07da058a72fc6a501ae397c4834d75815a02ac6ba4ed79dae01bc035872f0e313b864aa8bd69dbf2f1c6988bca9dbb2a0454c8a1a9db729ec5748ac69db30fa45d34d3191ea18b429e850d0cee34c43284ed7811e022c037806b0dc61c6448b87489dab1a5c31680ad01562b4c56a898912fe29e45378ec51d762eac06b8ba707c639242718bdf08b63b4e4aa8bda9ccb02b405583b707963992768c96f1d753b3e10983749d8b23e47624ecd86520a02765c7af09fe14cc2c94ec992062b4a763c7f1120d3b1608286789d8729b447c8105131229e433c4af195e20dba760c42d06d93afe39987649d7b18b43284d2390d21eaa578c903140d260631680af01522bc457b8989130229b453e8d229d7718b43294eb99a8a1e0275bc25f0f8d3ad612f87c294771d243b24987930e28ea759cdf10f09398673089369d6304141a7839c9d5f0fa41bf4ead8fce2e8a755c53d0f5d3aa61f184e29d4f142c3bf4ea58c6e25aa751c2430f5d3a8631886331a413a7e3fd890c9d3b051474dca1315e626fa74cc96517a53a5e5a98b07013e033406a8d209d2b19ec2b381429d2700344f0896d95c625b2693cd2701113a46082839e9d170d1c1ce4e8781a60dba71ec0d71c793a161e88349085e0db24c9c99300d139f638d87649cf718b406b86529ceb1f94739c50d0efd39b66f8877e9a4719dc32a853309fe16524b5c96b1a4539ae29e86769ccb39745d54e5f95ba37fc3294e5d8932138272dc0ad0156258c5d9893712aa10b421b8bdf09be124c5d74e5781ae0dba729c50d0efe37bc3284e3f91b2084c71f8e4f9a1a1e0271fc8dd01ae084c1e9837094b72b8452d446989f21744297446788d201d42334e2f8ed6335c43c8cde8ce70dc41b983b70ce5271631389c49c5b0fac712c259054d381e22f8e069c17176c2eb87909c13221412e87be9c0b0fac1d64dfd83d21c4c3b14a2f8ab628ba6fdc5e100f61c4c4334df78bba14a26f4c5591bc21ef434888851106049404e4de1803e15643de87c3110a098a6efc6b31955376636486b31909374e2ee852e9b3b36746e98c090fc632226e9c7ef0fc230426e4c88511a9371e05580af177e1acc3b34dc591022f2a6dfcc950fd233426cecd9d199536d61e98dab8092051a6d0c347069230ec4918c529b3b323c3f48c169b33364c64587e91825364e3e787d11811362e0e081cd09bd362624d888912a5361e20181eb02c5360e36587669af3116c1c04d678aa21ef26a6c8810f793526357868c9a531cdc3af4b2d8ffa1efa58ec1eb1bb12c4619e87ff11ad2bf619e84da954f235c18788cc951b093c1524a5784a20ec251ccac314a928d639b854f0d1d28be44187bc9447377456a4a0388022432043cb451406021a504cddd0cb1280e0008b0d0d9a36a24f6c3b7121922ce3e4880d1002000a043c087168910664c48aa70f5d021e0008b0d11662c544f68b2d1ab200a401383f5080e102458c8b2116220d1c1b88a09141e25fc4c289e914ea021c48586930d8e10624f6c001161a1aec4878001161a1aec4598b150052009c1fa840708122c645908b11068e0dc4504897f13d2242c043c029004a1f2404349df95e62a6a4d4cad914f925f63d78d4904fd25de121827e92df34c433b490395e629e2459c001161a21762008d58883f10044874087810e09fa20bc32905050e6620083918d76243a1b5cd5f153504e63e487fb100e000e09c8b38800303ec1b58b450002041458c800307be0f5c1ee8b11162a2c841db8398827328cc59a4061934a2aec51a405f8456202c3c940038002041458c836b168a040c09c800301f60e4402f8e5b1699017e590806100be2c140148027004a25545a48417162a107c5948e4b14de29d44bf89851382283c0a383751b8a076c22489d30fdb2b8c517441f9692018c02f8b05004e009431f891b123a2cc458e86350e3e37145038a09131225fc54289c10db6051c37e81db1a522a3220bc027004a386472f81d5028e270c20b8983162227b43f6424b8a7a1eaa000cb2d06d62d1409c80fb04960f5c0008b4d1c5a29d44c28a0f1b8a2172000c0fb02720dac5a28b2d049622cc58c89df16420f5c02f8b05004e00940008afd11ce107c4bf89c1028e06cc6bc441f805600a40138a0914de37141b88b1d11c6373c246865507d60ed45948b11047225dc20f48b386d62d141eb81390052009c01288ed068e)) (q (ReplayFast.packedGroup 6 0x10b47c2c0c906dd290e5718a429f0720644864f8183d613827bfc81910dd3df610082349ef704145f64f79840e08e4150486f8d9e2442244c8f7048a1dcc3d6406190da21bc044806109113dde2ed85929eeb14643c84f738d96058a7b1cf630f553dc66508f6f902a24327b6c80f12193dae4ab8ca49227206435b89129ed316bc27e4f679246329a7b2c63519313d8e46f867a93f3148c3c8486190aa27e242fc85f00f22182523cae1148d3d863b588ef10d61eb27afc25907593d761a7847f08453d6e7ad88f311f232da7adcc4311e2314a7accc3b11f2316a7abccdb11e232b2431c25f076912be03b807510c512b6257809709593d56082869d0cf53d4e2508d4a9ea310ac493831505853d3e38b871500f537363888dcc9e9b01dc03c84649e970e0c1bf81a901e53d2624b8119075d3d1e490892918d5353e6a780330f29394e3b58e529e8b0f047a1c34f08e20e6a7a0c8151c1d3cfe574862f158f2b1c4724f3d843e1e4a6f2cde50aed3a0674085769e77201c6d2438b80860e2a79cc3331112235279bc02f0066199a79ac6b71cdd3cce1a4834718753cc635686649e5f084c7948efe9e5b07343484f2b8ed6334a088c11104fd267e570899e9e5334341b64f2789f216ca1b5c7ab06d61dfa76dc8e51db619da792c02f006619a2791c5331e353c86044810d134a2aec4de4f1f86920db278ec6511bde1e0a78dc0fb0cf5128e25183b49d6323d47584f199d5a19da78ac4371e272bac49b4f11868e34ea786c7cb0efd2f3e41f8bce825b2f3c492812c94e32b645384a9f95b22a7a769c3fb1765371e7698bd7036a371a76ac76b0fa23bf2769cf0d17be3b547694efb8d56344a50eca3d14392b9e5738efa9e1b24840964f0b803a156409386909dbf1dac4178e729daf143432c4ed58e0604b2758c6770f563ab669f8a7e825b04b40da8e99815e02ac3b34deb84a61efa52acac314aa15da6e2c7f50f7d35d6299867696af288c328412d80d601bc0968bbf0d522d5a5d7c22b0ff21e5253aca751bd60dba096c06b00de04b45eb86bf16af3b9c38c4a7d820a0f0c76284771dba0e7253ccd1914d926061a4836e825b2f0c035806f025a1c7c5ef8981122e1c62537c80911ad0e561ca87b09347268c0444981978604b438f8bdf0d2606d405780ad0d7a1b043868bb7173e2f6c76b896112c62f4c5d9898114271f246e2498191d6241c5698af3142626040fd8952930311bc24c849317563ac45d7493d8a7a19ea096cbc30c6a3a645ef8edf11d619b4349808b16ae1ba44ad895d12aa2f4c5d98bdb0e1a2eec53786cb173e24f43e489071cbe3b545d38d75025924f605780ad0156235c77d893d10d2137c237894b15ee260456c80d714fa2e9c7628d75175529be5dd88eb11f619b434986e9176e1b447568ad515a62ba45798a6f14f2194433b84ff0a1a14f45e38bcb10a23b863f987909dbf3a645ef8693015e02b405586e9076e3b4c3868bbb1dc22e7c3658bb712b625745e98bb309c624f422d88d7174e0f545d1880b0ffe3b7a770c3dd07960f5c5d98bab1aea2e9a74cc0af015a01ac0378ee11d321f2448b8bdb0e32258435e8bd3176e371646a87d91b893b8648b8ed780d601bc5ed871912c61b045d98e65173d3a664758bc30c6a1a4c0da806b00de241c5698af314f219dc48b8bdb0e3225844b186bd0d822f4c5d98bb7173e14f47628bcb1756396e4408d818932254a573c879179d2ab643488d2949b3bb41ce49899b02284a4c1c6351d8925fe05680ab09320fbc270428f815e02b44c141b59e1a2f6c770828f177e3b5c38d86e9015a02ac036806b036a2f5c4b1896117662f4c37f874b17862ab4573898912fe2eac24c84df12460f8c236497f8c6a23ac4bf8a4c95cf02bc0568ad315ca2b9c5d38e5b1a4720b40fd88d295cf0edc47583f907ee2e7c5d1869f120e1fc478a8bb6949b2b14472834f12462eba4bfc3b711d602bc05681fb11aa25fc3e48d1d14f22edc4c4869b149925fe1db88eb015e02b446a88d30f9220b468e8bb70d36241c7628ad5173e25fc1fc8ae71cb62e9a68ec7fd10122f2c3b58bc6955b02b4055895109c106d676b81b5130b1afc48741b59e1a2f6c76b86bf0369260e46a81fb90f62f3a0dac90b051e2efc0da88f911ea2eac5e583ef0ff63a645d941b59dae242c3e4828f177e1c6c37486ff178618d40da8bab1c4e0fbc1fa83f3174e2ecc5cf8ba312ca2f4c3fd8813100e2f2c5db8bc70a7a1a743b5867714f229fc4c4898315362ab46918f12836b18d43e481b5176625945e988150ff6204c4038ba317962edc5e382430a7a1dac3d78aa9155a25fc4c18ac714fe239433f8347020a2e9c20f8b9e836b18d43e483b7096a101470e840717462e9c5cf8347020a3c2c5e981b5176e20044068bcb178e090c417839f13be3bfa0dac105068e18d45a98b07013e1a74024867914f229ec540898912fe26144df8a87158e286c0a181450db223941cf839d0196034c0da84f303f6076c0068d1d13a13c2e1a387c90ff6204c4038bcb176e2f1c3b582430092084c6a3c8e504fe351c5624ee1851e3b5c047808b0dfe1d22147ced70e722f7c7868bdb1e223b845d5895512ae25645eb8bd317661afc48588150ff6204c70e890f0f92201c5d18bcb176e2e9c1db8407178e090c3b58213173e) (q (ReplayFast.packedGroup 6 0xe6a7fcc34915093fde203890e9feb247c67045458cee19e42a281b9150a05cc1a58ff392e227327f8cca711e2325a7f7c3f512193fb652f85a08a8b1dac3b785448be317c46854feb8bda15142d087e90a1617043c34a4f84720a022a2c03d0bda15140068a4e9fd3143c3284fe78b423f964b88a5e9fc71dac5424fe18ca629c45444fdf8c6a19e27eecfdd07b60f446004fdd980e0f546114fdb9fb60f241ea8c1e9fb730041df8c0296bf10bc5af4fd9869e0e6a7ebc7450e8e00627eac5ff0c1216627e9cc6318f211c42114fd181de11641c04fcf820a19f27e6cfcd18060f7c5f24fcd87960f245f04fcb87be01241414fc999a21f9c60e4fc790c201ec29387969f8b0c5418c82049f8709743e34fc18ffa1ef27dfc04500821a327bec6090ac53cbe239847f18792e4e5c98cdc9d47334460e8cdb18a61dac47b8ea29d1f00c401783829a63073c0944b9b8a42164a054c5170b25015e0548056972f2e5c60183c317c12e5e1ec83c117c92e4e4178cc8971f311c5b98c1e97172fc40828c44970f199c0d586629707048c1d74b6b80362daa5bfc07703052dee02280430f8d2dde54287af0ceb19d41cf4b4b84022d2a5b9c2131ac92dbe62383f517e52dae0738b6787060e04175823096c720044884b5f86920f345adc21306d92d56406891096970b7c1174b338422356a585c7d11e5d2c0e34a8d3095ff1f2c747402196860082574cb2f15d12b8e5958ae295c32c8c5704ad996362b62568cb4b15a12b3e5a38ace959b2d3c5664acb967e2b2a564cb2715912b1e58b8ac6958b2c3c5624ac396762b0a55dcb3715752a665898a98952b2c7c54a4a8b96662a2a04ecb0b01392a1e5848a86807f00b401f4035960200d251bc023146d2bce0188f7c80af00b402b4053805a014a02ac02d00a90136050804c80970284025404f8142013a026c0370099012e01b804a809f00dc027409d9606027200cc0190139005e00b809c802b005404e4021971e0082574cb7b00412b8e5bb802095c32dbc0104ad996ce0082568cb9700412b3e5c98020959b2e6c0104acb97160082564cb7300412b1e5b18020958b2d6c0104ac3970e008255dcb8300412a665af8020952b2dac0104a8b96fe0082543cb550041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d40104a3795fe008204ac09500410106020802080d328dc034400d946e00324c8ca371321022654a808892f32a544bc4999957626624bdcabb12f525d655d897492e32b444b849db95a2276a4ddcad1137526ce56889b2931f2b444c74a5d95c629724facae313e926c657189b093e72b844f949ad95b226b2542cae9158d02fe57480be95032ba45434a2595d228924d5caf3135517e657985f8934b2bcc4d24a3d95e62a12515ca3d1455271e51e89c6933b2a644ce4a6395322a2a520ca99150113d656184f491cb2b3c4724a3f959a23924d6cac911c926ae56288e4934f2b2c47245f994c617e227aca4109e9269651f84f4817f26ac05f499d935a02fa044c9a7011126664d2808880d326740344997932e01a24bdc99900d100364bd800c92f325e4006497592ea00324b8c9710019358e47b8d629aab00cc6aa406190d601827b1c8f51ec529f647c8a7c9dd31fa4774436b8ed60daa729c7cf1ca537a600c8de89bc300646f04db191ea36c2688c03b1a213b7e3ea8ede9cbf0f5c72f4f0b80323c2a4b4c02912d13d5647c8f549d1f23bc7474f7f88123dfa7b0c7cb1ec13d4e0228f529f7b0fb47a44eff8fa23bfa087c039021d0cb6052832c8657029419541db8146076a06ec02701b9085e0148216843300a410c410d80720432124c03b0491093601d824c8a8700f42a14547807a151a2a2c03d0a89144e01585128a2300ac288404d804a0132025c025009518560538614809f009402740db804e036a7bec2df1ef926de1fd89b693e301144f84df7806637da6e9c0331ba5158e02285628abb01142ae4561808a15822afc0450abd14b6019852c80af00fc02b462b815e18aa078c02f01e103d601780f481e700bc07940f7805e03da1a0c0ad06810cfe056833e868b02b41a241ed815607b2029c03f00a5015601f80549a9701146a541278082049a094c041025104ae020812a84d3010c13442638086098a097c041025d14a6019852881f300bc07c4343815a0d0a11bc031046d099e021826684d7010c135426580860992297c0330a5d14ae019852a8a6300cc2984235806208d2118c031046108ce0188232845f00c41174f278ba23c9a234c03308d13eee407891092d31dac3b88773001a08644b48ae113b13ee602881629f6f185c2c94fb58ab61f1a7d9c1eb0ed13ec63b2875f03d61b427d7c1e909c53dbe2028f6e9f5b18342ff88d49f57233c30088d69f0710147c14fa9880a3db27d3c05102c9363e11c8d8e94172b645054f71833613727b3cf7119463d9c4aa891d19493e9631a8c969f47189c3b24fa19086211403d499f933e02227cfc73d12a53e76183830507353e6e069844506dd3e660cb836e933701a454a899a9f2f1c7c7cac6350ced3e4e46f877e9f231d7446b4f8f919e176c46a4f8d868e23e408283bd073e3b7433e4f71880a3dc448e8ca51246255c6534f8b83d2137a7c4c76b193525b64b6800c932b01a44ca89fe9f0f) (ReplayFast.packedGroup 6 0xe828f5c8130b3547a629e869d00923d548838578a3cf14fc2a08d0e88c71184231807aa3cb0e748f1ca1d11c94786316869901ae377432a51298c5a1a6489451df907e338a8eec83f1199476e316869901ae29d432a51d98c5216628ebc4f70ac547563148768a3a72aa43d651d18d3239ea8e7c39d1a6b34d450a51cd8cce329a030c3470f961dac77f8b0b04862a6c21f8d5f1a321eb41cf839b037601828e5c965190147261158792a38f2a7c50591c58f02470e470836ca38307140f651bf8a1a18bc8ded1530efd46ee115884b10920dfc1c181a900f5347e1068d1ea3731dbc1a58a84a36f0fa41d651b5886e1bb48d9c36f1bda194a181c39d06060e7a8d8c6370a6a19ea8d7c25907e60a928d6c0cb069a0dba720c6650cce06b472051ab8f161e342f151a9802e006402051a783d605928d2c1a908d9468e0d6846ca34321e43df519f805e00cc3354d298c4234a28cec68d233718244f851998d4e1a7465951978d7e37028cac3711a1a437a8c9c8c50ed146462938ee0a31f029c050857b1769463638f8caaa317189c3b4518983d60fb40b251878676137a8c2c62f0db5460e06080f0a3030cec469517f996a44fc5fe517d9a860dba8bdc69720e139de73b814083eb07d410c517981ae050a8bbc3011a15021e0138025010e370c8608b0ca2eb271c541517383ee09ea870d0e120e144264cd9108a08f07ac823517182e205b406e504787da411a8b7c65522db37fc51f516b83d61d8a8b4c3cf1cad459e3168c0aa2cb3cc4333870b22c7160427b852aa2c31bfc33241938326076a8afc42d1e3d45763b187690bfe18aa8adcded0ca945663598caea2af274c0ed50798d9241e28aac73b0e6e41a28a9cd3d134d45463548dfd22821a2c09180f0a29f00dc01d8b81229b084c13f514b8d5232ba6e3c0ab015e371c3b2448b90b6122a844d08904262f128a4c1eb07da13728a3c919123632f28a2c5090ae13a66423803100661e5a0dac1b51d31450e017803316561c3433541b5815602bc0da8768a2831c34332513f83d61ad4771513d8c5e0d240688171133944ee01e80390cf544e64c5804ca26f0a0c13f82f7065944d6381872f0ec544ce37086d902e205b43758d20a16b0d2421a90b4a263143c418905ca25f1bac328512d87aa0f3463e512b96be32e2894c0d70ca9344e3588d12a24f1eac46f867685f70bec1828280a24b090c7ec51238ee608f43d6512189f21744295511f8fee272288ec92519c5263e4c78996a237441c2b851198c5e194288bc53522154456355866285f30be4140511383fa0ac25aac6cf16a935d63168d74a2231e4c3cb880d0a51443e1e98e56a21b1494333510b8c6e19da884cab51075441e4818a50a20b20e44c951038c5a19da5b1c6cf16c544061e98e872052349287fc91918f143f641f8790a1f701242bb50f98396031a87bc2610f8d43d607d8142a1e7096c1d650f1833a030c0784f9986923e62877c7f708393e6621a8f98a1db08241b84e87869210d474350eb9a7e1ec2874c4830902342a873c8391665404e1a79012a1cb2e9c00a8019002e2b1a871c5a114c201a45a8800ca1c306e405c8174a1bf1dac3e88782a1bb0bfc15850db88460dbc5058a268df31be44bd8a8ea1b3005c54c50d7802e2b3a86aca15144a108a869c1f3059a0ac2868c0b30c7219e2867c839106a326c65090cd900e372a865c33b11ad432601380250002050a863cb6d16ea40045ac50c58a4a1e62861c11d02c143065078e71028542fe2928662a17b082469050bb8c7202e433c50b98a3e198a85bc5fd119942d606c8372a16718cc0688652a16334fc4d350af8ed63ba2856c5f50ced42ae41c88371a4142a606a8146a14f14342bb50a58ffa1072851c76f0eda25b2850c2030581427e3679078a13b18b465b509b990211c4629509994ea3aea84bc9ab15361e0284ac6bb2009424e08e908ea123423412f86910e8241a2847c6b90aa61a32846c25f0ab641a2845c50d0ca9422605080a50505421e28687e90ca2237c6ae508585f60c1413d508389da2a12840c65109fe1e5a83fc50d0f0d41f635b8ffca0f721ac63b5079901a242a83bc407072141d65f486bb201141ce3678ffca0e318b433c506f8c5a26b2836c349086a03641b7506b838a137a834c019002a010a833c0490501419641f905ea0c7212c3cb5061809215ea82fc7f30f2541761098786a0b704145fe505990f21ef282bc3d520530d24814505586e2192e46f864b0f05414e51c89c2a0a3386c5af504f9a1a0dc2826c7f50f29412e318863312d541263f48d5ca08f04740af504581ae2f82821c63d12e1410641e8069156d40fe5e48b851a4d40f61098f04a0771fc46444f05953a1fac3c18f0506e140e63579037823a1a2a81ac63b150940ce120823d1a1d40c630888d2a05f1abc331502d8f2a1e44176822ea05704741d750298866409e107836ca04b18f431d816f1a1d408e32a8371204313fc1038794a03f25d44de501d84c6406e00f81ff1a9d406629e8eb0a02f201c3c95015880e2452809c47f07394046305855ca01f1fd43de500d89061204693500b9232337a804c90f07de0fd45f450078d8e40161fa890ea00705c469050018d8e3fda7ffc91919c53ff6400890a8a8b2a0436d85450db12f0e5e18019002a005c5454ffb943a))))) (q (q (q (ReplayFast.packedGroup 6 0x489458786cd1e6e2cac58d8347077225945a1920112154a963748762a547004c008800f21562c8c93b895915a14a8648c8acaa53f23e41a383b908ea042c1ce50bd841e42f2393c7270a7219da94ed0ab002600440078acf25074a0c591529b95a6240c56d8a390a7a39ac2b8871b0c221d7a79bd225161e1b0479b5299838204ba94bc80312214a560098011001e4a0e4ae8963249f2d3c925c91715a148960098011001e489456790ab1646492c0098011001e489456790ab1646245c927522596360d1c8558b230772004c008800f244a2cbc47c8105252a497406b8699252e2bc453a836f1d2a1c6c3748a0f159239c43649282a52f42ac9408b229d2b18b434c80d71d294a5658d9225165e041447c834721562c8c1dc80130022003c568843f252a1a4c35f86c916562c9c06b862d1d2b476c1b78a07141e240c7388e94a52b003c008801315a20d6409890ab16462594487890b16864a4e40a840a94eb035c34c8a751cf54a0e9418140a5231ba4941c1d50ec548963598f371656035c0988b1b068e42ac59183b906b24a041b79225166e243c485880f08154a060098011001e10fc21791cf15a148963598f371656035c0988359002600440078a0d1a7a4a049128ad0a503283c6ff81312156004c008800f121e242c2058819164e1a8c286865523f718bc8fd527590264a0a76bc6a31dad48968558b23087e2c6c1a383b906b2004c008800f121e242c2059201101e20644018021166e489459351cf923a2a52855c0130022003c8e790ab24fd3b0e31786991cf61c7c76152438426393c1b850ab8022003c0099281168e42ac90bd21715c542ae9408b4723f22d3c855869324ea2cbc34c9242a4eb004c007801124ea2b24948928324454a460098011001e204c91152758d261a8c921d275161d42ae9408b4723f22d3c8559243166d4a2e0a18e9b073d474e12191d2a48700cc01892430f2949a6121853d1f19490e0098011001e201c91150ab8022003c0098031239e4a045a389b7158e47e45a78b1b068e42ac55289e524862a641dd821306e2035c9345243802600440078405251d42ae008800f002600c48e79281168e26dc56391f9169e2c6c9218b0f080e4a2c59390ab16264a3e9449222a51b1b3493a50ab8a1a0d1c5848b0100460eec10987e91aba456c82e876f0eda036406890aaa517101c0098011001e1b3c911928790262452921cb1b0022003c0098031239e4a045a389b7158e0d1c8fc8b4f077a035c9438b3b25162a648ad8ac9100200cc016895716861b24921515b84261fa48ad528b80260044007840510064914911528792ae2d0c9438b13080a4a2640a9244a50f1dac06b83bd068e23cc10982430fa20dc45068a071a7e34643d6894707354a068fc8b4f12aa4a02942c8f3090e04041ce5283806600b431486b10b354a068e780130022003c93fc91d15a149f651f88e5150a37fc4f28ad50caa0dc43bd89069463035c3528b090046397c32a81990b9211244bd8a30a287003c009801115c61b048a14f2595c61c3479251cf801e004400991cf24ee2b4293dc6ad1e6d49e63b58edaa4ef246459f5275880e469a939c0130022003c35986cd0d922cbc5628b2724d714348ed525d802600440078ae30d7e450a8e7cb1f23f22c6c8e78b1724d649745a3526ba3f225545a751cf969e004c008800f239e255456751cfa4d610dc5a7847f069e23cc0098011001e49cc35986bf0d9a2cbc5958ac5020a035c8e75273969e004c008800f244649ac1a7890b086e00cc01780130022003c900866715c5469e017802d234d49c636691a6a4df0e0c2638384a4db28741cf526b877e0ef45a39269a4ce2c3a909d2131435498e3179262a4cf101c6ac52658a7a3d52931c0d723694976017803124b949863548f36a4bf00bc018845b070949761fd8382a4b70c3c1a052598c5e194a92bc6971d7549562e185c51d79494e0cc81951d75494612a84950765493e4b18ad0a49b11dc1cd524b92ba2d3a924c8792149491e6ee8a850eee1942922c02d006248fa921c6290b35490639f809ca47f0cf4154523d907e1e5a91dc889110e027291cc6b31c3948de3de92358f86221413152338ed6090c47b8fd9142a286454e8e31147234fc3bf82810af61eb44168aad863e184455652318eda1dbc4b54343854a0aa41858342a45f084c8ca515b8a1a35741b888df22b53b560098011001e1fec40a8ac31daa2a62916c841167d48ae53a8658a4531aec913c409121d3ca6794905ca44b3b7c56150c3805e00b4861522392ae0082910c76d0ede348290fd1750285487629e80490f92035c34c862d141a281c5078a39120637fc73885791cd6194c6da921b8c221c6c37481d50ec94866364890aa18343041b85201900e480459b52178d7e3cda90aca3f242729047aa4af18c5a1a6406b8af11d89484634c8a7ca41f23e469d520d8a1a482e1098f1ca4131ebc0819032a40f20bc010520590322442901cded0ca148060098011001e1fec40a881315862a648578b26a3ff03648fec50f0a0e34828fdc91b151547e648f8b3e9cd723d473551f78d5219928fac84b109201ea8f9c2430ee20e7c0848970a3e303b41c051ef80ee01d443351ed91ea19ec756cead0f5d12e6121810511ea14f43ee80491eaa29fc5418e31138e287414081450972) (ReplayFast.packedGroup 6 0x2c8c4b18b4700662c9c90b8a31802600440078b1715a201c45918963168e28c41f98a9907d22b1c1fa8ac5076e02745978d59166e18b4589c0d725c900ce007801100262b440388b2312c62d1c4b28b43006600b496f4a31801e00440098ad100e22c8c4b18b4712ca2d0c7478ac714620f3c1e68b0f16261b348a14a318022003c0098ad100e22c8c4b18b471d1e2b1c4ac8b4f12462c7c1a4843f130a2cac4b28b431ab22cdc9009273122901c6007801100262b4404e8b2f1ab22cdc58b8071169e25544ab8b471686465c1f7928f251a2cac7478a99158a18b456383d301ae4b9456480738d924a1a038cb17002600440078073004228c45a383ef1d1e01c2039cb170932003c008801315a202745978d59166e4acc5638b1b159e23ac03883b707d62a643f38213120e2b543f58d65215501c658b8499013a19b40398071001e0ebc491846d09ba45240e08128963702743368b1707de4a346e59289075a4b441d7409d802600440078ae90022003c0098b17013a00845188b470d6637048cf8b229463004c008800f12c24a8c568409d965e356459b8b17005a004c008800f00622c6c570913f158a28c458983eb067a4a24922829f159e1f243ff825516762b0c3b58e5b013a1cdc73b848d09322c7c5a7895515a2497c8a88ac716560f5c483834915aa47ec5424e778022004c0078b1b15c22c5c5188b1307d6396c0168031067a0a7c12a9289159e39dc5688955169e48ec9204e778022004c0078b1b15c22c5c5188b1307d60cf427081d5075e03ec0168031053e095472d809d0e6e4a245678b3b248a1f2489f8ac5165e497c8a88ac716560f5c48380d71ced396e58b8497024a0eba518c013001e00440168b1716362b8489f8ac5165e356459b826d1daa2b3c3f383df1cb62d3c4aa88e714622b4448386a90d62497c56a8b2b164e2b1c54e80d722b5396e0088013001e2c6c5708b170e72126472d92b72476254a518c013001e00440168b1715c244fc56283df1ab22cdc3f38b2f005e25544738ad1120e497c8a08ad5158e2cac54e8ddd0fd6084c06b837106ea238447183490f020b6c5184e5b8022004c0078b1b15c22c5c39c8e5a9dab004c0078011005a2c5c58d8ae1227e2b1459786b324ea0fbc91c8915158e0f4c76f4b1b802600440078ed515a2256458d5143962e0fcc861c81512293b5658b8d59166e004c008800f21862b1448b8b4f12ba2d1c359927524ba389c593890f12162b1c28683b707e6035c76a8a9904264a02861cb17005e00b40098011001e047435a816107ea4a9c5674b2f962e004c008800f0d262cbc587924f159e450c57490c307da4a0a8a1c0130022003c9278acf165e2c3c34b8ae322862b444b191a715c1493e5978b0f0d26401458b4b2f8d262c5c0098011001e2cbc59586990d461a945748ac9168e49d48cf8dc115c1467e0098011001e00844b2895f249d2cbe3498b1700260044007919f15a249845a3927b232e2cbc4858b230d3a2594564881316854986007801100261a7c9308ae8a5032a944f2928106e9469e58b80130022003c8cb8acf0d3e2c3c1f691a6a33f1a4c386919ea5db012483085e90aed4bae0e38128a5d322ec3b252e78ffe3652972c7e90a1a37c48ad52e3842a0dd296ecd59006600b496e52e18fa214f428690faa5bf18a48f552dd8b26165c314881ca58b012496252db885e0d2458552b7962e004404b8125256d4b6609283b4a5af11140698374a5ab205c922528f80260044007928ea5a70c2c27051a78d82469a964c63525914b4658b80730022003c09483ab012e070413284e10ff60d02950c49702513b7e6ac8b370022003c0098e8f158e2c9c58b928d158a465c595850d01ae3b7c5518aa51bfe279432c86550dd2238c317862d06e22a2c57482130e5e1acc58986890ebe4b042fe855e9dbf004c0078011251a2b147478ac7162e465c59580d71ab22cdc28687c91daa00848ad8b1325822b0c76f92a115a1456e109915b11c23572967c1c109c14b36281876d0f054b2e5808023069a0d2c4b552c98e3e19e2963c62111994b1629b8576a58703ec23783aea5832c5c0168031235f200c8d74b3b962e23a44738b3b169e12647af52b98c5a19ea91ec3ed023a373a74cc11d0d6a3a0a6acc0130022003c6ac8acf1d322b444b0923d16854a8e4ad92a29ab33a646ac504d83da1d9a6acc0130022003c9608021209a2c5c56892b912ca255c4078ae1169e0fbc6e08d5909321acc1d683af04ca025c09452c1806600c44038794a57f0c5c132504d806600c482652bd8632099295dcb17005e00c41f48382a57300cc0188794a56f09941da523da47a2cfa95ac6831a614ace58b802f00620f8c1c152b183c61d82957c0d7158907c60fc81f106d93a6674c8b3ea55b3b7433d52ab86a618cc54245e98bd2185293bc5011a4149069208952a47b00cc018923ca437012450a8a191436377451c8e7114823af48308145243641c273ec1d51cf942ae4918a94963747e45a74b1796362c5c8558b2300e601c401780130022003c018838524ee2b44235895912462d3a920c73d24814aa634c8ec4a54f2574951c917169d4a76403890aa04f18bc3768652887b10f481352258ffe1efa7fdc8e504863fea79bc96700412c6e9518b4f122e004c008800f15a242ac591843f253a)) (q (ReplayFast.packedGroup 6 0x1d945db871b12fe2f7c4ab8bd3013e235c46a882d15ce2f2c4508e6b107e29ec5e38a9d0ed61f3c7394b53938e050a4bfc71b0c5a1a6495b8b5312fe2eac7628a7b14fe377469f86511cf613fc2868ba7178e3b645e58ef90fea2f4c48689651da53b6629e8ed90f92201c4078bd31746090c8f488a90f613b663ca890d04560edc1fd8ba309722eca4bfc62d0d3225fc5d9896517a63be45e58b031cd62f1c53d88071bba243473d8ed896a702bc05688f511f22f2c5d5897f176625945e988811ded2c1e3fa890c813f1f2495188f1173e1a645a9809f160e1b2440388150ff62edc5e38ba317964b8429e912714a12a5e1e180d7087e0d1c69a8d3a8e5712f454b872aa5e3035c1ba52ef82061ca433c52dd87d63d7a856c5f721594b561128384a5971fbc20bc04907b2105a951cbbf25964a8c5eb52d1840e09fa965cee717b6371c4aa8bdea583081c6ad4d3b88ee34ea681c7f91a054afe1e991daa5770e0c0608d5885270ed414983aea56f0234045808f0dda1ccc5e152b38e36240c7354d23815e02b4691406191ee0182957c3bb16154a9e54e8a7a9df3220477c52a38d6606d26e3cbbf0e72371a94aca85142a34ea876c34b21d94a3e0b28163018204ba946c0ed0cc94a262cc91d70b354a0e1f18380a5030cf44674e4f8fd2084c7278b5e8f3f20543cf467591f2238c33a527b87624afc1d75279835637dc93ac01d01e549761c1837f03524972939c37f24c3114c22a807aa4bf0e0c1bf87930f2a06a42ef925d85de01ea904c8031bad449e6af8903224e19dc33e887111be18dc31c9208a24f357c4819126a4a70ffc2008052a49f0c6c2598099113d491634e9018a4831ab4331523b8bc206b403d50438c76410a916c6e7125206fc0cd8182a42f220c39b860ea40318bc3508b2ea3f724fc334878f070947e654f8a0b23eb470c3c151bb8c521af43af51a98ffe469e12b87be9d4f20dc753519f9756005c00a801915b145560e78126a2a30cf446b51498dfe47da8a1d12518fe2574677512592aa258c640510b805600a43c350ab961a2e744cd50918ef2470a846c1cd024d2b165cf8017003200545625069868e23e493c4fc7868e0ee41cd4fbf839a04a27d0c1a901e13d3e7a588f907360e74121810517e93d2e6568c5b11ee4492792c58d1bed139e2868e6c88c7139c885400f801e118a76fc00f22a93b5600791a88917003c2454ebf801e47d2747c00f237539060078e409cfb003c8464e77801e41a272dc00f2121381e0078fc68127003c0494091801e0242020c00f0081025600780948087003c0214dfb801e3efa022c00f00892dee0078b7a9b9b003c7a74861801e21826d1c00f1b9935ae0078fa09ab3003c7a54d51801e37ea697c00f1ad5347e0078e069a2b003c6a84b4f801e34ba03dc00f00f52d1e0078d14968702bc0558ebe80c30eec0304b3f8bbe14aa59dc5d10b612cde16f82c0965f2a1456a89069657116c2668b1e964f068c26f4b23922e24742594b1f83460e0258bc381070a0ffc1184b0f8a1e141c68f47c190f21f02584c6290ffa16522f9c67b0be619e204ecd5b16660272567c241210a1eb2563c6791cfa0502251c211013b082c69040718c5a1954109802d0a0e0dc41ba88e1069a494c3c0897105b6265a019c00f008601041a3834915b2128c54a402d841a0d2c1b840238932004e1f583b2802304140a0400f801e00440098b17006600b48fc8b4f161e2b3c951895d16862b8401183eb25a9008e008800f002600cc8fc8b4f161e2b3c4ae8ae124be2b1c01692a3168618a46ac8b3700e22b0c3e6876b013a23c43368b2f15320f546d98adb15a634fc481802325ba14cc7be87ab0ebe251438687030cee2cac3178a8a804700440078013006647e45a78b0f159e2574570925f158e356459b807115861f3459783d51b662b5454e8eff0426437c2e587eb1bba00b404e8b0900461af43658b2b158a035c283837106ea4b2c92982db13252c3e0168b17002600440078b0f15c22c6e3648dc0961f47e45a7802d12be2d0c580c813243101c60168071005a00cc9518b430ffa2c0443c8b3e960300cc01692a3168618a491688cc80e32d1c018c6c91ff900b6019800f002600447928b271ab22cdc0098011001e01c456787e5013a23ac286862d00662cbc58b802d076e241c56a8ddd0caa4a54570925f07da4abc563402d8066004c008800f00e22b3c01692a7164500b60098011001e01c45678d59166e1f9404e88eb0a1a18b40198b2f24be245c5638b4f005a2b141eb80d7120e00be5118654805b004400780130066497c5638071159e4a8c5a18d59166e1f9404e88eb165e00bc01681eb02b603ec0188a9907aa368c5804031962e00b4018833d053e0eac2704b019ab22cdc0098011001e01c456787e5013a23ac286862d006624b45978b010046084c1ea905d259a3574972890711c21dbc06880d915aa2b4c4ba924712062a3c2e692c90df501c658b8071161e28c6366900480e30044007801325762b1c6ac8b370a1a02743168b2f01ae19540388a9907a64b92038ca731a7a29b46af8b171ab22cdc286809d0026004400792c107e62b0c486876b0a7a23d43e788150efe1eac45280208067004c008800f15a201c45918963168e00cc35f86c9165628c459340338022003c0098ad100e2) (ReplayFast.packedGroup 6 0x3040934e8988ee11fc63f89b718d1044608890de896f0eec12188f70fa21dac109878315362a946af8d19027e279405687af07360e7c567827b06da0dc42fa81bb05a612dc0ca899f1d114e5618c8262a237446c33d53938cca19a435e852aa72301ac385870f00f54e3e00d8d7307d203045b3538d80d6005c00a801915294e2e18982c0a713450c675538798aa2574633538580d6149485f87910f2a2e1c2f082ed00f54e0e202890ea703090c3ee87aea1871014861537f8c0613ec2d8537d90061efa6cfc8051b3d4dee09183b4a6f3087c7e25377812e026c2ae9375803a04a298cc1c72631485e2ad8621242d4dce0d181eca6e3255461b536f8fe61efa9b6c6a10fca14342b8536b8fee1efa9b4c54f0d114bfe40b92fea6cf0f2c60f5365869e3cfa9b1c243048a085a9b0c1eb0ecd4d7e4f98992a6bb205c46b535b8676138a9acc1d10ec94d5e5118906a6ab01ac46788cd0676189c6d18d1f127d4d4e0908090a6a32bac5388ebca69f20b430888cc825b04b414ec06b053a014a1d1c47f069e0e8a9a6c62b0ebd4d2e0f18762a693224c43f932ea68f256461c42dd85ba0cfa9a2c06b0eaa07a46b588d2a68709547024de5809237929a0c95718654cfe12982a4a67b1acc344533b84c21efa99cc47f266f2a1457a894aa66b18241c5533380d61b244ac8957184630cc4098629250e101c202805302594cc628686950c5a1dac735932b14f54cbe619895718714cb6286869511e218b43b5853d0f9e4cac53d8aa91cd625143d5532b953a37743bf892f0ca14ca603588130c521b24943875f080e101402991eb0b3213dc6e953278a1a14f43e7836aa64b13343b353238c5a1a54729532198420d3c60f531f98ca317c6028c61175a30ec5b48060a63b317c1098c04971f2e3c601531b87720f346015319818a060a98bc7cf0f96323a98ac06b002a3b52989c76b26253c363b58f0ca6271eac3e887cb182d4c4608d868aa61f09541d6530d893a129463f842f18d14c2e1a3862d020a035c34c83bd241e285450d8ddd1ce2290432986e9158d34d669a920ea61334ac5af530780d6005c00c801515a1158e2b193058b2e16642eb852ea60707346a5530180a20aa297fc051054d4bf618c8e76a36b04943454e7780d639da030c82f00c112e634e84b89e2318bc8da4d3b878634ea578c34715e1226e1de8f109133226404d889a8a8b18d42a251338c5e44ca7f5c4ef1fd5456e3f4915a894700a42514b0f80522c3a25cc3c10971479e01e91e6a36b0d248da5033807640ca69dc8f11a754b8634c92e0a4c70d249314af1877a2bc281fcb39207d4bbe47892eea49b23cc9264f1191f23c4296dc3cd25b51c9e4788726887b0f3421e519190a64642898c7e322613f2e3f88fca9f9f23e47e750e78fa2439a8d4c88523514b2647892c8a2f723ac8bd52fb91161f1a928c3eb24a14be63549140a2270b3c88950a186224282045c60301152cde1008b36a5ef13fc2c852f58b2e17f42cd4ac380d6005c00a801915852b860358017002a00645704d679ace2dea975c0c525d52dee03580150032005c5bd52f39832096466b438b80d60e2a73bc0171ced4ade1178796a547271c53b51d787ea2d528e2c80d1b953e4e1a7839e9ec711fc7ec4f09803608946ac4ef9887e3bde1dc8f089dcf032c1b84ed980920f641414ed383fe1f0a74bc1ff24f539ee08e83e7076139e600d80f09c6f012471b8ef09ce7356495d801b24f5399600e81829b8f201c6d34d2381ae0ef41b74d1d81da0ff41c14bdf88ee3f1a5edc2d705a609ea33ac6751d892f5e3d8834717a749b45584bcf8776084c82e8d0d1e3d2f2e10082309757377454e8baa978f09441d64bbf803603da5ddc3fd0d8a03b47d34bb7953a1fac8e24bb3803607fc6ac4bab9f2619425d3c01f0a5d2e8e1f4890c973f0d1c1cf4b43803e1572599c4991c092cb64408b2c95cf0e7c73c827e9427400470e80f093c30074078497f8d863ff2147c12924f506d64f0824c825b47ac8eb8598815f048c06340ad8ed61eb2055c1ff0461027e4198992811f1fb4685408d85520a9c0ff8234811713ec2af406f8c6a1c7c735406d8a7a3d8a035c12d00de2eec7738bdb015e02ac046808b011e06d434986bf0d821aa435e8bd7173e2efc5db895512c623ac4b08bdf17662f4c732809f120e2b4c4818b430eca2f0c38d8635015a02ac036806b1d8a19e45d580fb09323924491846d09bd027e05780ad142501be7738bdb013e01bc5ef8955036a1b345eb41fb8dea1424328406f813e3b9c5ed81b50d9a2f5c037896117a501be77380af015a01b4037828f03f62f2c44087f311a6247c43341fb95ce027c0da86cb176e371c34981fb12fd2b9e7738bdb015e02ac37492b70ec925fe05680af11a620b43168e53179e2f1a04fc63f1dce2f6c05692a30cda06d404f8bd70da225844aa8bd317be25fc5e587fd110234224bfcb9f1dce2f6c04f8bd712aa2f7c4b18bb31cca25845e992a311d618fc0da866d0da21a64046808b011e25fc3e488091a3a205c4838bc717462b546918a9d1bba356c3bf8b330416141c2878e97204e3aec5e186e9168525fe7738bdb013e2f5c4aa8bdf12c22f4c31f81b5254619b436880ad03f6342204fc1b5254618b45cf86991dce2f6c05780ad01560234047812d0d92))) (q (q (ReplayFast.packedGroup 6 0x32dc4748cdb13863ffca1e544591ce3ffaa21c38b07c6125498a83b0a87b33bc8a18961092e1254674943d0ab6510600b9432a87b50f4348543f84be2b32a1ec3ab280e1f1a58fd4350f8d270e473819b1daa23a466d88eb196e2c7c4e1543599c64ece447888d26292c7ea1a93b30d221a24091940719d2259c4b08c8119de0f8c58f54079106221498a53b38ab61eec1da83ad262a0f8c44292919902259c67449c391ce3b540cd8bff11d632dc4748cdb286a503460e83df13860ed41d687c70f7e03ec1f185330d0a154c3e48c81192a1a9c024914312ce33a43f98cd12522329c97c870d26e61d8a948c8db0a1a15dc5298a591bba271c32892910289270e5ff9435283e098498a8e7d04be048c56694070d120ea411c940d183a0f7c4e18ce912ce25846408cef163f116c6bc86a9163e03ca4e1c6890d261ef43e480fb183a2ffc85287f3192a2d9c02480c92766050c2fd89c31c620a0413f831f040e49744695435a81a025c0928e19076a218c3458691190215643dc87bb159a450c4b38ce928521d5c3ae862703a6003c0bb8d2f127d50a646a88cd05d20cfa76aced5285204947249435286f247c63c5435a86a50daa1dc9db132d50e63a381250f761a42a1bc96712c6245c67354359daa50a43a384a911d2245c4b1895311023362a14c8eb28163b5425488eb11d232b44b18c711c32073ca1389611961509e4408952a81b0f947af4ed591d63b54724940d2852129c76a8e490e72509ca188691286715642ad8015008950c612f8017112a3ed2a13c8e9284e31daa17c1a503d9509e474942695d3006400a801715d150b61f293f8a8571a442ad8b7aa8533b5472488e9076a508c63b9427922e50964b18cd8a847098473b8f9f912a3e7aa0fc2611cfa1a42a0cc88725f9501e2d1860f0bae13f2826d41f12a53b56a03812303361ce4a0c941f1246254c2538499074e3b54310904d122e508c1c082eb08d606940d68764a8474dcc3b387650d5250860d580f2a09b4aec1c186a901de4132a0fc889110e3b522f4c5770bd215eaa0cc8e92832335448b896119b14c3e1f2930ea833501c7eb94190f8e156c3439315094e254aa0dd41b03564e44079541ba83603cca0ec07b0a4e198aa0dc077034618ac3b054199fae501c09183ab04c23b543a28952a82f3564079807504610abe157827aa82b1efc1308d66a8270b941a054118bfa1572a06d40d18e1503e36093910cc950364b1940b922e32d272dc2250705066e0cd8e5b023a501aa04c261094e0eb27ebc895112e4c52250c05702c5066e72d84a107ce0ec413083af0952066c12f80430716155c7eb940791d64f9a7ebcfd70d21128647488eb195a396c1f3902b0952129c561874505131ad481b419b9cb612841f3801b022a03841d883af0952501c93d80c703360a241c154079cb612841f3811507620ebc254838b04b20384063819b280e154402b540781c2045406383e707620ebc254838b112a096400d819b00ae1ef43fb8b668337056c0cd8921030d396e25083e711d2239c4758cb719b640ac73d811d04c2096412f94050086038484980c700ae07240ad8e5b096207940c3540591ce23a466d88eb196e04742ac940489430f9c47488e711d6248c65b8cdb205639ec25082611cfa0474a02c6b50d19500e66d8c1d18722ebc6685401880607ac0af53ff8f9a0efc48353fd8c5a23c476d525586160d028a2c8b1126d396692a9144963f39641f18b1ea7f703a41c053f984b20ec29fbc6cb1cf604748158fbd146a0e2a9fac6ed0dbd4fce22c845700f54fc6075807aa7df0fd41f98052a7db1ab434453eb97ee0f7463c51c18ed247043af53e98d8639ba9f3c91f195d4f9617082c4a7c70fec4c253e18e1e35aa9efc21d06fd4f765af876b1a5540463df90110f854f6e0298592857f0afc00b53d9923232ba9ebca2708414f5612f825110454f4e227844d00f54f463fb8d66a79f12341d653cd8a7a1c7c64353cb8a7a3b6a9e4c3c106a208ec92653c78c521ac43468599022e014a9e2d3c518221f6c66353c58f9a1f9c609523b999e1f9c60d406b80d648ea929c06b24a54976035925ca4e701ac939525f80d6497a007c06b001d3b7e0358ede9dab01ac76a448b80d6122a75fc06b1d7d3a3e0358e8e9c8301ac7204e7d80d639f272dc06b1cb5381e0358e06802f01ac00b401580d6005200cc06b00313f5e0358fd69b9b01ac6e6486180d621827a9c06b1ea5368e0358da29ad701ac6b54de980d637a26a8c06b1aa134be0358d2e9a3f01ac68f4d5580d6355268ac06b1a29014e035805280ab01ac02a4d4b80d6352a03dc06b00f52d1e0358b46a7871f3410a8d5b05b60db29e0c7fd11064efe2a887c4a77b01ac73b80150032005c02287c4965b220459687bd0aa20e2a9ddc76b0f9a1dfa9dcc6af0ccd4ede0d291f0927b1a6c49e424d91d223b412653b585d608d29d9c0c10252010434484fd0cbe14c403b80f2a7630fc481553af85da0e1286bc06b0032435a9d6c6090c1a3ada9d5c06b1b9a21929d4c06b045647243ca85df24b94e9e674847718f54e9647b8d5f1a324e04470839ea7471d8c3b385d90c5549860359260a74303a41fc8380a73f1a2434886b9024d4366035801921b14c0e03583b10f864c0c3df539d923e334a9cdc96112c631ea9ccc68b272f) (ReplayFast.packedGroup 6 0x24743318c6b09fe10bc1b78a0d1a7a3bf460e825902ae24fc41688510efe33420abc7ff0352119417382eb05460a846cf815700a93bf661c88dd01923204635842f06de283469e88d91ea624fc0d4846505d6417c77e8cd09ea7237446c882d10a2490c6684b5384b20fac3ff8b52826f239c4748cdb11d632dc09b811d1387424c1f6913f27f2015a09bc8eb11ce32dc354824d11d2336c0cd89c3026e09641f58f531afa4b741d8801b039a12540788017034606ac39b87629ea700742ac80f10d121f0c03b81a303561cdc3ff8ed58c561da26bec3b102462b3209bc8e717fe066c4758cb711d2336c12689c3192a307402486a90192240447f88fd1872237446c81371ea61fcc668821306e235f476a8a0d01f627a45298d3d0d1a3f2c3c085330f6a0c7c41690310af13d4e3548a2f1ea61efc43c8ce29ea7098412f8e771dbe46d209bc8e717fe066c4758cb711d2336c12689c3192a307402486a90192240447f88fd187223ec674896119de2464386866309fe3d4c86d823904c2097c09b8edf159a048c34550db8f861efc299855b0aee227c52c8495138e43d41da4f53904a1e2477dc527163f347c49f49c38aa635a477d812502461cdc98a8fa101e2098424a8d9f0f861f1c03a81a309be1ff492d424d91ce23a466d88eb196e093460e825913862c7c97c8cef12c233a435487ff067a38b48238d9f00a92d4e98192dc963f4be48a149c391ce23a466d824d183a0964480819b187223ac65b88dd194e130c2098acd0246031c9bd93f902ce11bc1f883eb17fe32048a180d7123a31ac21790da8827239c65388e919b609644758cb71b3e104c668821f8ff2087c6a7441391ce23a466d88eb196e09646cf8c95120223fc0cd8c3911ba236c28689c301f604740928bff01ae195453b89c713ca05041b784c119024b7424a93150ab6104c3e349c391ce23a466d890111fe066c61c88dd11b64fe443183f107d62ffc64080d712ce19546748a770ffe279475a8d9506de3d4c2178c6a8987239c4748cdb04b223ac65b801f0ab21f1c3e187ff19d2259c64084130d22512c0094413824a50d2126c90111fe23f40cd88e7187223a466d88eb196e09b420980fb023a04940918bff00a6093411c83ab0752098412f8e771cfa2b342618cd1163e329c06b8b53138542a64b08ce896a7236c27f85190caa325453b804916a5270e13688e717322f740cd8c3911d2336c5a6902d09fa1fdc3f985ad192a33a4662896113863a4e677891d18d52c7e28f86858d52199a261c8d90426130c54e878309fe13f42d78ce2898727044f4827f04f6012418f8c950d0a329c06b814103aa130c2708c808d0b3bec35585ff0151093647388eb196e104c08e8bff024623a466d812501f6240447f88fd1732066c61c8b4d11b62c7c67494070f8e1efc85285330ab6156434287f3192a4c545668cd100920bcc0f782131626329c6be80cb1daa27a4529827f0aee09342818e929dab2374715c8d91e0935f646e90c0963f239c4758cb7082604745ff88e919b6049407d890111fe066c61c88db12c233bc97c8ca701ae2c7c66892e5192a338c2a993b30f8d2c7e4738b9917ba066c61c88e919b62d344758cb7123624746628c6b138632542a98d7c9387035c48088ff11ba236c0248143138237743f586530caa3a1c81490ed0dd614044c9896b02e202fa209c26d11ce23a466d88eb196e066c47d89c3163e3b5420983b104c2097c76f8e2b15993b5647388e919b623ac65b8ed504be218c24b8495002e156c85486909dab239c4e188e919b623ac65b8acd0ab21a4476a944e826f236427f851f026d3b5647588e7196e125c24a8737003104de6688213026e09fa58fc8e711d2336c4758cb72126015c58f83ed07625014a1f4b1f9902450c4b38ce90d6a1a2c346815d0e6e1cec2ac81e70eaa2b346978863002e512418688d2938709b447388e919b623ac65b801b018e270c84980570d6a3a64345868d02ba072ca1981e704c2061c24f937a9387006c13688e711d2336c4758cb70336270c58f937b039212546c8c01528661cdca234b1f91ce066c4758cb711d2336c5ff801d120223fc47e8c3911ba236c11c8b1f0d22154c3dc8c951b22329c06b8e3725ca081c6a78cd0963f098400d8ede938723ec20983af076207241308edf283d066e47488e711d63b5465b8cdb1386066c58f855b289a50f4a229142a89b1a1ca274b1f9daa239c47488eb196e270ca2681cf163e1cdc98a4b1f99b6098458f544d91ce23a476a8cdb11d632dc0cd944d1386513e1da82611dbd513676a89c303a251341c588e711d61cdc65b544d91ce3b544e1819b289623a43e38cdaa8970744306831b239b005400c8acc8337270c47388e91daa336c4758cb704be066ca16940d0d0e42a6a2487c68337239c4748ed519b6097c4e188eb196e066c5ff88fb183a42a4a258c950d4e0124a2685330ab61a0434383b50762074400b8313040a081c112837b19a2513c5518d7f0aee13fc28691cca89f23643c18d5d09fe4732a26c25f1d6a1f1c306944910c6073c98a94071f8a0894412544b91ce3b544758cb711d2336c12f89c30aa61f1ca248863039e50d2a24c60d03a20c6c00b50a98f921fc475a8553192907660ec90a8a88f048c3485443866e0b12a1ec4972885270e4758ed511ce)) (q (ReplayFast.packedGroup 6 0x52ae6718ce12953255ca3d54a797263382a46cce3288733849eac95719b9208e0a988230f1a163c44cc9251e4d208e0a988990b1616042c6801f09fe14bc234882300ee163c03c801b03061b9c49293d5002e0c3418d891b288612b4a4688191c3a08daa51c8ef11e63122a46c0171f863cac10387c90e5e234c40e8c9f043a52346678cd112aa3332a46cf570f062a6ca468c311e6626aca48862d12b632caa46ccef215233b2a21c31b1f86246c1868495288608dc40c9388a887087471388d310394f5600d81830e661b9a44cc01f0a5a14a43c685d10b1f163c411c1d103921b9a2c7c01707160c4c10241539252226449081530b1a163c2c085250a42249404c809b096612c404d80990036199416288230e62199434493d51b8246ec40e53d5803609441f583b12886086c9f88128a75b526c077822100f5208e75b93ad0c0e1b9a162c19d0305054e4948921113252343c68731124a026404d84b3058a12c400d94a7232e208c9ea94a307d60ec402a814b02a61992a53c09b013212c43108765245a133ca52c60711a5528e41193d507d6510e1029443053d0b1604d80990036249412f8205275a0b1403a81830dce180c3038eb6a91b0264494801f003614ac03b85d1291952861a48484979f10dc5e74899803e22642d285fb0c0a51bc294549f8d2e32baa4ec16102c6068c07b549381ea524c6595491994218b4658548f8c5a32ba44cc9292922026404d89210966523c3988898a9374fcca4cc3e306fd525662d862d18b12266a4a8099003e006c49286e71132060c03b85290b02162c30754978b1a160434454958f1a026c00f89250fee097c294820500f20b12a47c9292922007c40485290132006ca47549381ea23d466b549192520264234801b003e14bca47c077291b060c39886e6a9172a7c66494899e56521e3c18c3128f3084c60a4f57a8f23d5c65b548587f247c29c4d4492711520e6678b9517b2336460d8c51186e12de1a384b6a9032f745cc8c1d19a2336c61c806118a551fe29e8c8ca8fb335429e8c8e9eaf23bc7ab4f2b9e563322a3dcce912b231eaa3cc8f51ead51de1bf838507fa03caa3ad47511f223dc6565475988623d46245473868e0e6aa38c58b28df16343af546d81ea313c47c8cb2a8d71624a34c5d70a51519e688839aa8cb071c062812e874723cc1d15463924a3382a30ccd90dda32ea6a6c7fb1a99517e29e862d0ae235fc51f545d80ee01e4236545b84260f3413f545990122722a2bc47b08fa342a71dc0f507ae38eaa2ac73b0e6e473600b91cca8a7175c2ee8768a8a30cc4a27c49509c1513619e87ff054d19d653d8a150ce9512e43e887f26295126892944798fa256467654459d7a19443178ca8a7f701ec9f993faa67f087499f54418bba4fca6c1c6291b0550fe5f2869f188550e640593a8a86b1af40cd543186ae26aaa02c227070d490e344868b0ab6046c98a503192c23142801c73912a5254607693b891db1fe43df48e782da400a07ac8ed01ea239c629891f01ea25426bec31704c525464768c4a920305249cb48eb923e312a0cdc7f7270903d60cd88eb27ce03d20cdc19b01ea23fe47488fd094e12a44a7942b28620eac56648fd92a635f41da9439283d23a63a3874512a225345bd8261076a23f43438fc28337490c0cd88e9185e240460983d511d632b407a88ff05122fd448b8cd912c6258463b8cd5093236244a99031110e327456181251c2d4f1e35a868aa77f0fb41d9490191d224049ce80f4a5b31aac9b4525b8d521a22921c8e901ea23ac39c8caca44b015414f50f58cce2e1c07850db923e30c2818c9232061424e198829ea0633184931892119753cde44a93be9203096407a88eb2062240479b89530f8e1a1c1da4f3784b235f41da490184b2129c24c84a9286250cc4808f530f8e225400c8f3715c140c612c90311ea632c2818c96128153f5e08c83b29ea722049124efd81ae31547888c7e9b2315640224d7d824a3f5a566c15711fa129ca1992fb12021f1c44a89c380322b2a480d4470e8a005247ec157076a4dec7eb846581f20102126c6a50d422faa0abc4a925b104de2ad8497092a510207cc5590f8d03d647388e919b623ac65b819b049a04dc0ab8ce912ce320407a801b0246119426180f900ea068c0d488fd0682137c24b8d9091fb098424a937a81eb03d407b811d21261ad40f5807703561a2c209c7690e6e18aa0abc137049a240447f88e711d2336c4758cb70336055c8a1841301ea03dc84983ed03d644fc0d484e3067a015a209c0c911b6006c00e812308ca03e403a84c30826154c3fe93c689870fac9fc4413992a329c61c8c1d045e4b942098cd088cb048c4e1415791ce04dc653824d0192240447f819b187223a466d88eb196e237446d81570dd206ac32980f701f229dc00e8123212627941b88207082633441098c1d07e24fe2209c7f31a9d055e4738137194e0934064890111fe23f40cd8c3911d2336c4758cb711ba236c0ab8c1d1ea624fc21681a906de03dc07c8a0d141e006c8498d3d1bfe32548ad865519a213fc3f9902c82af239c09b824d11d2336c4758cb7033609643ff84c308262b346be937b07e203e40d181a9127e1efca2592e8826f0934064890111fa066c4738c3911d2336c4758cb711ba236409b8c812286259c67486a90e1a) (q (ReplayFast.packedGroup 6 0x54a147c65b1e49054e14781532a1e0b1c40387032919444660e8c39221e2ffa163d50f22220b1c0a9870310460744398874d295e0062a8bc95d12b631eaa88c70500f5543e39982c6a223054c37f82c702a60a3c3c685dd1bee444440487332a1d4236652862d19690b1e490891b058e523274cca311ce50e9e1c2837f07ce03ca163d51102a6007448d8921051e147c28c84f70f1a177437484ff0f92202c3f988070e0a0b1c25683a71d321a2434886b521193a66a648cdf1fb63a646528c93196a1a54a844e99a2fa255486443a7a4de4fcc07983f906fd0b1e382807b29921ba4a8b82c70d261d643ab83a719be45f46528cb518363a6461b517d92aa32dc61c8c1d194e3a661ea9508874f52bca648e990d2207341d384b10676138c216951b22fa31a46528c1b186e2ff41ea8349120e350c887551b9946319c60c8bfb186a035c1e98349245545f64aa8c6b19b62ffc61c8c95194e035c1eb917d1c750b1e00f93890676125424b82c700320bc4310951989961d9aa8bd49b271152fe04c94beaa2b0f941c1551182a61bfca88551398b604145f35511851e1e340a985dd1bee444440489212a1f1c0c411550d8d4a1a5c5f75509a6ae3af29cdd509273633944b28c7caa1730dc9858bfcaa1331fc675896719cd540e1f38382851f249414754d5886e10c461154cda7e60e02a5fc09b09650a3e0a986ff051d52de00c8017299952ce3e38f2a851f054c381828e88d318b478e428f82a617742988dd3297613fc490828f03a253543e495031026200467194b319c23caca5391cb12ae12543978c6519965244626834f23790a3e0a985dd08d252dca5d8dd30a62163449094bf2a121a244908823003e00743fe88172a16228404c84b109661d9c9b084cd051d542e307801903861d9aa5fc1530bba14c42c694bb124252fca84c81319c2472ca83c767099a243aa5fc921297e208a0a9c92502a554169308384a9035204674517d869245f2a81c30d0636234c4115501988e0f2c5f941539236054aa7fccd310d63372781d3f31e0553f68c0807aa153323460a8cd3195e42a45fb41539242054ca6b94fb900e5232a7cd3d519c553c607a94ad19d9536e3f98822a9b31a6c34b8c82a193432465354cf8ba213e429448239f8633bc4118cea9e97310c7a58c0ca96b4fcc1c2547b98ce30d41a48422a63b52d48e5d47b2952472a864cc950d2a32da854c53d21f52c3695d83b0903743245864673869210bc211458199de23bc66c41c9813612aa0a9c9291236072414d8153124253a4339881b0966493c04d831729b21cbc2c090a90d7e1f1c48784052996162c40f481b85361254a67881a904b4c74610481b892a0a6c8cb94df29e21634360882522421b9ca6d84c3103553c614d91491e4f3c9c2fd875ea9bf1aa4a755149a9e21b9a339d4e91242072414d84ff0f924524259809b06360c5c18694d911a65384397875529be535c40a86650192387448783b719c23324a448aa513ca30c4799867306de10dc98e54d79242535aa7bc95519c153ce62983bf187153c61628664a29353a414d8153092a533c0e494e9232e1254490829b0f9246ec89086e7058a45848a486930d825314a788821067a0faca79876511a648b42658869018a0e041d8823919c651bc6678c3719d633645fe8c93015a375471d54f58a7a0daaa79c5d70c42006429554f1a9e21d9491684cf002a220c46954f1917e18845bd54ef87c62d9aa76c3bf189553ae3458689262a048c2aa80448b031604a6e54e99242539e67094e599c6538e4ac8c78a9c31d4446954df8ffa537a14dc0990535536604d8f2729b21b9aa6fc7c729bb13dc2ae54db818a04a2a6cc1c9012e0b1433289210d7e535e67194d199c251be4aa8cde99fb18b47584cf3802a00820e4c92903911b963728c4f077231f2372ccf319f90726a5d946f03922dfc2c686e50ebd51bea3784690dce054ca6854d58e620062a69c53d27f953460e894cf8e620064a66c0151595531607a94c519d9532607a8cd711de33b2162c0c3058953164788cb2890b121451588e4a9872594638546f862e0c6c04b94bb296e248448d87c7298652fca62946f0e361cbca64858d121e532e2668768a9931f246708cdd12ae531e6688ca7192a336c9988cb6a8df52ec23486e728de2dfaa62c91b124252aaa61c91b124252fc8544fc39f8633b44ab8ce4a98324849c454bf86360c34a5d88d2a97b32343508c9e96ff14b4298801d16fd52ee2c585d70a6152e603b807908d552de2c084f70a59054e4948152a96b33bc673895f18fd52c6a518c5311ee336a10dc22105e1054e0a9829b002e0c4c1c5821b0f1a0812934ccd5182e323c6268bf924d232c2854ccdf113322647e1c95521512266677882392b6339a340c6810ab90a6e0e881c911321b9a10dc92512420c4c18b882300360a6c2c6820504362064332890f06f608dc03a8a1301e20fd4256458f874e243a10dc823062e0c4c14d858d040a14842c58fc312420c3418d891b2712234c40e821b0ed207a403d429b9f86054c793830d0636208c00f852b0bae163ca5888d3103e0a6c4c254b391de334aa58c30d0636234c40d4fc3863652c42c08fc2a963054c793831b012e007c00d852b00ee060c3738fc30e5e1572a57c30d0636234aa56c0f511e6313a411c9291045) (ReplayFast.packedGroup 6 0x337c1db83af1fb511a679594c922fa328c60c8ccd196630d41098468a2fb45f4adb55c598fa10fc61a55c383824e8aae0cf2f213556fe7de9576a30f1c143ac918700f556f607a8cd711ee313aac7d09d2b1d56eea7f8ce2ab731d6c26f55b7994a542465a55b59816090c620547fa8fe1ec2ad9c76b049556c64438952a45b0114020868e96ff1fd440085308dc7201c40985308a5b1bfc0c1426798ae30246458c3f1e8a31b20cfc6e30307054c133801d09f2535c48d852d16fe248449486e7245a1d942c585d70c5602640c1931d033e24243b14b7f89f224a43738807102656c45bf94bb037d56c627c801d245a1afc3b155af8c1a227aad6c80100ad14b6296892512425232ad5cca1196231345788bf8aa2f30c482e8c149ab333246468c15195e30c464f8bf70c5a569c58942b5a7a60ad403d4a13866a137a296c91b04ce1cd4492815329ae24843fd872f102a204c403871b003e00743e48929142614c403c82310a5a242436687531ab2517467195172b5514b629884ff28a6531c7ab852c9427248400e86bf0cca284c3b488cb2b5a539a296c1eb1c3a37042964a13803a199448781a3142605540f6452d99c64c8429655ad964e284aa63d5ab298e33baad5cce112b231d46378c7118ee4cc463655a9ab4e32143518beeab4f1a5434c8bea8a5b3cac29695a5290e2a6c55189ab1bfe327c31686410c8a321476b8beeab4b322464d86a317e514b679595a50a5a521aad2cc89193632aca698cc6ab470f941c055a1994618b46594e9198823a445f655178e62137c19a8018a523545c9484cfd8a7a1a5467e559f984e084c605559b95a6240cacd8c8caacf10fc77442b5856a559aacec96318f1566e64f8cd3195e52f4accc62d1cd553b6a768c3099f733ec1e283c9180d565e6258caf15e22fda508caa5068e0eec50855958bfe183446955938c1218343e3559185720812ac7ccdb183a325465b8c53190212e45ff556f99aa255c66d5525aa4a306aaafc3471895549e9d38c4caa1731dc23b8c48a957554c62142679252099aa45c91f1045510e29e911a84cf246c133533396d22eb462f8c0518c212dc61d5149869e312a854c0490ae914b65518d7f2151099ea6b852d29f6248427f87c904ce1fec401892522924ccc8cb9349a886542a999c7fb26394c7e13083aca2931afc70e931c84cf535c29686bf22c253eca8f892109fe1f241338813102a547489080770bae1d7c3b491490e3624947ab890f02aa47041fd919709ae338c469886929162bdca93894a84cf535c29686bf29f62484133881f270652aa133d4d70a5a1afc8b094fb2a3e24840a984ff0f92162c40c85212666562cab791972abe3d5ca3887690e361cc40f481eb244601ec078832f0036099ca85944326420adc18e886926924c7c66c8ccf1836314494c876b04260eec4a58f0515e94c7e4ab931f1996335460b8cb1189a2fe43b58213077611fc9078f051429542e6688c6b19de33a460e8c39179e314a999c52d29ae1afc70e958a8a5b563ca6b94fb0a5a200440c88130b1a52ec6e9892109fe5644ab78f5728e21da439881eb1b82447448783b72666329462892992a1632d2999d3212666255c98f8ca119622fe421b91daab23535ca7d852d1026562aac7d4d729f614b440989212956163470e54ab924a52aaa7dc91b29f5452639791489e4f3c9c3735269991e32c46198bf90d3a49a2ac6ccb72962336c60e8c951872314c5ff824300920eec082869d2515562e490931ca9f7535c490892529f5523ea478c9eab131b3470e4bcf905e2f3aac3ccc7182631dc5af8c2eab0b312c2388c78ab070e141bf840101e556066ee8ebc9e8b090c7a25559a9aa5564610557f82324c52abec8cb09c155ee1d6814d076954aea9591990d3e3212abcc6c1251955de73b9315076555d6304855eaae71e948305571870613441c2556f8e5e525aab6c3d717ed03160628040a137426c635509da13a329a0dfc735037e1b9aab5c75509bd06fe0df8764aad303aca075567865e0bc2ab2c0410086004aab1cc3907a2320283dd07b18f555861f2837eaabf1cd4958555d995a3b145fa554faa9e32baaadcc8f17f23134a3e8f54aa1b54346598ca30d322feaa86d50d192e1a7c5f650dd884a43742115559887e31527b8c87b12a5067e0cf8f70aaaf34fc9c0555598b6310c63884711e95554e61f8e6b18912c9e0d48b26842f50ec10b5551869e313aaa7cec517ed553608491e6aa9703040205549877e0f5c5f25223802a4c1c00b922323994d269a48c36aa8f32d46528c371c7a2ff20c0c181012155163998822aa8724844115541844e0dfaa9fc957189954f64ab8c7aaa7718b48de54d7924a535aa9ccc5508ee30eaa9bc1e323a954d64aa8c6aaa6710dc21255318d1a03046fd552f996a33647358c92a6433ccc990425b875e0eb4020825b262954b623f8c40a9af246ca6b552b97de1a6c5f55521910a5482a94c47f18954a66634847f18a12dae0b28b6b253205824c4d46f18d233ac6288cb517fa0d3c23f8fcd1312483aa93cc4b08fe318a8a4c6e70ec206fc8a4447398d211cc63f5525842630daa91c8892a430cd446941539252054aa8fc5dd0dfe14baa8ec807102614aaa8dc313061a0bc2a87cc47077e30b2792ccb5186e314444d8bfc858f073498a4153924a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259462a56a7ad464c72b52d69f18d55a8e3648e1ca3a7305c626965923a558ee00a963aad43081c0648382ad3f255c6324f27924a3c9ab4ec95918ed5a6e630834f195a1a545fa83c7020a486c7a74b6b81da10043638b6aad333c14554568d8ed65a34b47c8ef0a7a4cb4b448b2917722dd46058c2717da0f4c5b98a0d140e34fc89389452b653a46b47876b11de14f49968c0b188256d45f6834f27020f1c6a08e90ac273d5408283c72c262a0ab4bcc0d18e230a41e683491dd15a564ac8c6ead270d3c90a5691948228fab47cc0d192e310c5f7850d0d4653a2abec813102a015c20381eb0d9a058c3b3928f039a55f2b46cc0d192e2fbc6148349086e5a2e1e98ee8ad131a5434e8becad0f1434a7440058a1a0e041bf80c9040e00128b3d167181953a6024847f078e48ca793cf2729d159f61a4842f1dd143c66ee967d1d793c9e87894d72d0e43c4a6b88071e4e248440a88130f9232bc3599239267a3a0c487853301f60edc6708cc9193e5a24646850d29115a26a588a9b154a357c68c89e518c63a8c8098b8ead0f45646e056838abe0734b40c01d024d43c6a6b8f272d02334a793c6ff0d7e40043328e1d0cc643c47935681924219b4a6b8815100e204c3e496872d025a0ab43ccd32cee32341f7853d1e56327c31686952d0a03ec1d75685a3da08e41d6552daa5a3162b3ed67d0ca95a0e65796832cee334ab41c495092e52dab3bcf2b0cda3d5c64f8c8d18c618b429e8c152cee312ab40d68119c13a5e74b8d72ad03535ca5f9197100e204c64f8cc9191a4cb4671564f98d2324c60d8c7f2c9e3142b3fc2e505d6137a9abc69726ae495ab3ec1970df559ee66e896119c159e61dd8c34acef0d3c8589380aceb04141e3839e9fcb42cc7f256739bba4742b38c49b093a435a837d49320de32cab37c22d0f2d599eb338c62acdb31ec6268f45182d59ae657920f17ed54561159514acd331e41e28c4aaccf11c462541c981320722742d0e515c23a149c6566588e2483ab31cc2d0ed630bab30cc7b085e30cab2fc60b0c0e13f404a489d8132025c44e4e8f87ee3a3ab2ed57702320a4ab2dc1c3039a058a903c015002e481c55d54cd87ee5332b2cd4912c863132b2bc33709b159566348ca5196a31443169653869e26aab28cca5196a474461b564f8a7a59367a28d412701592e62c95b51fb23102b24cf4b181a0f246215647993a56d47485645a1ca10dc9c652af869e10dc9575643869e2a125bbcad31a322b6c69f8ad501ea0f24121834f16ed59061ea8b72ac7f329434b8cb4ac7b2f24b048bb4ac77005c00c8abaac6f58dc64456398f5e0e4c4d55637998e326cacc8caaac6b318462d8c57292a39aab19cc9d192e56cc64156318132026c44384ab12a558be0f48764ac5b100c270562b822e0102522c76b1ab62c3c3bf499193222912b14c8e31de1589e61083d717cd5106188820304d5424e07d816295232544b0d94412909093e12790928df701a454886faac4b0efc745562387a22f8ab10c1a3034a0e027b5cf6b1941587e658895719694d0e24a9342ac3b24fc27181e51a5d586e362928cac3301ec113949aa863412ca18896aac2f1e0c6868ef6a0d707448355345866a21fc9a256158182088493d5613943a0e827fdc34f1ff545ae360916aac23216422e893eac1f4f4c24784dea0ab2a743f590551509583600d80f2941338ec06b8a0915a9582e1fb8227053d58064c69600aacb0fac5e38b832ac920f63c185cb1079582605380a1177a14f42bc536d8bea17ac9b6560786ca1952b01c3392c05581619e83f727e6136a2d5c6270b55580e1fb845709b53a8632c865101b23a824c4c69313115806025857aabff100cafec1eb09c557ee0f18aa0abf306ac03d55f783560e1aafac8710a821eaaaf9c2650765086e15d821aa1b3005486c55f184160a0aaf7c87f066a123c9a284de8b57210c0c185aa84b70f8c2a7854b287a2e0c12d55ed848221cc05645ab908616ac38085e29deb00f401d87ae82a71f2427f8ef502a52f2e16f8bcaabd7143c41b877eabd307ac6c155e78c521ac43af55e5868e2a12af1c64f06e953464928ce312362494a68424d849a2fb43538c82abc350f41d755df87be2fdaaeecc570d423162aedc3db07ba2f82aecc0e70cd1575e4b48a849d1f08ac7478796abab045402055d38ee21eaa1cac69b0a7a0e5403655d1984e0efc62045c3897a29ac2e141b7837a06daae7c1db028d573662892991a6d572e21b8349084157261ea83df17c50be612082f8ab8f04c408741b7836e05122e1c5770af2170c30a55b787a6050aa88cc930a7a32d2a7dc88711a5536e30d88d2a9830fe49fd50d7802a435a9dfc62d12794d2600b8019002a2ba434d8ac8a2fb1c04a8850198d6a4d82785c48d277d2dfe2478a1293131bfc33146e38d2a40622c6c22d2a0914b64cf89fd065911a631091808307060c2ee815308d21bfc5bf44699242060c381852d08d2060c2ee81530a621ff44114469a9b6054a0cfc6890d6a3c2a0a9c1830e06248429681830bba53ec298815310321b8c2c684ff0f9224a4492931d1b8238749a441539242208c49094c90306177429694fb0a5e067c29894971252249400f801d0b1a52ec374815309fe1f2440b94c10ece1c149b081e32a1a03cc094846929de2624671446988d2) (ReplayFast.packedGroup 6 0x310c6148cb717de11fc21b80d7077a0dbc5038d191f523d2aa61cc631242338c64f93211862312c21b94f9202a11fc5fb8d3581ae0ef469a4f2f97464fbcac78f571e5e530c63b8c6f18e230f45f48c6d2d66301aa61cba327de2564ac753ef84560ffc92f534792424cbe49294e6a5bf5be41e18be2a427256462950b1844a353a5b7c40912192d562048b54825b484c5b78ccf194a336463494f90da632d409689212162324c3e796c702b20d3c6e58c50a16332d447a8ccf0ed631a499486c919ce24543e583b707de0fec2029655186e5b3c60d8a07205104b65b78ca518d253e4490931d196a333c66c812d192605641a7834918a22e8c61b41598d2a18b447a876b216104b6364891502b204b25b7cb6f24271accb814b6f96de484c66589212d55484e5b793472426249466950158d9a405295fc34f086e0ef48ed5213a5be53e46e5876b25be2dbca7c947524264c5c95f891507f6101c990965912425b2a95fd4750ed61b3495f5213a8ea1dac96f8b6f29f21b2448a83b707f61014990892124264cbc47296d113ca4d3e5b98c16a68f5a7c7a352df96de562a95fd65912ae2484b49526b869e0f0cb325213a922255c84e4e91a98632c25b7d4f92dda0edcb588b6f07de4ca41fd8405080e369499094751d22317c6238cab185a2fcc6448105086e3a52748d3211c7a28cc62d9495184230145f38c572b4e5a3a71eccad2b4e38f2519c76b1466321461496e9181928ce3b58d9928ea18b4ad389ab150a5bec54d8a0714a229ec55497052bd628cc5c7963d227636c49a79457181244046124e3d995a30bc6098bf52d36322a5b7d4f91b4a5bb4b5894f91c7a0fa41f983f516de317c62d9495184230145f386992d1e486462b4b6fadda38f49f783f507e60fa4b5894d516de331c6568c2f18262fd4316869906925a3c95f8c8b09fe1b2496f4b6fadda38f41f494d507e60e24b588e9118ea2dbc6558c2d182223d43168349221e281cb8489aa9d2353e4485876b2dda38f41f494d507e65ac474896971bb13a46b768e3d0d920fa41fa96b1076e23d4490926b268e308a71ed6ed2d620edca7c8e9118c2317ca4a8c5518761dac71e86cd080210240ac8c2126423014ab38c569c7b315462d8c6129f22f9c71e8c570d9224840964e3d8d32143429e84b91eaa301453d83ff1bba38f46104e919d225a749ce8cda9d2351d4b7696b1076e53e47488c75188e32ac238834f0c5a484ca8f840902b23044644853d2c9a5c264ac8f2b123e3342a8fc3b7195618b49098bf30d3204149078a1514362a145208f2b0cf6247c29e812d1911484e36486cd19122fcc29e9213241d3a46748970282b318a46c1875f02b247ac2cc84f72a3d5c0ea7c890a825b18a43b3875f034e45f40f68099012e04b446b88d5108a2282748c76b28ea5bb4b5894f90d921b347488c7127ce2564b494e918d261b2436697030ed60edc49096931e5e5c1499083ff1d215c16316876b150a2854554920f269e30fab58c925193d5a6e316968f87a62c4a6c9c43706921a4c6c9968f2df65a6c65b968d1bb15a6e3b5862d13562a145038aa9221e4d3c604568f9b26320c64b968f194d479648a86b31eae1b3436480552e0a5a6c748d6b10ed6364cb498e91190637645f58c3f181218b41a7847f020a0f1c8f257078efa0dca7c8c33d054e0aa40ff93b5046a138c1768f90ad37304c64e8cc71892322c66d87e908fe1434b4d56b19936377c6238bf319123344608862d08fe14f4b585705867a0a9c15481ff04d60c6418b88d50eba1382b81cbe5069e5beab49d09d192a32dc5ff8c530a7a5a4ab80cca7123e327ab7fc95919b55bf663a895919a15bee3b58beb17de18b4858d0b1269d49ae1a494d52df631c45f4926b18d95bee3b583492df6035c1b78a071356256484e56fb92b22ffab7cc3b9077a2fa26b0ccd51866313460b876b11ee2dcc3e88d611ddd5bde1038d5cadeb0d3c8f18f449a770d3c5428a151a75517e175807aa69f18b43b589a71a7a14343e795b328be1dfc434934eade7030c0ce80f2ade3102448856ef8ed614348b656eb8bc25baab76d4f912195bae2ec88d6add310dc77456e78fba3042b72ca390af55b266178c27185a30a49918c24acdb5b2466a5051982e319466a8ccb186631ec828966cadc7035c5fb54f9923653e28b6d16d0ca15b861a48c30adbf143478e56dd85da0dfab6dd56f19b15b661dd83d317c95b5e98a801529395b56858824aada7249442f532791ea4c9ab68d6a512ae334460e96bd18a55236492948cad9f31a45a48b9517b2339c6678ca5183633bc65a95252d820d243b5862d1ff223944d58aa915ea279454d95ed2bea42d4898900d1326252c394899ead9b0d24b55876b12ae20bc60e909d22a63bfab65d6ab0ed6255c4178ca7192a427428691bcad9332c46508ccb2646323ab63cb4917b2339c6678c93196a5b0487856c59b824c72b61c31704d55b06673886b19dd5afe06b8d62ad7b20bc95756bb863612cab5cc265236d5ade0c196b58dfe1afc33154f9924253e2b59c53d0c5a5ac6121961299e7005c67954f9924a53e467056afaa962d9ab56c50d192943c631688f50a1a1a54ad994f5155220cc41890f0a9f3249479394f8ad57255c6685659a8ea31946589491191e51f45fc8c4d1eaa596453d56a998ca)) (q (ReplayFast.packedGroup 6 0x2fcc21b959914f61fac887971d182128ce7ab83590d9228cc902972b101a370480a8915076e56ac94c96c11836252c77695ccab5710dc4ab95aaae57333cb94c957199548162029204ae4f1b34802928ea65f246c997572199ba5bc64af8c78a65f1ccc99756cd8d92204c48a8629154e235c3c9801705ca0a5c11748b3ad3a1ccc39887351166336cb66968d193a32b43168f5718c20d244d58a07147e37fc1ac84372ade5c7c5198bf51916035c894910f06de143460983b71eda331ab66cc7712b25a3648d8cd8ad0b2054b7848b3ad3a1ccc39887350e3622cc635968d123631649c6949518b60d64b668c570a7a1a549fe932107de12541d783ad01f60954b4287dd18095b36634835914665a7ab46cc6b1236438662a8d9392b231a2459c91b116534e640c890a91670d24b4e87331eae1cc439a871b06b234e4b5888b3196a33bc3168a3f150a290457a959919261b2451996c11296370494c4a33ae3e204cb9048b38e6a1cc4399871b1a725ac41a48f570da628ccb92862d147e2904acc88b32d1a323a459c3492e4a18b44d38d3f11ca28ac4d58a07153628fc52084370d92364c3e4880d103222cc77a96cd17a233a460b8ccb2bea084c87395eb0f060dcc85a8993201a193473190e10845364e80a8d9312295c9665b895719615c8e3168edb0a7a51f4b46c9571929364e1ac840507de56ac4ab972294670d6469c96b106923d5cb8f8a330f92201c40a88132d1a364c655568d886e0d241ac9725196e5a3464257258c5a4cc44d58beb1812281c8874a3386923d5cb908a331b2624946574d938c5a569c51f8edb148214f4b1b907117d643340828c3e946701541a48f5706b21dd47c88d93122a0edc1f78a32ae4742746959110ae431b2431490c300a64a22b8fd01503d6101c366970d102a015c947816502c6045498a80f7066a1254593571d902a3e462028f91218534e6b888d392e3732dc8b4cc7112b232d269ccf57263a45a4a31862d069210dc51f89ab11ca29045038a1d2b325c6c366971d12b231d463688071efe475c48a8c072b8234e461e571d992a427c668571bae265c644038959243231b28b4d31d0c5a0d248b4971b18fe3fe44d58a7b140e56645af8c931efe306ab8dc6cd0c5a0d2421b93312e2e26ac503971b12b231b44098aa71efe24544168c07076e2c2ab8dcc81192a2d7c7bf8c1ca2d34c7431683492e3631fc5fe842f1a5645a2b8dc62d069210dc99889ab140e5c644ac8c6d17d21b2406b836f076e4a1ab8ccc8122d22ffab8bd1cd2e2b25645704aa7902618a4553571398ea45a45f9571198de329c4ac8ca4ae1f338421b9596ae1b101c3679286ae1747445ff5703802a0064b81570996be386c7a24ac9802a006400b8ac8ae0b10247b65703802e2b8ab7dc42f069245a45af8be0addb20545b756e9a1662912b2cc8132cb15b5631b853f1db55b4627f8790ad9f0cdc1149300ad3b2494b4e56cb8d9607843b1565d81b2194a04ec7d1013947ce3b991f2872b1f641ca4a098d422822af6d30f2cb953d63e794f4a6631f3c9984d35868e34d2a84c0f52a114e8622c93a0ab671f3cad955bb91de57b2763c0f51d8d4fd631793f4a8cf228cadd523391ea0e74085810928cd01c67258070a4371a6490d51278f9e48ca878c7e121e1442e47a9126813b442c04e51f391f247ca93ec0f524f934ee47c8d3aad8f23d4b6a564f91ea593a5bbc7db16ed0e5647c8394ab9b23bcae6530b91f24c2a900c0f52401584e47c9612acbb0ff4b2e54f591ea53d272cc6951cb152263ba94889c6f0f4c71b41118fa20442b26c8f72c994d5e07a9356aafb55f480a452d814a14b2a3fc8f528fd067e2ac819ea30f1c048c355098d2e5422911c019244548463169210a7ff23dc9ff53a584864e9254bc8f9152d4b163ee92c4a3d31f748f452078032481aafac8f12be956ce47a95b29ddf23dc77753bf91ea4efaaf6c7d12bd95a3e351968e9d8f1a84763421f803e087a125c8f5049538ee3538e3aa7ef0f9c9fb538191ee4e02596c7fd165924f607a893c9cbf03d472f562581ea5892accc6952b31582e19b960aab771e6cadd56b390b24602a99c3492a653d1647b8f44a8a30faca284db38f9a36ca823c6b5208d5aae39c8288a75717849d5501391e6404a876c3d521d939f61308e7c920f03d448355c1882a570296fc4b525bd1b961ac86e4aa570f8c6bc54a991f654aaa2ac94129511a063048680a4f31ce4a2a4b3b8cc249e227cc4f9167501ae177806aa603100c980569d825a337ab4dc0b521b95576aae8c48ad2f325c6378bed24d63102b49ccb718d62ffc640909d18a60d3c8f1926aaccb1aec488412d923604b2b2cc6cf121553e66648c8d1dd230527bdcf7b192d04b6a7c8da5025959566a087b0ab1723dc1ce5567aace1f743ea8c16aacf323c3eb8c08aaaf4d1c11582a9054a0cc4135551f9eae316464e8c97194e2fb4620952d1906302cada81050a7a0e8cb098a1911be555a752c6391d494d1e112925ea5ef14cc97b412da9f24d1c6d3812ca98717743c8412da68e53e46e59347025a53e4369947526424054a618c6916922f646528cb5186e31445fe8699077a04144908cef2532404c69a8a15086610d46ee91d12a8e172437d54e7994e53564ab8ca0a98753e480a932112422494a618c9718b6) (ReplayFast.packedGroup 6 0x561c6304d398d8634e26dcc80d1b715ed6bd9853d11be3d5271ac4991c695ece29e88f504860f1c0828bd327014bee3fd92faa34f223c8d357b18aba5e0abd7cd4f205a08bc03c8528a82f09641f993031ebd4ef6a0b8b669b27364c63752fb91024ef2565ce77008a4bec56557ad912a155c3de57ab9c12005abd4d09d2f115e9e416905eaf4b31fc23b8c50af47182430687bc861f0c3c18587be862b0c4418a87beaf4332dc61c8c5311362ffabcfcca129225e766658bf9182e5a3c647579b8ab64cf2bccc50d04263022bcbd5a71d795c2e653970b196d5e563dd88d0adc75b8c6185793af060e2c6a587beaf230c6c44f4043808601143e1578f8032005cba7578da0fe3232bc5cc2d068e311abc4cca7192a30e460e8bff2d1e3342bc3c7c30f7a0c6444f578587e63d7abc1c7c325fa1ef2303c6070c061ef2bc0c7bf0c161f0abbfc92102595df62fe8766a0d314f48345731a7a61372a46c6951e3916ae6748c8112ca33ba096c5ab0e5e24a4096544ba89635ac415538d92be3372954cc3d12be31326c9cc71187a2fa4459c62d25511cce48d931c8b5723eca468929116604b46c997310e621cd41fd8dc70e664e342d58c62aef7188439888d50676133c8be8764adcf3664b738c889f2320547c88b6f00a95b9eb738cc6aef31d5c4855777996a32946678c93186e306cbbb8bfcae072b1486c963b15d22b24b8190e52eef18b4b4757758ea2242abb9c2ed04695dc640a890aaedf31444ac8c3caedb007c816576b92ae31a2a46c91b29195da6197960e9e5f101c0f58f2eaecf068c27157658d9a489c40f890a9c7b38f46635763991e257c6365761940e3bda691c3471a455d7e29e82432c255d763ca82ed0f215d6ea638c52aeb310247dd5757ae064e34564919f239a43645628ac32d0e58eabaacc39268230da693cb3d17122f346935753966a2e045e28d26aea31784432574f808a0104348574d986e31441a38c3718a22ff4ba5c3bd1de15bf608e83f52dfa40aa199c3332e930954153574798d231fc60d8f4518a15cfe66c8ccf0ed65cfaba2c8152e715d0e46b88cd061e0cfaba0c12526295cfe3e78d5cae7b0ccc153573b90c21e42b9cc4092cc95cde63a8c471e8a3042b9ac64506dd5cce4ec8218ae57203c1ff972aae5b35cc1c58e38aacf559c66a8c130fde322ab91c3f31ed95c7e1dc83c118013a2e1dc8e8aae370124b7fc0d72515295e08e8a56adfb0e2c1d856a38082010c1d856779026369aae9c35312e13b463168ed093f3214c4fc55ab80ea08b468a55778a7a4e02930c40124c149ce40793eea4c349849398381045a03a403d554d8f2e060c3c9499191ea14fcae94513809e2644289553f991a1f7460a551f900e43f2911cc0b079a3104ada83472499474e01e8039007647b23d3c6f71d751cce09687350e62479448d87330e361e9c91191d32db5494e271830d09b9474e179891b07f6494cb0f94c708fe0d3c7b58f570c5a547c8e995ab2e46255c34a8c8ea3a712d42b286c9240a24543e491d2aa3f333cb60876b266d474e316834f12ae2e345a08bd11996305c3b58243150a26ac8e989e9142a29ec5548a9b10e20e8c95487af21ce042c084899f0a5a479c4c5820b009a09f2a63d53f18a14b4e085954ca4a73d5c65b909d2d46547a7b5cf6b194d1e9e09687350e620fec3d38ac30b56334a3d3c12d0e6a1cc48f2891b0e661e9ca6351e587f63704a1e83ad0ea64b4cabb47a7825a1cc41fd87350f4e2ba465785ab866a21fc9a284e327e616ac7c747a7825a1cc4929891b0e663d5c38d862d2a3e4794acc869514f62a0c4d48ddd143a2bdc7259677069e11fc542894b0ed61dc43b987a710e221cc5e28b8107465a4e08581091a1d59de6289331188d479648d83fb025a1ccc398873519262b248f28335102a59dc9a285ab27e6138ab46cd6b11a5547e66890c9192a314c3b5971ea98f494c1fd9703066a531c6e0943d0ea61382a63cca5192e479440a96772a3e015c9a28f2f8d9a4a3a6c9cf2f18aa04b4399891b1b2631aa929c81324a53cbeb9694c7123604b4399931d025a1ccc39888071406494c4928f2f19c1494e3648629122a494c94454c7a98e31dcb46812d0e665bfaa63d72d123604b4399971b025a1ccca63876b2df9531e0968733263a5ccc09687331eae1c6cb498ba30f92204c49294c6ad2718b4b49973518fe31441a79211150a2ff450a8a031e8a205460d57358c5a256463a8c3d266231b44098a0317d21a64b2756939902314cb49834f14062a1440a8a151e8a3072b99c91b025a1cccb885731924a30c2b96c12d0e6630e4b96891b186d5cbe4af8c32ae5b2564611572b84564d1cb93c2a9054a0c2c135571f869e4f2ab7ed6fd199d5c765f98c472e1f3b1476e926aad3b26bc06d564f869e5a4476255cd905a233aa68d64f196928ceb4e88b314654cbe19a883f10fe233a519c73329a122ceb4e88b314663bb64928c6295e331a4635895918a928ce39987310e6a1c6c997891b1466336421b956f158632b464e871b06b25c7c19a8bf515e231241f790cd092a3cac9a284e09467246c470876b2d6244745198eed2b56518c21b89572e4a323cacc8a7b0fd63ea402b8c17221e2fe40f584072e4d56ae3b5972a9ddb0d64b8f8eed219a2494b874eed80aa0d646678cab1912))) (q (q (ReplayFast.packedGroup 6 0x5c9e10987e3105e471ab50c5370a76343ab2bc34715362a9468c813f13ca2e7c13f813306e1586e1098e512c173ffc67755eda086268aa0bc803282d52ee2868a9d1bba41fc9cfd6a10ca9181e2bf85290aba197c8fb45b38c0e16ca7dbcca7213a1952546c2a7054a0cdc11a46259b2a340c24b8d4a8b9f01442019861067a51349808e7703be173c17584e28b9f0144089833d0806513498082530b9e077c03d982309c607340d4815a8b9f01dc03c8625046a148c43097950b29165e14c84e282271b2c08943a788060144c0a82a68227044c0288d86849f255c65f41138d960e9c5488117023a046c7db824f0b2e01042a5939f0d96044c1d38a911f6e093c08b85970082152c22d811b023a01442e79315066257fa2e7c09b0bfe09ac2c9960b0a2a01ea2b1c7390d11093e1d3811b022e2a442b18819102e2044365840300a22a34af6885f0b9e208c127873929764d82af6c3a70236045c3658fb7023a100c028891f2bda0cc418b829f2c16087403d80410a2a16a42a584fcabdb249c25954778e8a1a222e7c6cb1f6e0e9c08e8a910226158c40c94d71022014400f854b0b9e164c28a93f300f6089cb05951b04d53ede20180e903ca3e9a2e7d4bb09fa173c2fd85b4951b0e9c08d81170d96100c0288a8d049e152c2c986230d96100c7db8fa703ca50127dbc40301d20524b2b424f8082087412793150a9e164c30b93f306fd2a360f58a8c9777582c03d4a8d874e2a442b188112976206440b8d7b10450e9e2018bbb02322a340748149074e18743119315092a595a1d3c05108061b2c2b18bbb022a51dc54680e902920e9c40c881710464d8424c873d2bd90e9e22d8597074e552c113829900f6136428a943d0a923edaaabc5490b252a363658403151951de365947697771b2c5dd947781da199cb0d85dd29992eee365840300a22eec0f5928e9777158c365840300a2077c0e78fa701d22eec2c1936097770734b2b8bbb2a961454311859297770734b2b81cf1022007c5dd533f8c5e18b46544bbb8c46164c6e987608b2f087422d94768ac7044c365840300a2165c04c811b0232077caab8bbb267e007c2b1533f8d96100c2cb81df1f4e044c08c8051039a5c9c1be84dc8b2f1b2c2018597151b07ac7d3459782261b2c201805101da03840748149151a552c99f85970a92152c98a812f06625d22546c01f043a4d1c546801730aa153c982533faa9614549f9807b066e6172089c6cb08060144402986102264c542a898590b3203843008d95083a04ba089c8050806014499f86cb022607340ef80911f4e153407485990b2e175cb2bd3f32cae01eac30c25706620a9ac2fc5510c2e1652c2ed85b054e13641d5826ab0b7026c04b8331054e0e2c26c5859880601447d385990b2e07942eb9405a7e6501403d5857ac3e32dac2ac041025e087412882a4b0a70074097585189361382c27c1cd096561367af825926053b9e1eb834d1dcd612e36586c12d596126300860d0ecd611e05b81951a414ede07784010d8e4edc0b258458c5e3312c21cc95194e1a4c35086a319da107c5ff4465822e1192c20c80312155e3e345811b2f1d01b63ea806cb07f2c3c32a583d879e10fc3768a74b077240c3e198398a663d52b16c46f03d658b2c1bc95b19c560d611c87c4b06731c434b8c6ead5b329cb568cd0b01b6034651583184263322c17c96518f15aa6b548c68b05b247c631582b85d20bbc26f5829845a1e4a679c01919e547263fc91c8b04f2f9c6918c20a93f527c64f5825925a59eac11c1df2c595ff6bfe8cb0ad2f0064bd852ad992e31646208f7b2d2e23e49565821948219eac0fc85511a160765698d192c4a312ac0dc7f30f795e3e00a978eb033080c131581784860a02c0ad30103fe09aac09cc4d077e30cabaec7912eba5d42c08c0152d450b7e16f82c29fe73fcc0ba580f84b223b295cc03d00724ae45bc580d992214346664abd957a21dac05cd15045201ea67cc3c519f160263fa97829597005400b8acab00f00e479052d38c5a2b545698a8512061dcc88192d322f5601626d84e127a64fcc17781a508d9600ebed8c8b30031f9466357ff97c25c3c60157fb869e5feabfec8f918995fee47c8edaaf9b2014be657f9a9ba40b26eac7cd05460aa411c83b70f5a37546d957f786de3002bfac4df02aa136a79bc2591e6d5fce1f88051066542265d2908917415cdeb9b8c5eafe3014494457ef87165e4c8b187c6a75f01ac9d74cf58dca33d461a5367aa924d9c5f14fb988063ee2bf6cad5120d5fae1128796afd3339c619843718c95f5ebeb8c60afcf153427e57e580a61652184c309166d391e6498cb51c8e333ab6ac7712da95f8e416882aafc308e4701542599be246cb3d4475a84a31da036c53d020a3d548d8806d11be238c31c886d0f5e483c23a8d10afbf31dc617867318c15f761118792afb71f343ec8c88aaef334c6578c8d2aee3052becc7a50af55f5e617843719b15f563c48182afa71f943f38c08afa3095c47657cf8306246c42f57cd84ae1f12be5c80312195f261e68be0a62723dc98957c78d8e5d62b4cc76b068e4e041099698af8b1dacbde57c381c6199abe0c183122119d65758d71135219d47e757bf8d8e489abded7b311c612e2bddc34f2f655ee663b8be918e231b460397b318795346a688cd8af6f) (ReplayFast.packedGroup 6 0x61fe9a4922da45a5a5c93c587d8d26005c00c8015008a00fc8ec4d2d8d26005c00c8015008a00fc3e4987f158634b486b87d90fa661f2c3fc0151cee005c00c80450f921f0ac3eccf323b22b22c3dc01700320054022803f269218a43fe8598b0ef0fec48a5697802a006400b89552b832b44ac1c919296d54e64ac9306a91f0ffc74f4d57839e355c0944e698d6239a2a03c1ad0e31500e2eb85dd0ec9045e08d81172f5601029cac687039e5e0a9bcd00f214b4e543e1508fa11e429408d9406a0f7238c1eb836e8087340c2ac82590ff25e04c07937b0086218c9bc97409b27364c83d8daca7eb1a64b875235a51202647ea91078ebe1d9c854c1a703d9427606480ed0ca6329a7d0c70d25f23e8449f505b978224845ee4009801202d49fa91850bde16827a8d7d52d693b4e35f9160962f1fec5d1467596ce03049de44c189ee48da235c93f10b234bc42b80ef0cd22c5c00f852a825706fc3fd8da7140636945d18e0f1216243434986c90d7e0edc095801f246e14cc2608f5b08d6247448d89192136059c9568cbd195e338c91b85330e3e3b4c4d48af7129621a43df823904c619d43088dc89da71c7c881467594fe2a0c51c8a1d0f76311c6018c3f17ca1fa428690a888d71fec6d28ba31c1e04ac00f84c1246e14cc48586bf0d92280c6d3846b10f21efc11c8925124e059c84d987b192a314c65b8c1d2c262ffa235c7fb1746383c095801f098211ac67144c18ff622043df8263062e3724bba8952895b4274490816688d71fec48586bf1b4a523c3fd890b0d7e369c5d18e0f0256007c91b853314061a4c6d281bf0d92538c22944558dda32f2229cc9317fa306c6288ca5196a333c6f080491eaa1fa4883857682571fec48586c91c1e36946d3837702563b4c3fd8ba31c1e369c6d2890b0d9248dc1bbc55d2822026c260412b8ff6383c5d1812b246d059e1bb933f192d04ae3fd9059121a0edc48586bf1c1e2e8c6d28a031b4e006c09587bd0f8621a4440888325fa08e4101846b0cea114c39a8929095a11541c2842d297216cc7a8816720b6426e84d95c12a71416e7ad8ce318961eec50a8a251eba43827a8c7350dce1d640e947bb9fb2544c1d04455ade603cc0d181d288a706fc3fd890b0d7e369c5018e0f121a006c33a8da517463d6c1db86c90d2624ac22980c92de603cc22a846f197a338c7b28af714e2285c7a887ba9ecb252c38f91689ea34cfc32a86531bc2312c37683a117172e2c6544e89a04e19546f0cc930a1a333a3ddcc411ef60e82229c3852a0a114c3dd46758cea0e14230800f0f77189cba1467586f203cc0d5893e88d7220443487fb121a0edc48586bf0d921a4c7078ba31b4a280c0df8da7117611ac48e8d2f0e2607743b2871b0cea32046298cb7213a2ffcb878c6a8ceb3d6c63195c112962bdc50b9879189511ae4168f5b003647bcac1842d05de11ac4948ce322d219d46498bfd183631446528e890f7519d64ac8be9187a31cc63786ed0e3e19d449b47bb999e1fa4082850d24360e823aec6ed193d06fe3fd81bf003e089448586c90d7e353a260c88328510dde99f8f64837f1fec48586bf30ee1fec7078ba3246a243427b87950f222184428882d06ee0deca8f855709f6153429983b712161a4c6f08a032b561dd46d383590f361d743df8881110a22ecb4b81dd037e24ac0bc81af0dd21eec64a8cef1902500c6298cb7213a2ffc0248f55020a29ec5418d71138e24dc26081448f773d6c3dd8f50837f1c140df4f51998636be4ac8c728f7721a4369892b02f23d442378caf0e3e18d46d7475db0ee1fec7078ba3246a1534501890b1bc2243427b87950f222184428882d06ee0dec1038533076e1a4c3ba8da706b21e6c11c82630f760c5c6e497750eae1d744a981af1eb6059cc3e892930fe45a482d8c451932303c6398c8717e24cfc23b9612a0b71c7c31a867714f62a0c5408a1d0db6620482d8c410dda314282dc4770742256482d588198fe1bb4637587f992a33bc6408cc52806314c6538cb7213a2ffc02486ed1eaa29ec53f8d711c6224dc25f8278b0fb61ec64a940318a632dc84e8bff2136584ac3dd1692ede61f44ac8be918da31546038c6f2b8261eac3ecc9317fa306c652847330f718b4b095879ab823f62c3bc7fb24e635bc5d1890b246a1b24a08855d1b92098cbc04dc9861e372291ad235303561d6c0d88833011115622a842a8f3b1cec3ce50f9a546051a090c12121f21a2a6ebc8151bad61ce39c875eb0e361ac4f88099272d21b6121853b10da1ec2599c255166555d63468689039e55d2c37d61b272d61a63569868aa4f549c63d8c331d163132aa0d54100f561ae356986ab0db1ab469c8e21121e5efc407880307fe0fccc34cdbf30d261ae8ce8d52b0d31ab4aba961b8132073c4f893ecaaeb4e5c0938665003a1c542954dbf8cce43d4060801d13d7354caba868c92ef2ffc1de834707120d643ba8a0b13d62a7c60e840f04260db41b880cb032a25dc67487e304262f745cc8b4d2c363ffc66d8cef1ffa110c4178c9520ba1e04285922092ef39bc64a8dbf1ada01244bb8cdaaf871b1cbe148318d8e243a04fc831013d619e7498c80b0cb1fec80a586381ae1a8c32a4e93887e10bc749585d98a6336ca58985984862e7ac2ac22d00f5605600f979583fe4042ba4c2591b3d)) (q (ReplayFast.packedGroup 6 0x245cbab51f58652467c1a7812d15c20f0400c8017002a34b455d8ae32d1e10bc56290af0d9a35b45614ef7802e006400a8ae30c5e34b455d90d90fd204b45708329233e0f0428681550dda19445398a771a7a279477b90e5042610fc8fa4ef794e628e45368d5f0032005c00a8d2d157643643f48ae30a1a04b4194919f02aa04ac5018ac3158a23dc12180ad20c221a430894289a5b1594696951f296d34b600c812d1a5a439440393ef0a52175c2ef80792e8534b600b8019002a0114c3a977f1786201c571812d06b234b437486ed15a2214448e893f1e9a14a43c84d2d802e006400a95c1002e006400a8ae3008a61d4bbf8bc30c5e0ca48cf8807025a2b840aa843f1a9e52dc103951f1dee13fc901412d9a5a04b4708cda515d104b600b8019002a011401f8d85025a34b46d390e50652467c97d8ac311ee39dc00c8017002a00fc70890d9261240545624d2d9cee006400b8015007e384486c8329233e04b497d8ac3048624845e181550f92204c4038ac915761dac6968ae90a7a18d48f681051e5e2b12696c12d25f62b0c00c8017002a201c55d876b10262b243e48329233e23dc4908bc302aa245c69c930715c618bc376850d22da3c74019834f040e43944db8a94825b39dc00c8017002a00fc70890d90652467c69690e507f63a7c9138813100e2b2455d812d15d20e6469c93bc825b2b0c3b587c90486473447981550032005c00a853d1c062abc520806f151604b48008ac52f66238c7aa52279cee006400b8015007e38446968da721c9384640a8e109a5b0d6400b8019244e51c4696949d2c76201cbd7549d802e006400a832906b200fc3ba8f2f2e0534b6a388ac9002e006400a922715c634b44948bc30c5e43641ac803f262a3cec55d968f158a101c35d949ca8e3005c00c8015008a00fc679530984860eec1a381052f6a3b745cf5227a1b20ca48cf83470032005c00a8d3920022ba456293e915921afc4858d6d100e2b0c55d876b2f6534b6194919f21b20eec1a38359239a055400b8019002a2a5423f8d2d1a7240045748ac51136041450a8a1b0fd629049648a8b12364c1cb22836f01923b4a696c0170032005454a80451a5a005c00c801515c60ca48cf91cd08fe43641dd834706b223cc561812d04862f0c1cd862f142a3fe43b5963b296e201c41f96cd2f5d0ca600c8017002a0ca41f796a286534c5473b8d7321ca005c00c801515c20ca469c8ae90d7e1e7c4858d6d21b2201c5618abb11ea1dac91391cd26122474a9c5309a62a39dc25883b4a44f006400b80151242248c0198bc3152a18d49844d398d5a37ea194c017003200545718d3907e64c5473b8d7321ca28c456280d715c20f3c1948ae9244e5dfc79a8017003200545718bc30c5e436498a8e771ae643940aa8ac925ca3cecb1d5227802e006400a80451a5b39dc3fd87c28653005c00c801515c60ca469c83f314622b1498a8e771ae64394022803f0cda34b4c3a8cf32e0534b68e68017003200545718ac32efe2f0c38f8d2d11e2035c0aa801700320054022803f1da214f46c2ccf3159134b6bbf8bc3002e006400a8ae30dda5702679c6c930fd0ca698a8e771ae643945708a31158a0f3c0aa8019002e0054490892317862a5493195c082ab162c1948d85158a401c6c28ac502aa33cc00a801700321a4c2c583291bf62ba4696919f11f251c457089c3239a4bec9f4890b244e107c5618ac9100e436487282430a7a2aec70182130ed62aa45588a9d027e1e0c2b6945aa8e336145628015002e0064349858b1bf600fc79749c395c2005400b801913862564772c91915a136160aa8cf3002a005c00c86930b1637ec5748045007e1a74c3f8ac89a73006400b981082ab3b9469c8ac911460ca43498019002e00546fd8ae90d3a2b146c28ad10e1a4504331815528a63b526c2c3290b1634e45648015002e00643498dfb15d21a74562900128e134e64518ee50b160ca43498019002e00546dc8d391ffa2aec86c8ac31b0a4c1c90394710b161a4c00c8017002a2a1c01a8e1d07de43948cf8061a55e0182a38c96515c1361648b86930652162c48d8019002e00544859315008a36143a4870d28e2198a772c58b0d26243a194c58b0d26005c00c8015007e2b8cc3e8ae90d322b14194885d2dad0ca600b8015003200fc02286930b162b8cc3e8ae90d2a2b24c3f80210d322b1469683b7080e0fd4200840915c2467c87290d9068e0ca4c41880d10022aec561821304861dac13d89e9153a1fac77258858c9a0dc2c41c58b002e006400a8ae330fa2ba401f80450d261a545649079260961fe40991d8b0fb005400b8693003237eac3dc42f215d4d2607581e702b92e6e3118b9a8b17005c00a80190b16008493fd0d712b6258492591cc9d0b514c331458ba1ae1a4c00b8019002a162c57186971d09162e86b8693002e006400a8045262a162c346987a8b1761f486b94d70d26005c00c8015008a00fc2c5987f245b18a42c9458b8d26005c00c80150b162b1434f8e85a45a2ba22c5cac30b161a4c00b8019002a00fc98a870d0cc24c1c0ae81eb12c62b822c5c4ff0d26006400b8015251a4394c4193491012162c40b8abb21b20f5410990df154a2794a3887690e9207ac0198ae11d0a0db421f927eb1071a4c00b8019002a48b2c3ed0d70d26005c00c801530fa) (q (ReplayFast.packedGroup 6 0x2aeeb898c9a953322fcbbc4a95942e26b43b59736951732ac63a971d18bd2a1e2ef8662946f14345f5432987d20e0200ccc57190a2fac64193f5187d005e02485c2802b52dc00b8019002a3b9469683292399270e07a83c904863d8a0aac8e106960d344b89033134621cc3d640358d7a4762019c03321b200d486b93150032005c73b801507b6055457047d7879203d45698d1904863f6423d847d069e240c6cb8b7723e6268a1cacad31a3203d412183c915b634fc3ed87ad11c20e7c1cd81bb0ee21ec489189031c620e54082810923ce25ac89c82f882ab0edc1e48d3915b101166ee9080807f1fe43e14033802e006400a803f15a200cc48b91cc807f0084570803512c6435a019c9c30043006400b801500422ba40368032805f38ec06b802e806749e4ba740238c52205c2cc40218046005c00a8019004200d493f402380da47344908bc30c6a4c5473b8023233e00d486b81550032005c00a803f067a011440b87ff10162b245618abb0a7a00cc87283f7053e1f5c56283cb1eaa3b246d947d787ee07acaff837d02b500ce02287ff1586006400b801510162aec3b5803521ae1f2403691cd12422f0c31a93151cee008c8cf80f502aa00cc1df8b2e808b0cf403691cd12422f0c31a93151cee008c8cf803521ae005c00c8015008a00fc15382a307ee100c8728ac5020a1f5c56487c1158622043e247d78c52165446b878f2ee51f0649e8ec91c750ca601a895521ad04b63ff87c080db00d4b4b90d6806b006400b8015025a00845458017002a00640968021262a39dc03690e5006a2b646c28fc680db2b8c1948ac3002e005400c812d0042383c56587d721b100d61c48ae3152a2ba41948ac311ea0d6401a890b121a01b486c8a37080e2b149848e10946f1b34205406d9f523c3201ac019002e00540198a9515d224845e1863506522b0c47a8abb0ed600d454c8a85142a29ec5548ae3152a2ba41948ac311ea005c00a8019025a00840aa8a87146e242c48683b7080a10245708ac500da38463648ac8806b006400b801500692b8e00b801500324c5473b87c9159643947868d85233e2b8c5648819101a436401ac035249501864f48aa904f622ac05640358032005c00a8abb06522b0c0968021150e00d4903806095c739dc98a8f0d1b0a467c3e48acb21ca2a545748921178618d41948ac3002e005400c803f0a7a560c9838f2f1c222b1435f8f5515c629ec37696729e1b2b8400b8019002a04b47868020a1d7290433c4acb802e005400c812d00422b2c7e3cae11e1b25949254acba62a5cb48cf8a9515d224845e1863506522b0c47a8017002a0064096802102aa387493393e30d922b145718ac9020a3c3429e90d90cf6090c8f48a7f115243aa194c32915964732194c01700320054096832900413c3654a8ae9262a5cb48cf810511f2005c00a8019025a00840aa803f1c1e387cb9587c915862aec3b5853d0a1a3d5488d8a7b14fe2a7469f8f0d114e092a4cec3490c6a05c407f80cb235a26745074f1986924f72728c8f51e321ec271ace711482051433c81d50e364e8a708ce1d1216439454a8ae9158623d4708880d101e37049338ac921b2467c9848ac49c232a545748ac311ea387448587c921ca005c00a8019025a008401f9315157638447c190d91c6a084c8cf8f2f0776090c56296571ca25702708c019002e005455d8ac31c3a242c54a8ae912422f0c31a90e5025a00fc98a8e771592207c29e8d87080a008c5628985233e3d545718a7b0a1a47826fdc9252f9d2b2e00c8aca952b1acc54a4d8587de34e624c83b2952b005c00c8015008a4c5434787390032005400b812d00422a2e8e6832992ae5702096c01700320054022803f1b0a006400b8015151637ecb1d91cf158a04b4be38a98825b2a2c8e78ac50d8e005400b80191a722ba40228dfb2c7661d4561853d100e0ca48cf812d15c238448e6847711e6090c913964d27022a545588a1d1f8e4394680852724c1489e12187dd078214f447981550032005c00a8a87146e00d446f88e10ee61dc492694b71432286c41f8e311a7e29043c987b10cf61c9c10390852d25473e00b8019002a2a2c69c91cf15d1480ebde88df097137ee00a801700322a2c69c8ae91bf62b148e7ce11239a04b45708329233e055400c8017002a480c568891b178618d438f970f239d480e70891cd025a5c526fdca8b0d8e35b4561876b002a005c00c8a8b0d8e37ec5748d6d158614f4194919f025a2b8470891cd08ee23ccbdf841f21b2439412193811a823f1a708ca8b1c2258ec8fac8071ba138464908bc325f62b0c00a801700322a2c69c8ae90a7a18d41949475233e1dd43b58e1115325efc7a08ac521ca3bde7aa83472d21384697d8ac3002a005c00c8a8b1a722ba429e8921178618d41949475025a2b848cf803f04da5ef49c08ac515522dac542803321c92a2e5458d2d923e52da545c017003200545718a8b0ff65dfc5e1862f1a5a2aec561876b0652467c47b881521b204b4570971715a22474b7a8a9495172a2c7088f4121c9384600c8017002a34b455d8ae31dee2b0c194919f068e05647084ef7802e006400a80451cee1f0a545c019002e005419480451dee2a2c91b977e9def005c00c801515c618bc6968abb21b21fa42b2832902aa3bdc568891d152a47d4872812b1406) (ReplayFast.packedGroup 6 0x3cc349937d0fee1fe4a54889f275601e41168acd124a249c83180af8a3e45540738f0302420e0c2088187015d455604882bb22a94eae9c8941c959b4eac079937d0fee52a43fc8079045a1e5c0c1851f05c34ebc97c94b52a0a0e0c1c2892b08220b8470b83a9040a2b329d7c07901e61a4c07386610122455410182b3275e156c31580150e761a2c0e08760a75f1a243e387392b5d4eae34980f326fa1fdca5487890f164a44331898901ce4eac2f085b585c645540488d9109fa1a2430285b4a2ab081412f87b90d1a4554344537d81e61a4c0cd94a9113e3f1475f929101ce165c39c86891b22156c112941b0f2a01e4330934ca52319949d793aa9f8b1e4c3c8822d0a4e01ea44fc0ef0e1e19922cbc69301e6066c2cb8091044a4d1c3ca8527113e1ef43df855b04be094c12e80150c56104439d94b503c619843b0489f9f8a56bc44f860b0d11165e00f851f0b2d3dde7bb8bf6909f374c3af40f3849a543442786930d1a1a240e787370e7203cc00a8127168e43dc3fe888f2f224c7c1f1929119bd3dde3528c9e81e709349de880500a61a4c427950d0d121a340e7801d26fa03cc091801b1eee4fbc411893f2d5e116c20853ef9ba61d342c953bd8d26213ca8693b38d121a340e78b46a6fb1ff45a340f3aa1a1a4c427868d049a1a240e780f31eef1fdc5a340f381e65434349884f0d1a1a240e7824d1eee20145a34f778246006c208867481e7006ca868693109e1a3434481cf049a03cc0298b470fee493c9be85df1eed4df606094b4a49f0bb41184b47af465e0a079c01b07ee03cc5a3885f1cc31fe49d44b47aa1a1a4c427868d0d12073c9d987c704ae3b7a427d50d0aa609361268bfb19461a8c648484d99ce32fc6508829a04e1bb4730428589220052079c0f310520a14426884f298120a622d83f7067a34bc55081a72c39165e6c887bd2cbe5e1a257cd910f8e2ebc1c5428587ee03cc22d8917050a0964a16940d2a5655840a4859726050a1614283f701e6116c1bf82992bfd0a16142845b07ee0dfa142c45b07ee247414240f388b6024c1fb882d01e635e41bf80e501822d1c69784c3122e24744148285895e493c26d8331050a1efcbc0889ea49f070ca5f9792895f138c26e8285249e1efa079c45b07ee0e0422d809301e6068c48c937d15421fe4257537d88b60fdc48c8381275203cc2579621154120a6719822b040e1f244028cdf105233444ad8cca905309344148ad5153a1e1cb56895b19b920a6414890726b32ffc1e58c52a54303049504f2d989a0f2c5fc4baf83a23cb2049c3f7012a177c2ea85db0bc257640498857122e213422d837f23e2087404897e709fa198c02a85571b224fd45d79861002a078c9ac84dc975f1a4c29983f708b647c43e488031236338c6578f5b175e33044ad8cbe975f18d438f867714822b74805882992b631345fc83cb120d024e04a85df0bc257645d783f70126094c10e8205247e217c414937d291548fe3ff833d0541024e04980950bbe2ebc2ea83f701225f9c9de80ed06fa015471993ef0ffe48fa9fad43d2819024e04a85df175e0fdc1c0837f01ce087404893f50ffe200c9f740918122024a9facda7012a177c5d783f723e21754bf384fd00aa61842ab80152bf64fbea45885ea7bb27440ed409587ee3f449f99540812702540498014a77b0fdc1c094cd00d6177c33453158dda5112983d3910ed1295642186271199131e48c882310f21ffc3df891910464e2443c8e55192a33b43ff9281107e33443f28d6b03d20cf446a86211f1e49fc677823904ae005497d8c6b260e49fc43c87ff250235ac22c94f3187206a40358253107e4ed419e8f8f03d223543108257002a4bec63582391caa325466887e518a603d43de8533124a33142638d2d17fe1a9c9318ca723ee537433444c7992a11bc26381d11fb20aa43b18a19008e0154349984b14a94c1e629833d01ea57ecaff84df29e62ffc23786a71fb2346e68d8906a5f74f4c24884de9f7307ac3658fb8a4ff09643ff91a0a4c3329c60e8bff18725e241e99628a497035c351821307760d1c7788d0d22b548de2039664a44f1b346b6520799461bb466051e9910a220c00a51e18eca1d8c31486d0a3b33b7c34851cf8e3e330a8e6cd1f09b9467e2a88fc0871f0e3c48344f3944e2a24575842308421b6449b81fd09e6170416788e6a32b247c5fb4f33a2863ccc8ca891917ed465690893d8a287310461e8c3b12b210bc62889192b2d44e66308c77189249ac5fa512b97de30346428c972d1e32aa872cccf0fc6306a4c1c69f1305436662d834f1885435e1f3902aa15303bc03d49018d52385c39c876303822402840d7a32729008e365805100453f1e2af89f1003a43d279bc105241e3c3676e92c89dcb58840f64e77a1521d7a02fc85100bd384e0ff82629c2350dc87f91429b0b129c2548f370029010ec07804304b2340c6a581cd076134e601c803b173e2d92696c4031c2527d64fa896d02e243725e1c73906b21accbcd933d1216243c9d187b51006102c266895296ef18d4b634ae984261c348a08663019213fc8ca4ae386f211aa371c62f0e3e1b8a570c91918952b663f78e3114723b346c7857695a330541f98c4a9597337c48f8cec959312a400a4abb86b210bc1b68abb2df6567a562cc732256303a561d72f1845))))) (q (q (q (ReplayFast.packedGroup 6 0x282c54a97b6852f4c84bdb805f1a6e5fda02fcc1f188e2d6c601400f900e242c02f880710a21e4c17287910d7e368c49f800f121a0a5c268822f2e86007ca35405f90a2201c48c88d7119e21a402f8097110a222418d831912361e443c98e0b09fe081c48e800f121a242c1db86931b4a1afc36687571eae059ca35893f003a10b468f8129076a426c990858906da281c507841b1a3236ec6ff97a1193e194432a894b01ae2fa45f88be70daa19ca2c4cc3917c6308c6158c211852307c38f970e80bf21444038fab119e235c48c8791122e003c48588a10b121afc3ab805eac2b0c6418588ceabb7514c8b1534da74601dc0d3934ca87b305cae08c1b12ae587460e5421893a00524fcc80913f14ad62f082ed1ad6218443340e5ac52576c60381151f9a0edcb1d8c1d12aa256c60d8c1708b635e41bf94210676368cac68d2f10a22324b10962f01ca02ac3b492b50761508622d837f1af23aa426d8b2b03c650f469786212b1a565c4698da3284247a4b0a563bac52576c6038fcd022a0edcb1d8d5789320eb46ab944312a6509c44392fd04ca078c0ff84e1293639cc461870b0ec9355e24c8e49066a3624a2790f309b61ce43aa8753034a1d3ca918d5710c2493c95d5629ac8a301c4ae89632c523072b22c1152c3a30744aa895b18364e8460b563b982e2584b14c9171835587648f8c14a6b70cd4c28445d88ba368a250c1eb23aa128222ec45d26b557ee49f84c92b2904561db8fdb1fba30041eb8be1022a30744aa95d99836570648c8c14a89f0cd4a27504d93562a6c5368d5d06ce195208ac1eb0932138448b8c1b12c2305c19a8fbd075e005408a873d20994e860f583f908b6138c9d0833b1a5e368cac655af83d61b2c3b441f98ee62a140fc87ae946f28dc5f64fbfa36e3efc6b955978e1a24fa852d0a50f79563622d893eab0705b421154cd820a0f1c7628edd20250d0e1ff822b23920aa4174822b068542c600f90b09e9b116c69788c72ece0e0254cc9191991017ea668807121a21443c88793123a24fc7a68529153213dc143803e801f017c4288dc7100e56ac007433f867e2342ab0c1f711cd550648c8c9eaa7303a4a9c400f9b465d0c49f8627001d54e61f38380aa0b039404854698afa51a2a66c7fb10a21e4c6e58da71ede4d546d28031110a384ca0d4a998ff621443c98791244e00c46d2812b1d3e102ca0d825f2f5e08bc27b82eb05ca606c49f8a9911ad510e39e9442a0e740b4486840b20e64de4bd7855729b952a611c941aa93b13dc9bc5471907e405aa33c1a3288f1374271830d0681510e39f801493431574a0889a0a86f18240e78014a85f608451f4fd787e23f5a808c01f2021507666d84c719c50c2646688cf0c4213e4184882aa8375e043e1901129ba5db243fc87d10fe00529fac7831a7a2b6c4838a3119d94fbe60e866d0c7e432464a890d1b4e372c80a83b71872314c6d08f5b17fe012406b81052b1a050c94589bf047260ea9dec6bd0d6212b2978c1c303820ed2950d4b119a2336c6298c1d13bf0eec4ef450592da141469249df868e3bfc4ef8d369a83350477750f18dd258ba845c34f23c63f627dac06b25d136b64468fb49b27074400a4b77887e4bc2598c3eb1b9d12c6363840101da058214cc819243103064018815101e0ffc060891919923cac33694750d7e5dfc36687c9123a1a4c25889171e56327c14c8c53188a3124a7f86e285333cac3368167125a001422d829916622f0465f8cbb28ce43c214cd09b1e5619b4a3a816716ee53fc14c8d930dc6318c69d8bf496ef31ac66d8ce9069e519c5bb44b18cda059c64393bd187d030635f86cd07fe1a4c1c4891709624aec14580c1254112c6401866d101e1afc48b8f5707125dfc0b388150f920ffc349892d1c720ec4237828b0706032448c8ce329fe0a644a58af714e226a455596372c66422c95042998e3e53fc5988bc1193232fc9fa8c86818319b414c88032efe059c40a880f0f9224741ff892d161a46dc6b9822708de03ec0e68da3096204a448c809b01821d241c0888f0eca18446d693ef0e3e53fc5988bc1193232fc9faccbb21e232e29f7c66d1eae336cb5694429b5b19b47ab8ce30cf253fc6d652a1902a19b461f8c950d9a5d8c14cc3ff08b654ac1bf82990516136c9508d72a77b2fac48e8c572c9e1c7c48b8c94a75f244c02a501fa03e043a9beca9d1bba5ba23a3c74700294ac640c8db6a5230d1cba552879aa6525c33380c121e9487e34c921f20e149de943931ca4bb336c6408c53183a3d14635515587d249ec04b81cd2d71418e31786a3204e19440fd80d5019a49da81ac92526fe20aa781d43719012b363b890349313127424d8014911f132ca1745b58a9a165e28b859085c7511c67542e1802a097415f888f0639066e39d92b0830f15649d94121a95232cc5fd869d192102be0798693015e46443f995ab113e01ea057c12117f603cc349819b1922227c8cc93ab00f208b405781870cce1e543cb898901ce16d20c3c12117f61a4c079819b19224664057889f275608b403c851f030e3f1494882e305d20bbc92e80e70b2e024470b820504be094c2088d8b024d061e079851f02422fec349819b19224664057889f275608b403c87f92faa0b82057c69301e6227c9d5822d00f224944938ebf20c6472405787928243) (ReplayFast.packedGroup 6 0x1fec409800f125a0d1c48e9333085e2464a7c4a7d9972303c6228cbb198a31cc615834704865de2235c91b0b12204c3fd88150f92003c471846b02ce245c8c697172e865d2cba797672ec618bc62282432eda41dc1cc8c7314fa5de61e0970924995db6bb1862f2ece1624409891b08d65d2c48b87fb102a003c338891d0d465a1abb3c91b08d6059cbb382bd14f95d9e48d846b02ce4254338858910265d2c0079743102a5c5c47188df0f920f4c10997631aba3434778576388d65502babc6b31b815d3e65d862f19395d2e643862f19055d0e65c862f19355c5e607862f181519c65f6862f17e111ae338919708d5464e8b1860e8ce311ac803858910261fec33886ad1c4e3e866df986b0246049438692f91f424dcc8c9467188d619c4b4cc6bf1c4d19c635f88e3123616243fd8815001e243c1db86710c6a32e46078c2b15d232ea338c8e3195630346568ae9185111ae48d85891026205402b87fb0f92003c23597170d8e5cdc9ec8b6b0c6a006465c8c87181e30ac6228cbb0ce20eecb4c57378d8e16240078399121e006438d8d530d12053433286670e2a458ab8bc58910261fec007881512365cbc9ec986915c71ab448785891026003c3868ae325f155d6344868d2aea073c9cb866688d7246c2c488130ff6205400790012e2e5cbcb9b8c2907f6387422d83810cba11aab9bd0010b12204c3fd800f0d5a3874c34572f91c6237c31a8c87181e2fc462297b319755c5e80089191236162440987fb001e0d64c3497172e3b310c31a8c44ae2f246c2c488130ff6205465788db0c6a321c6078bf1261232eab89ccb70c6a331292ec5890ff6245ca58834710262054007891924b954b6a968ca6ab8f21fc46955c19e562a1298dcc09181a39ac609525d9e562a1455495768033003c54c800f0b121f2440a87fb1026006448b82672962246c92e8b39185e2e1465d8c4918ee304c66d821308ee247463097b7141a281c69e8dbb259a5f7c0b781711a323a2e23b866d27923a2c359890f12ea102c4de95c6a4bb162440a87fb122e52c4b89971724ba301c61e8243077661e448e8c54a4bb0064b8997170ed6162440a881304ce4c6c92e8c03123a4c8461d842f0d663ba45748c40a4bb162440a931b0ff6245ca5895c1123a4972ae0c3470b12205423b8d372b815c5e2c488151802307c6118f452e2b24746105713adf616243e488151026099cb899703943234fc7188a15153a1dac6038c3d04864e0410983bb2e0609fab89ca150fd6162440a881304ce5c4c6018b5f123a30eab89c589102a1f24ae09709943234fc7188a15153a1dac12193810426516cb81c56721bd099e48c8c8c8033246c2c488130ff620540079475123a4c8400c8c89190a321c64582670c6a1dac8f14019923a16243fd8815001e00646088c5f1956311c63a8cc70a7a0a5cb264019923a16243fd88150032316c6148c7118863034b848cac8033247499085890ff651d448d8815001e006465d97b70c6a41a650389ab052f24647954019923a16243fd94751236205400c8c3d183e300c61d8c450c6a3c6200cc00f0b1220543fd891b28ea006483486c7123a5c0c29e876b26424e046078c05180e300431a84712e3e10bc4d588e5140e287414b870d01921992b81caa90fd65c0c31a8c2b158a3172b81cd3f0ed64c844d35069923a245c83456e98d2a1dac9e550699236059c2c487fb28ea204c40a800f15165b34b6b86952dd2003c2c488150ff6246ca3a81672dea426c36a8af71296289cb6b88132d9a2a2c9908019125a14343668ae1121e0edcb7d906926655bee48c8c30a0d31a548348b3917922e1465d8c7718265edcbef842f140e05bc0b884211dd2240c85183010e4e342ab7acc3919a231ac6408c1d1e32336ab74cc1118be311c63a9637198e3b747a256d79956316c6148c71181a3c6465656cd9912309462b8c0918da3c646454a8b993631646058c9d184e3c6463740198b122054205890f0b12204c3fd8815001e1a4c35f8167123a2a2c00c8c6c95172a2cb5c932122565b345f18bed17ce2f845f48bf52df261eab66d32115163b1453d87eb2f6e1dacbd997b92ffe3012b5ccc1f180631045f2968f187d3cce7998c448b13242c35f8588ad4730046158c29183e30845f1863529995a4e31a8cbc8b13242c366890b0d661622893c049224d5a1eb738cc51972321c6078bf118ba326462296871975450e3178c9e9e6732e46438c0f18562fc49258c9894fb30ac3178c268b132c0448683b7123a246c48b800f02ce5a4c2c48c39196e047c5ff8ca72d5a5e248ed8de730cd1626b49891b02ce242c3498919123a245cb518de70f3e4c842c48c791e6632bc0b38cbd0e3e29f48a14f33923a246c5f68bef17e21c7c79956a3ad262c0448683b71232003c6ac512ba25630a2b4bc47f241d2c4e6108c5918be30145898c56ad27246c0b38b01121a0edc48c891d122e003c1f4812b1e822b841fd8f5b1e56563c63c8bf71a76316c62f8c0518ae5f146304d3b869e34ec5428a152aa959ce6258c63182a53345fb5665980a0d24600565f97d2308cb478c6eac8b282c1098f1f238e58ee60287e918ad031e0638090ac5330ecc138c58ac4314ccc1a546b893a137a08fcc6b069230e2020c11f00814636c228ca696b732b438f8cba952b463465c46d5a642)) (q (ReplayFast.packedGroup 6 0x16243fd8815001e2b8c0da8cb9181e32ec6398c2b195223d478c41b58b121fec0da89171ead06d61338ae30032401c1c4846b0b121fec40a87c9001e5b5c5688b39198e2e146098bf518ee561c617804904260f4c50689e5085e0d2471888e5133a516c76c876f21460c8c0da4d3b869228fa568c00f08d62b8c00c83890d7e24644878cc918622b4478c8c78972f2fcc5f090091e322f8a571d699003129f629e8ead1cd5099e2c4881304cd006623585891026205402b87fb001e2b8c69d8b97123a3efca3a8b6b2d9a34ec5cb8589102a003c409805715c63efc5b580190ff651d448e846b12361f249ec89172dea1c7c53e4ffb981e1c7c60e4b979a762e5c57182710b12204c40a87c9001e326c6418c0b188231bc3b58ffb192e245c1cc8ca7184e5c249114ffb8a7a593448e8c589a772e5c571827108d6162440987fb102a003c83b94752002326c6418c0b1882325c3b5853d27022aa448e891910ba4c84ae04b9795c609c42c487fb193a400413885890ff632747df8b971a753efeb9b8ae2972f09c42c487fb193a2b8c48d8813102a015c0078b6b16b60062571cae30b121fec48c8cd295c7246462585891232204c6468917123a16243fd800f123211ac48d881515c62e5a6a3ccb72f662ffa5cbcf2b29622e5c6a38cb718d65eec5ff4d4784863cac5fb83c71a8e14f462d8f4988fe422a6a3cf2b27022aa455795c114823d5486c4b97981e30345f08c05183a14f434e871f2ff52b8e5cb8ae3123a09c42358589102a003c64d8c0b18822fb462c95b50ed623dc1e3908b122e54b25cbc91d04e211ac2c488130ff6003c5cb8c2f18923274c34925c9a77245c66d4b97a6422e5c138846b0b12204c40a87c90ed6351c6418c0b18822fb4613959f2b6a23dc1e98d3a9a8f2e5c3b5932108d6246c2c488130ff620543e4800f30d251d46a38c3f188a310c5f2853d0d3a269c76d8d3f122e1c7c7514d478b121fec409800f30d251d45cb876b264211ac40a8d47181230345f0853d2429351e2c487fb1026003cc349475172e1dac990846b0486351c6428c2517d604141dd91e3073d351e2c488130ff6003cc348b970ed64c846a38be31c7b5ecc6144d478b121fec409800f30d211ac92e4d3b8092351a5cbc2710b12204c3fd8815001e30b46088c89198e326c6238bf330d223dc9848caa84e311ac48d858910261fec40a800f0c7e245c5cb94b11a76247448c93211e56570451f8a151bfe318c13897891a623ccc71e86b3121e0edc664863f2d7211fc69b8c0918023a2e5f0850d30c538f631f912b2b4e1c7cb394271972e09c42c48813102a015c83b81eb080e3cbc366957d08ba073c2504d3b8b1209c41fd845b1e9a24fc5708e1c9a63331c7458c8a972f09c41f78589172e34bc49c88c71f5d2e5e1388dc107de2b843598a31122e246c2c487fb102a24fc68f86271a76513c3b28b97092e57ec3a44b97875e0eb45cb8d309a77135426581e311a60ebc1d6812906322e5e00d826495c31d6422e4abb8e22347a36acf49002909c648b8270897330bc6638c77182631841e6967c852f11c484542718b12204c13382710daa0a5c42e891b123a16243fd88150c7e204c0078bf10d465a1c71386b31f7d0a5e13884b9057a12e471e863f04e21b54286891d08d6162440987fb102a1f2400794b121360a5c3598ae11232243c1db8abb172e2fd45f08ffb17cd2e5e6698c150d461434a748c629577610c60e8cdb18d6449c5ff44b99c7a09c436a891d0b12204c3fd88150f92003c8348fbf15760a5c2c48815172e24743fd8f5708d62b8448c8bf71a76301463084b918b53efe31f846b0b121fec40a87c9001e0fa47138e730d262464795800508c202ac9c78fbea0d318fc65b8c1d19b62ffcac792e10ed60fa45298e73153a5bda71ec85d04e12aee61e8c77190231c462a834f0ed61c7c34a94d28dab003c54c42718c7e11ac2c488130ff6205400786d504e24254bc48e3d185a304463a8cc72b4a2fcc1e688ef123a2c4c1a49069157538f636a8271212a11ac2c487fb102a38f4745cc2f18265a3c5fa4e3d801e1624409846b102a18fc36a8271212a5e24286876b11de38f46008be10d46035c32a8a6d13562474b324e3d801e1624409846b102a18fc36a8271212a5e24477965f2df65a3c78c891d17cd09c636a863f08d6246c2c488130ff620543e4800f1c7a09c461c8cd11902307466d90c92f125ab410983cd0ed64fd271eccb9181e30acb478a3117e109c648e85890ff63d5c36a846b102620543e4800f2dae1c7c5188e3d0d2a18fc7358a7b0fd609c46168c5f17e631d455dc349079e2aea138c6951cd629fc69f8a3914f62a7429e850d0ed65ba470185771aba09c4b3246d588d6246c2c487fb102a1f2400794b1003229f436a891d2dea1c7cb6b46d5801e16243e488150ff6246c53e8019296211ac49694f9167230bc6638b85189231dc6098cdb2a160d1c286891d04261c9499986d52f6e10bc5138a072c2e108c68c876d02e23a2aa7cc5890ff652c440a87c9001e24b4a7c8c7516da2ec46038c3d1846143412183bb2e0661e425b54f9801e2a642c487fb296211ac40a800f125a1434a7c8c03183e247478c9332a9f31dac2c487fb296211ac40a971f29f230e460084770486422cb8a54f98b122054b8f876b0a1a) (ReplayFast.packedGroup 6 0x47c4a2f8382896312c420086c71e1e0704be18951025d40f61a3876b07761f4481e505184860eec3e8914c9eff3dfc80dc4070d9e243a7bfcf7f203638fc49191caa03f1b6c36c818b09d2348280dcc1718ca3a0c674901b23ae332c63d886f0d9e12bc66a841f200e5aac61994911e31406e43786cf095e107c84f9050895f28c424f8ce9189a12bc741cc7b12b238fe9498ce6895f12bc658840720022c1c650949119962d8c64786950d9a387480a8c331006305c02b83bb24e203249724d919bde41726a4c347042626acbb04b83868e084c84b46878fea3fbc6c697050fea427c3638a0320e6406ca0d44afa0fa127c35d841f0d763fdc1c88409191e1aec6c68d9d19d20c9c63d8409182e1aec4ac8ce7026212bc65f913502a23a0a257cb41171a03c46748c33189a0d1c63d93a71b1a332c109895919ce19b448e8c652cc22d7c5068a071a7a34646dd92cd2792549c211816f02e2407a24fc91f19b903c607a8ce519d223bc47888f319aa32c462680f1064f0fd435d90371a0a0c9c1cbcb83095d0c9e35d8d050ab640dc0e896fc81e333a44798c4d11e232c44778cd501ea3394193839701e21fd424f858f824a1e7224fd7932f025e8c1d5941e872f33a44798c4d11e232c407a82bd19c90c9e67488f1196203d467286b3064e33a44798c4d11e232c44778cd501ea339471380f10d121a343fa9080864f33a44798c4d11de335407a8ce5064e127c1cb87b9236d127e1938ce9093e03c607a8ce519d221bc61980f1194223cc62688ef19aa236ca0b979c893f23bc66a80f51b1a3392193cce911e232c407a86b319c903c667488f3189a23c465888ef19aa03d467286ad250e1fd4193849f20724fb43dc858f236e43d48b180770bba03c4332458f99d223c465880f519ca127c4798c4d1aa61ab42c7449f99d223bc66a80f519ca23c465886ad11e6313424f95930ab61a341d4890e893f33a4943832701ea33944778cd50fea200c4788cb10d5a23cc626886f093e12bc346812501ea339467488f1196223744778cd5250e1fd46658803182e23cc626886f064e127c00a8261236e30cc10984af1a922fe41e988d90f921ab487a84ff0f062a944f2837101920db498f83ef18f64be421f8ce6895f36443438862893f1ab40e8838b002a0c6c18987c7095e1564343972d040a5bf471f90f4864f03d467288ef19aa1fd46658803182e1f244788cb10d5a23cc626886f191e237446c8bd1171a2d040918d530d1a18243dc938f26f60ec4619846f026e07441db83f504263c1463d801517f227a424f80490506516c63283272cc22d7c5068a070e5e34f46dd8cbf0f064b3433984210a165582ac3c1d12f254a1e67488f1196203d47108ce49c7f14ac03c823690df21bcac38ce890df38fc66a88f5196221bc07a8ce51c7e335447a8cb10d6e23dc62687391b4a28c471392869bdb37b48e84e3f81ea339436480f51ffa3392437c86f01ea339435b890b101a245c48f94a690df03d467286b712164ac43e4880d182e332c65080f519ca563c65897fd11ea33544008ba3186638fc5fc83f510dd563e07a8ce50d6e41f466a88f7121e31341f483f5186638fc5fc558781ea339447788f119aa41f465851af840e46baa9ed53d103d55f639986bf2ee254f2aa0c6ad2e8a36fc3568dd6aa7b1ccc48d885f12424c7435f96b5080a5f02546d0111519542e8f487c48b1316245f28c1f079e30f219cc2a7054a404419c8234a9d3102494b4733a9d25bb4a8589210e65542ea74977f10064052a74d50b1ede5dfca7488031b4953a6a74977f10062484494891b2a7a0154aa083f304b246bc712901105ca08d2aa0d711186255046358bff19de5ab465b92bf18a55506670969518f22fdc6258a97195d0a363df828d11a954f6bbf88032431542ebbf8921123638cc98e54f987e64a5aa74ce1f2efd534e46d88f327eb5ae462353af8ab21ef2999c4092f954b7e7bf976484d30c5c13452939232337292ec8a32639488e0a893a2a42b246465e51e398b22f9c62b8c052d1e317a893cd31193941a65fe8ca51b3e324a814c09903c61cec9d14efd9f7e2ffc64a8c391dfa31aa7dfc9571f4332fc6478bf91866319477ec6a324c53b56a2e84d3280e3b5276cd53d18fd39dec2486011ced2ca659481c3274534ce0ec86ef1a662702756cead17d25f245f14ead9d5a0f4c1e78c069d5b308c1ec8c009b3f30dc60d968f199d2ca69d1934d03d92b8e6378be918da1a8c53c4ae18abe17f404c910695a32fc45f591bf17e512e664e84b919152a2e4859293121d29e66378be918463bf4639499594f234da209c4130ec5162696f96f9184511ae40797392e560ffc9d74323839a1a3a138c2531b3d06d64078da4803332044788c70801f00640da8dc10d7e00645188271123a3164191800f1936162440a959f184e1fec64e8c0b1026320c5dc8b29036a12d423587c911462fb44ca8917194d26561e9804906921dac4778ff9135627a45548a9b140e0a0cadd878320523a1c196850b13290c8e00c81b507de37042c4845b1e9a2b8449f41b5803206d415e8019036a4254138858910261fec1918a8b19390c8e48e8019036a425448b827108d6162440987fb102a003c1918a8b8d5a3e82191cca711de2a2a0dac91d036a099e48c8c62836b09c4aa0846b1236))) (q (q (ReplayFast.packedGroup 6 0x1afc62f8dc11c3a3084990890f076e10145748c0487230e4461d982d2efe317463094e707de2c6c6358c5918be315c67e8df918b5539ec16964e87230e44bbf982d18c231745f38c6b18b24e1c62a94e72d4a595e1338c68a9cf0e24477862f18be1dac0078c690dda595c610932129ce26ac3498a07218620949485657a4720fec62d807319fa315aa73cc212642035c4d58a6d0ca50e46bbf982d18d6316463095b518ba317c2038c6b2036315c67e839118b533f638f876b0f9e2c0c67e86ed10d6539c634564fab6a31aab22c20d20aa46e2b1cc1eb07da1382adad38718a920ce3f08833042241fa73dce7b0512095476f54978d6e36946f18739267a525c2c186670ece564e0e0939682e7547c63140098c5e1b6c36c800902e602142d04021867a18a440b8e5511ae210442888591a5e3544b1781e90c1a41ac26f831b00415586ab08792ab1f27144288d1f20be558649f82291b45557612f8040aaa72b542868baaaa7b1fe431292dcaa4f0d340688370a0ab237c4719054a70f12d4870938712be539e0078c648a0b428c3c0877f041a14129c2c6ab270952e648f8cdea8cf078c3b254618aa61ac49d9545fa6ee0ed2a0fd1410e1a03ac85c848b27565f7407153cd82ee031a9e4c3eb30994ede5e380f6a74f18ac2fe87370d114e9638593910e9e5da253ec76b14f943e687c8652a03f009c80f52d38d2e4b4a0aac8dd02a9375647b963888a742342294d338ed637523e5c0d51a6501863e58060a71f0f1cb2b530b91f2593a8a6c66d229929f647a8a7ca61309b4b225287804e611a017c6a5005d49de3f4970890db23dc43644c1803e130290ec8f52da9472ea9e94d6a38b0d3cb4b49df91ee277a8aed27727112dde1e78b769a6f23dc69b417f91ee4c22073c70d23750246073809082f705ec048417782ee0242091c17f012103de091809081bf037c04840e381c60242070c0e10121030e0618090816302c4048401d803a03da0c2c01d0309006e00d8184824f006c0934129803604a2097c01b025d43ae254838a882f339c60d8c7f082e324a7dfcc0f0dda302a4cad88118e52136a5c94070ec9104e38791f70346104a424c1b5108e20fca45478b81d61c3c292866a836b20fc4238ebf124a1e2c4268995036a203c424972316de247c7df509f986e329465a8c5126162ff27dfd47502ce4c74b6d84051f0607a477e909f1f7e539a84fccef0bfe11bcb9892989f7f5c943768fbf12ae30cc5fc8ec318993efe61c8c53192a2ffcb85853d14da240c7aa4efd997e330c4ab8cc4836b06d44264ed5ae9a32924cac84d1303203c6e8484d907e211c4248ebf123e069498e8db922b906964ca81a5123e1e2c492884b1d7e2124423883f105a4c74b6d8dcb1b8228c40f483ef101a1a4c3599447085a4f4c4c0895718662fe465080d71099260661b8c1b194a2ff46498cb518d2035c1e9921d130128ee24f8bf8932b06944238925123e1e2c75f884b109220fc4ca8a3b194e30746628c3919de472c51883ef03d22ffca2383d327a63bf251dc847107e1afcb624995908e20fc8e2931c834b41e40d245ff82ce330c6288ca51e4a2ff465a8a1b020a1a6438f90ea834b069484f891f2962211c492878b10963afc424883f105a559c0f4915d2db617fc6778c3718a2306cb6083470776090c69b8a19142e34fc57b87b1129614cc9e6871b267a32d22ffc5ff12ae127c6198c1717f231346508cbf191e5b6406b86a3068e265481345ff97322d345ee8c39198a3074629918d194e32543768347077634dc50a8ddd1ae22a1449b8773085a110ca239063080e2ffa0d2d38f20f24a1c237909f123e1e2c4928847107e249ca9681a500d63b5478741a5907e211c492878b123e4a1c9c7909f034a369423790791d7e07a4493952d02ce212c4248a3b068213841db85ff27de32da51dc09b012e18ac51d41a5a71e41e4943909f123e1e2c492884b1d7e2124423883f124e11bca9681a503d2511c76ac3b70bfe33bc77e8cc48bff3efc94c41a5a80e06949d284e112123b543b485ff0ec54e961a0809b012e18ac3b487650d661d229c7d07900ae11bc84f8ebf03ca101c26e81a924e14dee3768ec2a50f36e484f8ebf109220fc8aec70f0d7e07a48ae509f908e247c84f51f3af4a33ba8f8cc730c5e31ba8ebc0c901f605828a6d4752aba554c33c8e6b020a2faa3c5c91f0f1544d64b28cb0a1eb089410250ad98ee31c45f48c07187a5d7c636509f907e4c7284bc69d2e1d1e2e423883f263a21249f983fb10963afc41f8da7101e1e2ca338386a103518464e507399de31a46288cb5183653345fe4e8389c63a0c26e417d82fa02427ced3472a0a0e027bfc1eb0d961d82446c015111a359a51ac6b114693c8676489069e1f178426e84db034e0ba403d446386e2195423190bc9d070c34a09410b879203d456d8ad3072a34fc68c8903274a4e0408588df11c247cc8568f9d1345254604991c8893f1b34949849f12150e4e47086950a7a23d43178a7b155256646cb867b04961ebc39080bb07260c1479044af868e5bba24fc49f263a101c67480f1095e2544bbf8cbf1942339c3768f7f191e335483b8cb10a7a1c7c34a932d1da2332c064880f00ae49c25b5c6c7121525464a8849f19d125468008e82896303b42008057276e12c41cc8b6b0a4e) (ReplayFast.packedGroup 6 0x7160e28b928b0b327c60a8bf72d1e332201acb93105a323401a888328d500d66468585172600d42a6884f19e62d8c029484f972615343fe87bd038b2204b274035991a07145b18cdf006a0fb4ace43a9ab3a337a01acb6319be00d41d783b1294a43ac89241c5991a16140298b93105a18a41d4884f19be2a9c36494e7002a47ac0e294530a5d213e5c986290ffa20b442743a9972618a42c280530ffa20b41d48cdf109f23345c988812c750ea631486c929ce213a01ac58517261ff441680350aa215341d48c791d6a014c4b18cdf154e1b2431494e7286e213e42791ea9d6b0464bd595d4875300d42a6855117261ff441694a50752337c96381cf284e58ea1d4d4a507de49bcaae83ac806b540c496858517261ff44168eb52dea04640e081cd039e010402987bd0f8622041d494e50ffa33cc31480351612145426e91e111ae544c17393d323455bd65c987fd105a47a43e2826128d60052a81cb931c1b1ff42a98eb51c1a0494a814e0d8aa638322c2c82d172616141f58c7907e65ba64b18cde8b0b09649e087fd1ebe4fe40e6801523d20c3419997cd0b0a2342b6ad7db30011d063a1874100295aa64678fab11415a969318c9ead3f1c2c798567d8f9245449e2566586764e42963d1e9258e49bab00c49d284d540e8f493af01ed536e39b873b24df47a400a8335119d20c62ac855b024a5eac07b41178ab2156c08b465fa3d2234230dccc91072349a0a4d3f30992536a019c61b182a580466f83c91896197c41883b71f7a529cb3284991c920eb4937845701560524a278033110e52520a4ce490292540a937c4dd09b6052419d926eaccb3384b00964f99be58ee4aa8ce2ac531b2c8ea56019062217430d4831982a0edca538c3107aa337c74f8ce10c36197ca538c1518620f5466f83b71062327cb868c8d20ee3cacb73977f197a059c3768cc9291b084c286948d195d529624a8497002949be05583868cbf305430d8c7907b60f3466f865d90ba30c230dcc1517ee0f6463c962918962fdc60a83d318620f7c66f83b7294e20b474f861b2c76580230dc495092e005424684991d3e3704b1d964f1d5e49bca4d8e730992186c32e865f294a178ab27c231015635cc09486ad2efe24aab1dce9f00f2526c110927b232e19d2b14cc15078e2fdab00d197236e02ac7395513a7e6137426d81e9067601eaa4ad44312a551ae3fe861f1199071e44087f320be4dbcb0a8e12830b06140e3801a830b03140e38184a5971d34331857d29b947fe354855b0d11478e0f1946aa35f4d84a9194429eb317742954505a6060eb2033c0670b9a1714282905d2c0136f64388dbc9ddb1ffc9404d6783d634b2632c839132d315692b8651216647fa610c6291b9247a46b34b6387ea2d8a589c7f51b4926161f7891484cf595c0b9964f18c905ce96586c90d9a003c634826718b23bb40b98be700aa04ac3598c2118b652548e88a7713ca26148f18f9118aa55645bb91af2c5126160b9812b18423bb45f3826718b21acc62d91d114e22bac53b89e5001e31a44c28c552ab22ddc49b82072f4d26163598c5b02e604ac3fd826718b22c4c8668f5884cf099c4c28c5502e659f4a738c64930b099c0b989850fea3742a73c6bf1ad926164c294e717ce05cc62f966518ca1fec9f48f6f121a372c7108c572c76301441283b718764c847ac80492a262b9c11c91a118c55996634964f92ae5992a73d00129cd26160b9898507f604acb27569787d2097cb4b4205ad6a4e44495822105760812b4bc3ad1ae65a1e0e68128acfb259463456618d7e3874920889f2382175c9d34eedacca595c0b98eed18b21afc6b6969ea59735b40b9502183fe08ba776c26718d21bb47764ad987b201247188ad920424b2aa54c0ff019a317632a92a302852c4e6e58c2117ce035c62b86950c5a19b431f8c3b2642041461083bd18ae05cc7198c051626260602494a925150e462a9872f0d110d1669b88e11ddd05ce1c8907929ce315c1a28c592efe3174317839118c22604632800f100e43346348c3b0dda23dc6d2901518b6544c34a853d0cf629ec6ee979709fe05ca4c0cc631232247c634895718d50d164c091972cc10c2e15d82f1040a0c2c1a25661acc25996c168c6aacc30e4435f929d18ca257c62a55b581ee61aa4c0d5b52c9e4f8c6308981180a30ecada8c65184260b4635895f18aa40045f383910d7e36e462b817f18b636fc814986b272e4be4bb5564f98c62464b5455b598762604602839118c2201c9f4890b1c4256d462b86c718b630840bf8be6ab6b0e444038c611302301461d8e211b72316c62b84b117ce480c6d38c54930326041c8538f880a2612870d86b0ccd2bc63e8876b153a3a9c9668af099fb1a7429e863511ea294c53d867b1b2e040c2e14af1953a1fac87392d7235a3482574c4ff1b7d0e46c16839118c231ac574800f19fa316c5788c3b21c21afc8618c0520022f9cada8c2130ee204c62b869d271d56d662d8be702fe2c0462b538f98c2317c5788c3b19fa316c635876b18ae14f49c08aaf148201bc776ceed18b92bc61c8919715d2003c5784cfd95d2003c63583910d5a33f46e090e099fb0e443568c5f15d2003c6308c6b11de1dac61d90e11e6a3dbc83b8e1d2dce36fc6028be71842209427f8243271e1e0a574cc6b18c25a9463483912b6a)) (q (ReplayFast.packedGroup 6 0x1594b738c15110a14f447a8f2b0f5e2ac409f814f18f20124a2d8cc8a2971a5434e8c9f200e2fda875c9210b0942de7c18f909d6b038c0b047478e8a1d1a5b1c33d16c533ce9c891ba96c718a49ae4885806a334a213d1812721053e01a8f2b172624b44428cdf12aa338c4908cbd029e30c45b18033278a109c19d8335288633cc6468eb517ee3e5c64f92010692230a7cbd39122d53ad66798c8d125a221466f8427063e00d45b193c5006630540a78c310d4e241c56d8e3130623f2a679c88519be25546718b93084e0cd4a21833b006a2d8c9e2814f1862248465e892f0c5257a45fb8cf30ebe4e4464f8e4d8c5e397a679d3bd0d7a3932213c88519be00d45b193c5029e30c44aa8ce3125e2e4c4168e4519e6510c00a81e3084e1d9c46b8821277a360c35e8bf71c9b397c64f4427925a221466f882d172600d44aa8ce316c633cc7228015093a5254a2193c50066053c6188921197a3cac213862918c632341a49201193e353465786a90d124c447e34d4d81ea18d434d8b2e99e7548c44486291042233a5b1c88519be25546718921197a00d47958b93105a0cf45b1849b2a46362431386290e361ce43aa960f191a32bca288d2d18c61a6c31a8c4b26162fda5b1c82d1726221466f895519c60cf4722814f1862248465e80f5006a3caca21801503c61274c1184e117ee0edc1f58c4b068e2d8c3148c8d0d4e5b549008907193e2b545428635195e1aa47e3868896c7053c6188b93067a221466f882d12aa338c722801503c6127427083eb18960d1c1db9443124232f407a80351e5659f43b388d70d26205c4838c8d15aa48045428c9f0c6a452a0a7c88519be25546718b93105a053c60a833d16c6126c24e8baf9c8a00525b1c33d149658140f186272a4653ec00a4aa787ee0cf424c93431cba52541d681e32831053e4428cdf12aa338c5c9882d04da2a9c625849907c63924a898d57075a01e43139639015646bc0a79570954f3324496888519be00d413693c5006625546718921197a03d47958cd304862a9c5b18a850c5e18d464f8caf0e72385c35480fb0d120e7c2998e4d14312d8e01a8cd3048609b49e2892d006603d47958a1515522b541cf8d371dde380c483846f10d219bc8018cae954f221466f895519c60d3c461c92318c5221644288c3154d2ba63e8834704260db45068a071a7e346477789471a6d2a9e5c986bf218630544969197189600d46648cd3048600cc5fb93e927c63234618804902fe084c6578ae90221230e8008885925e00d45c98c9f2efe32f4442970d1992323466987cf0a1a5c34203862f2dda015c93880c90cae29cc69e885d2911221664f80352efe32f43178f2b17262fdc46187c9102620546468c150d4622146188cc9247214346578cd32656294c97048c3910a369c6184885806a33246698c9f2efe32f431789311e562e4c1ac808518960fbc0398c8d1f2213c6b478c14810b23dc1a38d2b1a4500d65c980351896021466f87fb09e22204671892f1262256463c94e70256405464f8c3117ee0d1c1de8a750e7d13c60428cdf110a099c5c987fb105a233401a8c4b09e2338c47994e7025618a464f89291862323465e83470c5e230c5fb86a3077a035c8138a6d14ee26ac4f28ef10ef23322461c08519be2e4c2788ce30ff6230a442cb93010a337c3fd8035189613c4671847f110a2fdc461d01529c522160428cdf172604ac618843729ce327c3fd8035189634d439fcda5195d13c65c9808519be1fec4908cbd006a539c0958da51246327c6189321195e05cc3768437244e3a7c5fb83b714e90216042959c884f078c461862725f502160428b932c76041e39f9600810b20b45c992c7010a2e4c442895519c62204a4a4085810a248cb1d408588de1f245c987ff182a24b401987fd191a22140838ad31a322b5451280f5006a312c631834f010a3f6411f963b199220e423788311242127465e80150bca349c21d9582820f25544838ce30d261a6c3539443195e490c5fb4085999220e459e8c6308de03d46258831172606c400a84b3124232f40428aa7120d02160b78085069e2b545698a251502346421184271fb20e7449a843b03ee041c0de86dd0db613c48714aa78d261a9ca21862126c22fda442c885093658ea442d63b17260cd444287fd191a24b43ff80330f9203d401a882d1242509c4919523197a400c3aa8627195e137c34d8635085a4fcc4838c3126422b5454287eb2122332201ac03519c651bc5538b930ff6372a553c03529c920c641b8cc8861b23c47cb41c58dda3b4201ac1c5172620b401a84990952129c63c80152dd21fec85b8d4c806b07145c9882d106200d43fd9775119900d601a830d195e24b466f869b01ea20c438d8921197a18d40e28b9325ce305401987f1120e2b4c48186770a6643dca214831838a254a186c1c5154e0c348018ce2861b2a9c1868b9316c639f41da88310ff651ba5b1c12512aa1e7466f4aa7861a156c09b8c79154e00542548584954f0c3409b8c79094e16164ac8ce2861b07145c9882d0b0a0c34427c3ab0f8d0c365d786910d1a1cdca70830d0029163e39b873b002916165c981c52006338c6b7946e838b2e4c4408ce328de2e4c8f481c50b1e32ba0e2cb93038a2c5c61891e9006a539c64f862d282e159402b858502321b341fa81e102c5) (q (ReplayFast.packedGroup 6 0x28e469f8b93188230fc286853d2b6615c4453877e972729ec491826712821acc35f84ad2c850d06a3a8cd5189a0d043b5834f2d210d06aad8cb08517248c682891f0d661afc36486cd0d2624841338e0f21aa24b41459159172647941a08c2f191632745fa90812fae0f4c748972318250d066468cbd193e0d0437697232009479664f8cbd1862498c5fb4b9384ce25042568921172620d26f3cc2f1bce32ea41accbd106a30bc6f3cc9d24c62fd25c9d32128ea24b44518267128212b449083b70b120d047b68f2b17263324ae089ab14f62aa4572914d18621c6c21b8953126e379c43490810f9258ccb6386ed190d456614590d504ce341448f86bf0d921b34349892122b22b8cbe583409a2f5b645f183c7183d2b8e49682670d2624841db890923ca345c8f58e332ab22b8c64f8c3108e234d45fb51eb9802303c605926317c14796490826d06810976a0d901d0136025c12e97b1301213dc816501da03a506a8acc28b21aa099c48f86bf0d9a1a4c490915907e60d028dad33b2929456648683ad281246d21a0ccbd193e2fdc6188c1507a6498a145cd05123e1b3435f86b322b20a2c47c8cd31896387c5d183e91c725a5c3fa86748517456486a8e0f1a0a247c35f86c90d9a1a4c490828b14f6377453f8cd3197a323464f8bf71c3e1bb460a8ebd0a1a332458387f507f62b6463c428ba2b24354682891f12821acc35f84ad0d921b34349892105160d046ee8cd3197a323464f8bf71896387c3768f551d7a14cc2868cc90fea42c49bc43418d9a247c5fb8a150d261afc36689410d6612b4682828b22b2383c4518267123e334c6258e1f2a9e49ac38d8c7912a60fec44b8895002a078c26e84e108ae0d02145d1b717460fa471c80fb257619e414581ff0e3619d44a98b07257946d63db9494a2b3435470782671a0a247c4a086b30d7e12b436486cd1242456441ac835233732345fb92651895418e3769062906b29fc69f8a7b1ae2377447a8b89179a2cf465e8c8d193e2fdc376853d0faa07e48318439106a24da8acc79b21aa383c48f86bf0d9a46dc5d183e91c724aec14581ff22aa099404d831912a64794c17514b922e3382875ce1f2162429286ac9171fe9383e48f8cdd04ce341448f86c90d9a1afc3498921001e383c6708cd3197a323464f8bf70dda4014403890d076e498c6188f411b8e2e8c60a8c792406312a802ccc9006a4c8a748ccc7110a14349a889369c1f2204a4a89530ff61d446e44d9597e2035c64c4d63806a1bb49914d1798a22f946228c411806498c7078c1e9a0b247c8ac429784860a5a4bec92304ce1b343598bef0d7e325c4908ca90d262c1c1db9263185204ac1fd8e9083db243c485881f2eca4d349d1840503d9186e4018d9486732c5c1f982590671092e68b8614806b186c66f824b191a00d45fb9659172520c630d8cdf1726092c9f48c8c806b04c41258c8d1726186c66f8813029e00d441686290d92369446b8915053b0a7491a461b829e56722cbc6350e42040c33c45858a96165a298c73725b1115639d91b48883182c450424b829e31e412596e8860b1ebc18287aa8497053c5c9824b195e186c65e85310b0a1104418862f08a920c66258c31029e31e421f8bf7110a00d47958b93010a115664f86ad151511061258caf0d6614c4625814f18f2186c65e88851726375c60a897d11c620c4220845519c6248c0b98f4508e205b486a48318b0a2fdc60a8049006a1594b7385311896053c63c83c30c3632f41258caf110a3cac5c988e30c7618f44188ce3124605ccb2685330ac520c66258885182a090c0a78c79106233249268a1917122f347188ae1894609fa4bec5311896221460a8243029e31e42c28bf7078623dc01a8f2b172625f40b9966721152ab635188f722da19441a8835314e625ac51c92c48b0b092c65786bb0b0a107c6184585910a00d466487cf049632bc35d8531189615940a78c791e562e4c2c284ff0a1a1df464f8ef92a82199c5068c15019238c46b1856720a116160a78c79087e221401a8cc90f9e092c65786bb0a62312c7958b932c2e084cb428c148a63092c6578565006a40145568531206e466c6824531829e31e4802824b195e15945568035172643ac2988ae10e721612875c0770c4e17748e04ae1a7da13dc570500584964562556d0051c4e30c430d8cbd049632bc2b2814f18f200d45fb8dbf079e327c06b86a31e22099c4bec9591246338a32ec6ad07ea0fa46df424b849632f430dc14f21d631e2125c24b1896221429e88f5029e31e401a8f2b0c6a186c60a938124062aa45fb8a85068e197230dc6350496312c442853d11ea00d47958b932dda2fdc7aa8a7b1e8257946184455829e538a125c24b18620fa48a588850a7a23d43368565029e31e401a8f2b10622e4c496885d0f3e389c5fb8c1500665b9c35f8049193e5dfc0b38e73197a081c3e584550e3a1c8430d824112f91156376888516063322125c24b0f3e2e4a125d14b110a159401a892d182a00ccb7391eb007608f422a8bf7199201240a78c79087e221429e80351e562cf45c9882d04262f3457889e914a62aa41418579155a092a22ac66d1992401c01a85652dce30547958c9f2efe059c22a948ca3d700d42b296e706b2221429e88f51e561ebc5548a9d23d62fdc8038cc9193e1434a4351eb806a) (ReplayFast.packedGroup 6 0x1c6c39c8c290c6a425a02fc4531ab20a2c4858b971a0a2f0c491892100be205496f81390e361ce41a0891709ea32c46388965196913d631a8cc3197e25946394341a8ea1dac133834109ea30fc5f28c430d3a4f2a27ac76b09ea1dac145890f076e17c44b2940a8be311c47058965122e2ff227acc6d187a2fa447b8a3f14824994638413992a60724594405f88a63564145890f076e242c5cb8d051786248c1338921103e102c00784f50272400c6f1891f08de03ec63c842f00be2854ba3803525b6562c601405f8fd6570447b805e89eb248449182670be20a2c48783b711b618bc31a84f50e72400c6f186892c6211bc0a689f10cce592cb8b8c4118de49dc64145f1990e31146078c7324ee3d1227acc852aaa31c46219277181904e63b5881f001e5344a3a87c904ce5b5c4d689a7150a26acb668a271a7a38c469f8a15140e14f4b6381391d4e422477a8ac51aca2dcc5c78305041a08546038471253e19cc0b688e71a4a140c2f884f49ab3245c48f82990516242c409890f076e1f245e1892304ce114c79594a7182a30c41098781154a27946b28ce098f70a64145890b10261f242298921186232f43369475294e3cac31a89ab153651e43c0486fa94e3cac4374b979a0a2f0c491826708a60a2c490891f122e3cac485890f1b8228c43e483f31ab2129c4a9871b0e7232bc5cb8813294e21be618969310de334c47a89ab15361e0477f952512ca301a437cc7b182e21bc78c8cd4972f0fcc6578c31197a18d46e08f2b04ce2e5c8938cd918ee304c64588311c9d2e5e6e0826711ea2e5c51f96cd0d3a29047354d59a88652542548015220e188430e881e9a0b247c49196e104cd2f0e491826717860d2486d4bc3923e0a2c6b68bc31b82245c8564bd3acbe31b25e1c8eb1786247c145890b100630525e1c38917a6436c48f8caf00620a2c6b6890f1bc61ce4bcd922317852f4e136838917a65c7c68b83bb24ce308a5e9c91f18622f4c48b846f0cda248c133891f08a60a2c6b68ce116e6337450389651a3231e4933966a97a7247c145949512a6245c04d80970e72243c6b68031076e436c65788f91242114c48f892304ce32f4136805707120a2c31a8bd3147646546708f2f305d2f4e0828ce116e6323450780490d3a38d24bec24317a63bba395c1e30029186e24d849d002a510c14586212a0d114e48f8cc88517245c48f86bf193e1cac1458d590936510c24e8015112a186c1fd849912fa247c09594a71a0a1b2470f8d9d12821acc35f84ad0d9a1a4c6cf80c907020e0c216888f27e6081c70986190f8e1d9429986e908a624dc5758e01153e26a4bc68c891eaa311a6cfc91f19c225f435f89410d6612b4349872b123e1b2430d8e1f124232f47448a7115d629cc69e8a6d12060a2c6ac849b093a005444a83fb093204aca538d051b3a1bb47008937085a0dfc1038e132f1a1f1c6449839188d3566395861b0256247c856497d8e56186c095891f12460a2c36486bf0d662c1c3fa891707d20fec87581c92f26561c6cf94dd03865d743b2461b8e56247c14586c90d9a1afc359897d0932129c2548015112a186c7568d59160e0e946e24ae3801e2ff24bec97d0e56247c4a086b30d7e12b436486cd15c65f2c70093f51ab20f1c1de8c009c1723e494a4ae392461cac48f86b30d7e1b243668caf15c6452a700c91f0d9a2fda4bec72b123e248c145846f0d661afc36486cd160e1fd448b8e010392102c7058d9f213e2b8c4be4e0b8fea22047a9900f050e53743ca4e018fea126c719901c9b3f382c3154b938ed61434484ce011a751cae35993e7122e1caa426cbeb18da30941a4842f079e29d2395c28b1726129c25480152886247c24c892312821acc35f84ad0d921b3434989210e5642b4310888728521f2440389091e56213464f8bf7191a00d47958cc90a1a1dfc5518dff1afe511484092e11f7d21366528c9317fa333c6cf80051dca2132856cce1200b31e4748c96519b91cae2f28267128212b4b9183f30f3e3a4453d872b19c231e44b28cd51cd6323a748d4a704ce334c47a95c1069224343e48e91305e3382748cca1191e332ca5d8c328e5724845298a7b155231e467084310e56322c64e90811d211cae4a08c8d095a23d489d8f2b0a7a19ec0de8cc90f9e327cb1e83051ac61caa5c9c8eb273a2e4c4918267051611bc4a086b30d7e12b436486cd123e0d3ca3a919b17ee2a0c0828a1d073a40141e38fa918294016935889b215a49cc6114b938d6651d4491826712821afc25686c90d9a2e4c6448cc7188e2fcc29e834f1eaa47ac53d4b938d6651d4491826712821afc25686c90d9a1a4c4908b93001e45643b590051bba47949018c41188a31442869314a4071a4c35986bf0d9a1b244918267172645648029475128212b41a791eb923e57028f2d643187d40164a084ad14f640128acc00f28ea099c4a084ad1242322c64e8c49210214341a7916d2273247c7954b938d6651d44918267051611bc4a086bf095a1b24366869312420d045c98c8b193a2fd462487e10a1a04141a79159142a44e444d839d185e0f1c6d38c13123e030479594a72379456664e8ddd2b82511448c90809727248c13386b30d7e1b343648941095a0d0498b8b93200b247c8cd4e0f989624646284b938ed61acca3a86bf0d921a4c53d8a7f153a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c420d82831156252a1bdc957199630ccbf493091e2508160f386b300be388448796611c4e0ffc38593910e1a207c22991630ab21ee4333809106f6564410244538d664cf4346873b272e5a042958666887b4904c3891f686831d7465e420394ae39ea0f3d077093e079c101828b92be43fa101c05f1ffd079e83b815180be4c720a7c6b312161fd4359975900ae017c83b814f0d161a3439b89f10abe007c0a8820303ce1d3c1458797169e0bac49f931c8517122c98e420380be05743b481ab003a0726386931c82a318ac2ed8079169d053e359890f02a2053c38d93a30ece17f499e414f81f628c483b87f500be053c48e931c829f017ca5886b3121e0edc133909b263a246467194ff12962bdc50b90132551017e145805f253a242c487880d0022053c6f181510681053e9f3805f002228c41458d8d123e4a7424f885d121e101c485880f101a1f244908cbd182a334c63c8c31029e24740e4414f9896090c1a38c8d0a7a31e459e8bcd1712099cb33842f1e8a593450a8a190ee21dcc3f58a251a7e10f47e9842128fe21b44fa816f22ed0046145805f253a242c40680110682053c6e08e1d123e203c6c6820286831ce4344977d274500460a7891f0516017c6e08e1d1216203c406890f1b1a13340f1801112a6080c344868b0c16186a101ccaf0406334a008c28b00be243c0a781d51b8238744918267123e245c1db890b101e20346c6929d1242250438d87390e9e33841a08665019232bcb97820319162fd4624869d002245d47624203991a30541018bf6868349a42568c9f195e569c41a4203989605fc618414f923e053a0f6c8e513ca443a0e4c96519c1053e8a5828b00be4a74802405f851625040f68e1d0406247c095805f1d223c0a02fc05f040607b442e814f0516387444a812b122e248c133890f07fe0edc71381c91926158c60d8c7f196a31445fe804911f21a74082926b1c6a286a14bc07b27221d7c2eb8662840707b4145890f07fe0edc4858e2710ba38740a781c900be114c490881f10f6248c6258297068107b60a781c900be21a4229828b1246247c48b894d1216099c27a8f2b03da22244438815117222fc46080150ebe1d9c0f081e30dd22a2c2338caf25e2099410181ff05e24e44bbb84b9193e00d4993884c83db13d4145890f1216017c4a6891f029e5d9440f889d080a39dc0f644f58516243c485805f129a053c4408897112a1edc40193a3002a4bc40f081e30815053e0e4828b029e3874491891f1ffa3704990891718f632ba0a7c1c900be21a4229828b1242247c49189171216243c5808ffd0532099c3e483b71e5613d4713814f18fe314466c8c1b1a823d1227accaf2dc221ba163c31b058d0726145873909ea4da439c828b0d1613d414c8da510020a2c02f8139121e0edc3e4873910d2114c0e480151126245c7958923294e4cf413385330b061d7c3b386e902a2441c91c8dc1292e436c62586732a4a336460d8bfd2d7e3292339c4371ac224dc5758aab2e4e4c4c60944f58516017c6d281390e7213d444b88951bc6570c00a44f58516017c6d281390e724cf430581ed0393247c44e41398e72222444388bf002a1d9c0e0868a80bf0a2c491805f1c3a217471381c909ea1ce44a9933d027258c4345812b2d05186eb40855e89eb017c1458e2709ea23aa2f8ca670c2913d602f828b1c3a247c63c891f195e017c42e84f50ac6248c133828b1c4e072470e84531216243c1ff8921076e0a5c1a0812b02721c6c48b8c93212e2ff22b1c921122e32d431a8cc289eb0a2c491805f1c4e072470e885d08a6242c48783ff12420edc14b8341025604e438d891f04ce44d427a863512ca32fa27ac4f512ca28ea27ad70f0d3a32321a0c267069e2484a3a8cbb195a31dc5fa863524d647ac50a429784ce0d3c3e4879b0ed6207cbdc800f08e253441a0843108e223dc3b5879b069e090c7a78297142a2864b978a9d144a38c46548c85177a2de45f78ea7084618ec31e804902da2b820e4c9230516017c70e8e271216243c1ff8b01100221740e48453076e053c86a4341981e2f8460686351c150726145873912a64cf43458583039a441a0a7c92104ce053c48f9584829f51d40a78c0718e631dc61e8c71048618d43b5908a829f51d489a8965197e313460b8cd50c6a1dac14b405f972e2f0c491826708a60a2c4858d5900be30bc645814f18ee0d0465687391bc6254c48b81cd0392336448f81ed110a3cac40a8e4f18250d065e1805f029e31dc6ac8c8b172e31244908cbb0516242c49182670c6a0d0440a92df02722fd438d9096868324845e1805f197618d45cb8c4911f2248c1338c2f029e31dc2178453182644e46a4414f92422f0c02f8d5919162e5c6248c2f0516242c3e4890f08a6499c2028bf5103e304c925800f0c36327466c891f200620c47959475195a5cbc5c1405f9ab20a2c48783b712162e5c6828bc31246099c22989210ed6017c9338405103e003c30d891f20060d04625947509ea303465a814f255d13d63b5972f1a76269c4d58a411a7e281c27a8c0916e6324a27ac53d1eaa4e045f04341983e30945f18e3d1801017e229876b1ab20a2c4858b971246099c02f8c1f184a308c1a0881518025934299853d0ac630a21a0cc231ab230945cb8c1f124230ac5e1892304ce0a2cbb28be30272) (ReplayFast.packedGroup 6 0xcbc209820527210ca61bd8cd106521acc6c6977f198a243c1db8ce30b563254653861317fe1a8c48c8cef24ba48e461c88d1a4c622be49382668653228c6718919263a12b465b85ab192a329c3098bff0d4630740248ce306f6334448c8cef0fde23446e583ef0fea336c7ab977f0a7a3314376899d18723c248aa927b26ea03ecaa5867b065229ec53f842d1ae228e449b88af0af1267637683ef07a6498c8e8826714da373c4818f1a91a312b465b85ab192a329c3098bff0d460dec6688c1d0fde22d466d87f527dd22d665b8c53020a14f41218f5523da2a0c4708a1d12c9184e67189190d9a3fdc92e437b99c60dec305c91919dd0dee3ba85ab192a30743f788a3105e19cc1bd92390c16072460e8c3904261dd464a8ca724c2343483f460b983a228c339837b247230e410986b3105e16ac64a87ef00ae40042038dc1194e49c4629907f019228421bdc8a30ce620bc3ba85ab192a30743f7805706f61b3480084072d5a432493880c91c3a3edc6c88c3886f7338c4938cb70b5632545ff869d114619cc60e87ef105e24b43ba8ce317ba2d345cc82670c2630e4bd4811f042610dc1e988d11aca24946298f5b06f6281c6629713170604142818d19120626743b78679060625c430546138eea228c2d58c95183a184c66d881f0ed62e8c629834f1a8d184e451867307f632dc2d58c9517fe1a7460e80490fde20bc3ba8ce327c62a2c65384ad0c265a5ca5d8b670cea24944f48a53019235cc6629061204e08e437688b514e209f45758207126e10b47574613996e1a7402487ef17ba2d345cc8c531eb60d3c1e38105237a52a490d839d0eda1dbc4b694570a72184c88d4b2983c64bea562c70b238116ae2d58c392432204c67189192d4d16ae90c88130b5648644098ce30d9224646e08c5319d241e4668803119b6307467796bd15892b863648d6c958b33bc1ac9079290116ae67189190b552b0e4ab849e95570d1c4d54a8ba7c6387436496ac9223040c07f8d0e91d71a8c48844f589ea23aa52bcd852819293e881958114f525de3ca81ff2059259665b8c531eb659d2488c0d709cd23e65368903259122b66d3945489eb13d466e48a78c6a32ba27ac8f909ea5bc239fc533061913d648d8cbd29fe13d44868dcb121638cc2038693114e327c39f862f0e3e25da453cdd109eb229c27a88ad18f240045fb88eb29fe229c27a8911115a31e448d8cbd100232344018965195e1c7c34e9197195e40044bbc91d2ce5259647588a709ea53fc3fa8801039122b69c688ea914f244448d88eb197a53fc3fa88010c5e18d464f81c9195d13d664f88a709ea25946188977115a2fda4a1ca9d1bba4e7c3c148ad91d653fc3fa8cc9100232344018c1519ba238448887c90d465a3c618891d04ce0d3c62583e9000a116cb7848a7928623aa27ac8eb193e53fc3fa8cc91002200c488891b12ca30c44bb8cdd17122cf45e68cbd182a32345fb850d0d4613d454e8ddd150a20cc32a876d0ede03344b8865101aa1bac4cb44f591d653fc4018c15100232344bb8bf700921a8c3fa8cc90a1a244448d8cbd19ba1f2443489e914a615ec2bb88ad114e14cc8df94b309ea08e41e383d904fa312c63c820708b63aba4bbc8eb093e5624b78496591d6327ca7f87f5199220044018965182a3234b478bf711d6257c3668ff718f1259624f979c929b3b74907491199ba23e6670895711d7017c67148e58d7e5adc48848d1a32e208a455d6c119b12296075866a913b10dc6914893a94a4c7c00a48858a0e1e0a437c77511f63f243e6886d898e336a42dc11d08aa40e4928873700290b9e24c83ed03d658e426e82e724aa0eb2426c45b1d060dfa41ac7f107be241a3dcc67327351ed634e806e8ebb1ab43fa880d1b7d0e3e1ef86a700920e3a38bc383045a39041c04673925a054230dc0dd000e5a6a276c53509da46c409985768c171c7439089a280330d644a0801911e630f4a0b8c07064e236c3fd907d1c422f4a2c1c53d0d3a3f3a16ec31505ba234227ac869115a293c3e344619b9a11846e6822d09ea0e122b1c51f0f2d13d66e6822d0e2e122c330879688cf01e442d92b68023004461a8c2312c630dc48b895d18710c2e49482668023004461c8c2312b230dc0078ac2840b088c233892b1d7e0c2a0e4c1e70d66081499e868d0e76072422993972d3d0726102933d0e76017cbab81c9065d12e64f08e792a610cbe0f386b3248247dc9b9876928a64e9a102c6b31c42079c02f831d040a5d5c22a93730392576c920431d8d664592102c6b3121e0edc71087c9040a079c02f80c9065e13fc27b8b3b22c661c459f807700f2514c2eb88030ab61ed43dc829723821c6c39d94cb09ae134c00a831d127e0aac25c892719c6529c60a8ce11992545c55289e52682084caaf837089734c84133943d06f612e44ab8ccf186e314494c952511e60dc45068a071a7a106c82e88a5129512e69908ccb189a30ccbf4847f042647e49eb437b99de33446298c39179e33a2197c0c90d66243c1db8e210f9208140f3805f1b7e5ad43318b871006156c3da85590f721ba438593910e1a39e420585b12a9640a46a980150e364e94197826712560adc415831d105a11bca1e837b19de33446298c3912ee3c521bdd32106f6333c61b8ce717fa324c6289525009223cc1b88a0d140e)) (q (ReplayFast.packedGroup 6 0x149435e866689d713ac84143698b96172449b42d3809241842f485c70b8a24da0d6c7870f02142c8e1923114060b4c4c9414b866a07acafe84e100d652ba099c07900ea1c62047c133011e05cc6778cdb19da3074a648cc517ba2d345cc9391194e46340d694070bba449441181eb089631ac1a7814b0ed633444fc8797192a015c1be8ec70d4205943eb86b5196d052e60e824302e633b43ed8a85142a2aa456a839f0f5e241c07d866f0d2632dc0a5815e835b4e448c68ca70266336c37481ad196e1ad41c0814b8dd206ac070807b0bba17641b48c950a96164c0a5868c86d305cc6768c1d1d8e1a8456a8ddd213906b60b98ced183a1f6c9ab80c9070104ce1db8c1d02e633b41ea8c3907920f7c1ed8c8102664fcc2e981ad011e314c5ff81eb089605cc411944f04ca0b041b48497294a0524463c87f19c50da61d981192896338a099cc1d02e633b41e48c5307aa30e41ef8bff07b632041db808f03d604cc0d5807b0bba174c4118c7b09ba12349c5837f04621e44460882b19c504ce60e8173026633b2047c17319da307403585e100f606ac047813387aa2d3c61c408f918e178403d81a703560624035882d02e633bc66d8ced183a1f6ca6486e9224a208c3878ca7231a023c18f88c9066a04cc5d18c5304860da434986970ece49e465b4369a24a241c56a8adb1bba35c47188653126e09ec103836918720fe41c34ba382e633b4892904707da32dc26e8697091a241c6358ad51ae224dc21b9539187104ce0b98ced183a1f6c5ff80530d4a397c4838c3915aa2b6c5698ddd1c6234fc68c86510ca613fc099928318a504ce1218281009204cc64a839f0b2a238468348c78bc201ec0d38189118e2e8c9c8808f80d605cc6768cef0dd2336c60e87db105a31ec89284df08de258ca648bdd1732329c8c68cb117fe1a9472f890718722b5456d8ad31d5237746b88e311a7e34646298653126e34dc1218bdb11c20d3c1d087ad0f5e111c080813305f617d40474cb1905a57f41fc83ed1872477c9504c7b82e633b460e83b707b6138c64048c782e6231c4114bd39d3a2e7a5e7c7db0fe2325488f8cda97874d5c65b4ba382e6208a5cbc92122392dde0b98c1d07aa33b25a7c3b707012bc662983c918392b1621a90dc955724fc8fd80ef09152a2e3b78a1186aa26aa502d31f2afe0eba501c191032a051a175c2eb035201ea4b7ca3b194232fc626937b196122d665a8bfd0d3225bc89447178c46148c2cd4613901a36da2d5d35327990c2e21b830a897f2ecc33a41f185ee20dc41c899713362814196843f235a07c44b8443d92ee506a197c0ed0e2d05360a6986a86531ab46b68e7f1b7d076681e8aa882e730742d58c95040a33a40078cef03b2539c35f8cdb0fba0ca47138c530962090c5ff80490c260f1c73f929d1902227c668876b065e114c299843d1d4659343748aa9156205cc4938d71027e00d414084bf126d0cbe3138ac4865316ac64a8c1d040a33a40ec94e719b61f740078cef187237444038cd104260ca465b853d116a2ffc5188c53065e3a8c6408aa90fd63be245acce929ce336c65b853d1eae37444038cd10ed6084c0078cef0fba2f745a68b9900921a7430983d3232e320421f865d09fe5ad4662899d06da0d2c5788aa91169267629e8a0d0fd634fc45ac30519f919763ee8e8121bd0ca660e8c39040a33a40ec8dd1100e3344109800f19de539c66d86bf0b56325448783b706522ffc6df804909fe044486f8243154a34f462989e515da465c5b98c8102e610fc4938375006a032449b86e90cc90ca60ec820519d2539c66d8dd1100e33443b58c1d042616ac64a87dd0d7e003c677900114623204629843f207a585c4f48aa920a2159c75141d9840a33a40ec8d6d065230e4bbf918d040a33a466d81d90b56307494e8cd12d5a5e24109876b21be2a6c5188c5329622aaa194cca7040a33a40078cef2efe3314376918d19b607642d58c95183a2f745a68b991c4e314c194839924724a746d48bff19023344b5680490d461dac72987cb155a20dc8824329840a33a40ec8e27194e003c677977f198a1bb48c685ab192a307466d87dd196e4324309853d17fe280c40396ad1de63a8a0eccca7040a33a40078cef0b56325460e86930d661b3465b84ad17fe076466d977f1eae1f743098cc50dda0ca461c8ba307d2201c7398cd12d5a081c3b58f1c865333a40078cef0dda14f43ee804917ba2e644ce91d1190229b46ee983d1abe33f4470830483b330742d58c950d9a2ffc02486b3095a32dc3498ca7040a33a40078cef17ba2d345cc87fb025630e4bd480d707a6506c194897714ee29c427f89c713ca2baca548c5d020a314c6e5825f19025ebc21f81d916ee139410390bd20be1bd41bdc82d126d0ca665b8c39283644a427f8976840b228c671891906521afcb6285ab06f6334419486bf1b1a336c1028cb71146338c48c8c1d263a0cbe629832f1929184e6298cb70d3a22d446f841391c65eca197c6bf200238745ff817f187108161bd8cd106521afc6c68cdb1146338c48c8cef0b56325460e87ef03ce243c5ff83b70092081462994b124ba090c91c9029187236fc1a3986b124e03ec9cb8267073e47dc21b8a1514321ba46b88e31228a0a02102ce211ea21afc4878d8d1232370432e8e27124e115428f85272b6a) (ReplayFast.packedGroup 6 0x1d443aa84e1119e0edc3e487971242006427f891f19be32f46578cd3191a18d434d929b120d3416405928099fb0fb424c8d8912a6221cadf4b9790160cf41f582a8863b1b5c82181f32a65006602f801883eb0b64a1d81f480332e3c5cb831d00320d2435f817319a2242c40a88191006072466d8f572e263f8a5c7cb97063a00646b88437171e017c6688173198a329c3768937105e5dc46744b8f971e2e5e00c8b96863b006467e892102e60c743f5843706921afcbbf8ca7266638ccb8c4cfd863a2e3e00c805f171d32c6bd1958698f7229c5424b8f9bba331435f86b30d9a329c376970a863b242c18e88070ce50c7600c82fd00be05ca180c8f71a6e090cb2a42fd880a3eea00cc0190602465c35f8b8f1b1a528c6dc87eb086e0d2418e836f019245846b28dc305fa2504512892d2002242c7d487c918f6255c77e96db041228ec5c68c4d191e2b348d6847f048601244b895cb1a6e27dc50c8e3105020bd48694b8f863a0c0400c82fd0d7e1fac487840512ae4d3c665431d860200648cb82fd128224b4bad83bd12ae28ea180c67305fb00644ac82fd060247d463a43018032539c4ac82fd18ee23bc35f87eb086e0d243b58a850602301c5b983d30776402461e43018d7e0d6440a96ed0f3e38842c48c7106de18d4064916118e50bf600c94e70d7e176451287eb086e0d241ac91972186528c8008ac31aca0dbc10380c922c231ec5b991f519720c045c08b8f1eba11fc17e95ca86032b34663947119a50bf63f591970d7e430c8008ac306de02d40c582090192081c6e194e7294635c485e89710b761bc44fb8937105a434c17e83010736285c57b894b202e1afc8b0919720022a546d28f35063a114a63dc7eb086e0d24561836f1aca370ca5185d9144a35c46018be116ba304c6078f5d08fe032c56695cb059a07cc473896b0de2276449b883704312b0e1ac8d1718060ef45f0464b98e64334622424fa1a6020c0ba4019849e0064bbf83590c962b0c64d80311c661fd46e58da504b92b0e325824f00325dfc3f583590eea255c65087fb202a42dc559cbed19fa0f4c605464b849e0064bbf89570fd6192c1a48437121a1fec4018a3b221e305a325c43706920edc202840707de35941b78cfd040e035c6828bf2849f00644ac8c6f2efe1fac21b83490ce63a7c91383b71cae2fa200cc9591ae210dc496824f0c9647c44ca8c7318de24dc3398c7b12b22c845b680190ef1192e12789410fd610dc1a4864b15862acc1db840507de35941038cfd196234163fa87950062353c00f949c99fb10dc1a4836f1aca0d645b990452b3d2ace12789410c9610dc1a48b071962255c74f89411ae210dc6508ab316822e3407886ed0ef224da658cc9b19625ca2561d0150ff62b0a325c7eb125a192c80a87fb1df9192e64c843706922fc46ca910f06de303c1db97ca849f25643f584370692192c67e8c99197231cc1278bf1113a443c6229723181d093e80a8807049d33f632589590fd633f46378c9b29aa201c8668c41202a2fb41de8d65193e081ca384cfd92b225043f58ddd0dda255c63d8673147622748e88c4d2eae5c9263dc4370c5e1bb41a48c7b18ea32c63f58ddd06b232c462383ef00e632247c88c1100ae443c5f986cd20ee462465580c90d2a409a658cd2317e6101cb8696ed00ae304493883bb1f0931ee6b88437126e20b43f58ddd100e1e443c984ff040e194478f8693076e24525a7c94111de03c4a588cc7219a31da325c959128235c421b892d0c962ce464e8b8519764204ba78c77126e1de47ab975729611de641b88390bb228943f5843706923fe48dc876d0ef2239c86e90b526bd192e4ac84370692255c477876b150a059c8f88ab3193232fc32597170d66430a325c7eb153a084c3e8864b06e52ace0b387eb086e0d241ac862f19421acc861959f18163c7c1b983bb07a60324620904717d917665598bd50bb22ec4582c959169d17662ec8bb915662f543f58bdb160a3594103808100fe01f402e805900b63dbc5d08213178a51c46934bdb95662f545d1cbd116a3255c5a7c05f17b92c168008f6f173a0f4c5d04ab593ee4372559c955120b2f7448f8bcc907725543ebc91f17b919be1ea83bf07ae2e845d48b9d067a1264b1c45d99ae210dc1a4866f126e1f5c5ea80f512aa258482d862f150a24145e285d9178a03d43178a8517a22d44040807f00fa0174582805900b6377440487f3176a40fc3508acd0ee642cc41d89711565241607a87eb248e241484845d98fae2f546b8866f086e24dc41687eb0f261e4410384ff1e3e24142ec47d7969e2f043178d710cde10dc49b808100fe01f402e805900b60d2402f8bdd12b2255c5d88bd10fae40fc4778a850ed62f1441d8807219a2ad46d29015175242ac7618bbc8faf017c5ee895717a225645d887eb086e0d243fd9015173a443c3eb4b4f8c7e1fac369977f20b625644ab8bb117a22d3c3fd80d7202a2e72337c63f0fd61bb45e0866f17aa5dfc5a780c901ae2e743668ba31b1a2f125d1c6cd0fd64ccc5d08b7316be0edc1dd8bb1175249c4ad68984969f18fcbbf808100fe01f402e805900b610dc1a4836f06e60edc5a78b9d0d9a388cba9821326662e825a7c63f2efe0f4c3ebc89d1742505c5d4466f8dda255482d41f58ef207d22eccddd0ca22554317905a8b8b))) (q (q (ReplayFast.packedGroup 6 0x182429288090b211a1632d8019289207ac11a8349086e1fac78f8373019221ec6a48ced004e0edc2ec8a25067a202c69689b108de5294ae594a1295a062c05a82cf00da4cbc66f42cf83d634b45c88d711bba06c40e881cd2bd2500464886930d821ad46518cb30c5a2a140fd81fd059e25c42808ebd19be249490342cf939a265c0ba82cf0dda24da11ac65b00320d2421b87eb1e3e0dcc064887b1a9233b45c89449004e0edc2ec8a251bba2a741ac8415199a1a14a568c4f1eba0eec1de818b016a30645fd833d03d61384a5f8235036207440e695e928021a4c36086b519466034659862d1d7a2a148dc86ed0eda3fca11acbfb03d60cf427095fd199a0324036838b06364bfc3bc876b046a337c66b9401025a1ffc937923f0d6a157400f97728ef32fec97f8c91199a032401387790c7e1b0406e89b31b861f243c08ea718c9370e15088cf2ee601ac00f8b3f0cd51de66488ccd194660346ae87850f92573211acccd0ed6337c66b812d0ffe49bc91f811705de04bc11a46858692006432d84370fd63c7c1b980c910f635246668ced1722512401383b71ae237743428c1907a62fec0f59047289e53146e2811900da18846e186e9126e337c416887f230245f49c887789b8b056c0af86cb00ad1de66608ca302ce1de26e1c1eb2b5e1da43b286930d821cc4651980d02ce481c32849b183d62decafe46858cb600641a484370fd63c7c1b980c910f63524676892d28920edc1ac8415067a26c45fd80d719461a1450f86211b3f23546acc87d19bd287e19e94a509c216dc0f18b6300da01541994685953a1f24a6b87ff1982532466b876b150a1e0c31a84ff0d0a32ca4d8c0190cb6512443d833d04da0e241a484370fd63c7c1b980c91a922e4425a8027076e289454e8131159607acafe83e108de529450f8a2129422dec4d8818b016a1f2440b80dd246235746484d49a8920edc1ac80f507aa0f5c4aa811529e62ffc19e9047159607acafe94a516f6535c40587ff2e2633447f18cda96f718847d588d51f5a3ed25a1c35907aa04541df8c3d1ace5522565c33d2c7121ee32d80191f851d5632d8019125a228c411465b803252e40cf8341925a0a3e48f967a83bb4d6ca21419f924200646b88437051e20b449b86e9033e07741a08d490c6a19c432d8d588ce321ec35488bb30e5133e5a18b90868307740cf8d71086e0a3c41689370dd224844a08019125a0d241ac841506821ce4a21888909360cd43aa88d50b6e0edc2678cc10c6a32ca2dbc4db28ba6012267c7c911be20b43f58a9d06de03243328669277a13fc3c4877f191232ac6a68cb8868307740cf8d71086e0a3c41689370dd2248400c8a250fd60d2420a8d890682254c237849d0932528436b84cf19810d066c4834083bb067c6b88437051e20b449b86e91242250400c892d095a481c39c8963132a36240ee8341910e1cac97441dd924224b46b88437051e20b449b8019240e258c4ca8941033e12b439c86e9144a1fac801891f08de37144c494a10c421b5c3b28c45193207ac6918670833f35c421b828f105a24dc3748921003224b41a481dd159603d44b18a8506821ce4801887b123e37144ca8dc31b1212748408b7b242e067c2ea85b686830a3c6b88437105a24dc4908d9f123e0d026e1c76b068220fc64d86ed1971367e1a4828f159603d45428963082a00646b88437105a24dc0ee86e90fd6367c6e68dc31b12254c24e8499099d370e07a892d06b2510c24d8755066a23546e184df3056517403d8b270cd21e248f54dc3a68a07a44308f2a8eab510c24d85db11921d443aa8dc29b9b31dc3b583a9107e31d26e1d82b00f62c9c3324d9f86920a3c5658963003235c421b882d126e077437487eb125a370c6e6873d2886378c7008e351b921d446cf4e35a8860cd448f91a906b21fcc3fe91ef1c6a3f6c1b780c90cd219942ef8753305601ea71ad42321ee58e4a2f4e01923e00641d44de3a352561c24d87f3180e590463a4dcd882a0d2400c828f1ae210dc416893703ba2b2c4b18dc30dd21fac4a9891f1b8a38446c484ce9b8b006424c83a8899f0054310875f0d821d948dd84ab2a9258bc267836f10c2235406486692242177c8c94dc3820e38426dbccd72926337c542883f0ed63332565c94100322b2a6cfc87b118a4b2cbc1487b8e72400c3548e17237661cc3448663039a1884462979313e10776374892110f6220444388891176510c00a87650ebe077443095c101ea524c35492069ac31ad49884d599a9218d46384d0f97222d146874d499982258c6394b4392c62db2187c8cd119e1efc3de86210c520c3c5a182629a8f00643f58cc1181e590465c465b92c632ca18ec95313123914310833b099e4e443b2428f80320a3c48f83a8851f248400c85d9144a1fac6b8843706920a3c48f8cdf006a32f45c48b3d1992196c07a9641126e359460a86f10de608544cb831d2b8235063ff8d07820e4b1a147c0190fd610dc14782071e3e247c32dccdf0cb60f5c0f58bf68cb70d6466f83d5077e0f5c08a8c4b17ee1264696428f8cb6127424d80152886391431088870676133c46687650ece4e444048797051e533c27b860e8cb724b46838d891ee2254c44394b70f2e1e4c0f194031242230445f91e30eca1d9c32d94069a0f417c39c94431112548c19a86290e9a) (ReplayFast.packedGroup 6 0x8d401482070bb22a0451287eb1ae2377421b834904da084c1078ccd09420dec1db83ed06de313c0648f5d08fe062c05a95cb00da32442db86930d821ad46518cb30c5a07ec4bd899b217a273c4fd84eb21a614ec04186ed02e916de13684371ae22a042ec80190eaa08d41038029049e255432d8213041e1fac1a4837b076e0dbc0648a2507da313c7ae818b08fe572c036805719220aac05a8ce5199a128410481eb026237740ae8cdf107e16dc31f89251982481c49b91090b821a1237cc62126c11a162dd862f03f61b6434a871b1966046c43f90350d1116de41f8b9101ba55344d78cc105ea25aa29dc209041e33945c880291bba14ec34a8ea080db33340f58ce50c5257a4365880918ca47542e2871b0dd224dc41688d7066a0cec036917d0e7633040b386d90b8244221bdc0190cb608d4103824f0eaa2554672826d0426333425081eb0bb228943f58d711bba10dc1a4837b189e3d741dd836f0192062c05a8dc501f6404c50d8a410b6e18a4af486cb101231948ea814b039e01b22dbc26d1b8a03ec5c880291922015c0b286930d821ad46518cb30c5a46c40fd90bc86f7006432d8235040e093c3aa895519ca24b41368213199a1284104820f03d62e4401485d9150228946b8843706920d6420a944f0b6e32cc1bd94d710121fcc660805719ae18d438f86f9159a27d42f290e9113a528449b86d90b82239a1bdc4371ae2093c00c875512aa3394496826d046a084c66681eb289e16dc1ac84150d0a015c37c862113620dec19d86c1260d1be60f5944f294a01b4b1c84dd02320cec8d2815a8d0b07ac49686cb18ca4754a52963909ba0cec8d145b7a27e015caf4880918ca1cec03644a1a98a53c4a64811d208e1ad41f687f3094206ac68a424f8cb60064496824f10450b4ea7894c907d6096491f424f846a081c3aa865b003217643f5843706920b4c4aa8bfb049e084c1e9910f199a0dbc65180c90b6e5314a6491f720be1c3c43045b797f635c41038213199a1fac88783d3235a3e6c29d85b7126e1bc46608cdf0bf320fcaa645b7905a1e4a29dc213199a083c5c88029040e35c485e82f50df2442449b42f5959a335c8328cde849f00644aa8bfb05a616dc4968359082a306417a8c4f077a093a17ac3eb143d093e4aa801917f61fac21b834906de035c8d68f9b17220b4c2db8235005217645128d71295a313c7ae847f2b9607cc16682f5126e093c4cb86f913b625c436b82190eda2a12127cd71086e0d242ec8019046a16dc16989550fd62fec7cd91ad06de035c65194ad144a313c7ae847f2b9607cc16682f5126e1ba406485bb0de214ec4e689f7049d14ee5c8802913b625c410c84e50eea4e4a17acc19067a2e44103882d25022d8c02a82a325fa06c40fa88370f2633320fac02912f6265c0fa89cf12e22a1431d817485a725543e485b7046a00a432d80190bb2289454e843706922e445fd94d719820b4c60c880b102e1ffc6668c912992335c10a820d159a1dac5428ea72086239c55a42d3803208d4a6b8cc10f92196c2ec87eb1ae210dc1a4821307a633347cd91ad10121fcc3bc8c9119ae0da43788049126e171c2e082d30a761c8c43885f914a215d2169c019046a535c3f58349086e084c6668d711982176432d83d31f3646b43bc86f1126e20b41038cdf0f2e13e41078029172208243f994c919ae2b344b889f7144a43740b7896b14ca25b44048c9100920da43e4875521d240cc68795cb05e60bd443982ab002a0a0441581e313ce27bc45f841b1afe252c169871b0d261d9a2dbc0191ae210dc2f285b712aa1a1449b889d1467535c660489d80322e4411a80290bb2289421b83490de61bc443d84232a660b34806487b8de21bcc00c8b91046a196c2ec83490dae05c43bc8c1910161ffc66694c919ae0854aeb4779972200a410990bd199a1fcca648acd19ad1a1631085b712aa00645fd8b910f92179404c82350052196c2ec87eb086e0d24416892f29ae33043bc816f02e205b4342883719be333443f880b10121fcc469918118323244a648cd7063e0f4c8878049159a0dbc651903301924e4414091f713ce32cc090890300dd1de611a80290bb22a0451284370692108ca998949090612040f995ed0db51a1611a82d9105a006401487550bb2337c884887f0426234c19e8c188b6f25543108235040e00643f58d71086e24b41a48359082a2fec3428ca301ae443c44e836f1832313c1db833d05520a8446b805504b220b42db89370756481c51a8a328d0b006411a83490c42081c3428c19042633343bc87310c1a1cdc66088cd196618d4bd18db68ef318843bc8fab0f320cec29393912c5e01ea342c621067a367a11ac65b00321fac21b892d06920d6420a8f1f06e60edc064887b2892352467682350d0a2fec1de80d707a6313c6518c19067a202c50f8fab1f5a18843bcc85510c24e44b174685846a196c00c8349086e1fac78f8373019221ec6a48ced1722512401383b7150235c46ee81eb0d0a30646e283bb189e411ca278119298a32cc03685e50ef2328c3168a8506f6535c40487f31982481c6488cd70e3e1b6449b86950ee21dcc2e08fe50b410dee3108d7118ca0dec7d886e9126e20b46ac88cc86f71884398860d240e0dea632c6212bd256bc30686e906f70dec46647798c421b048c4936100ae)) (q (ReplayFast.packedGroup 6 0x5dc40b9410182e610241f98bff1dee314a067c6b1072102d643088552ad101b621b83491ae21fac51285d90032196c3aa8235040e00a40368ced173233a407a80b5183a2ddcb20820906de3344064810102d606247cc8e8720da062c0678861126e2ffc65384232a662f3c0f586c10b8a0bfc8b08c9500ae417c662815d2312336c07d8c53159a6174121847d12e22864b5089f71a7e444c3d7416b82021fac21b83490cb601b405a8b7706de032400c8ced183a590466882350412415c07a875519d22e6401482070bb22a045128d711bba05ac0f9899b132e27ec4d99043150a442449b86e90dda329c2e28c9523ee1fc465b869b120e2b6c5698a391206437430d84ed11cd07ce3698b7706de03241ac83690de224dc41685c70b82338c0f98ca7231a444436c86510e361a84af48c9483e72ddc60e85c5179e325402b879720be147c0ba8bff03d61b040ae918901f6617450e8adf120e1a6c65b86652c56046ca07870f057621fc19d944b11a617ec27c41758d4e55cc41a416b8fd6196c03680b5003233b460e964119a21d546748235040e33142fc8ce28203006432d9448816b196c00c94490cb61d540368ce9067a05ac00c8ced046a1764512834906b202d41db83d729e62ffc56594a508de26c4ae594a129ae07cc1668cc502e20a5205ac65b0eaa01b46748235040e1fac21b834906de032405a8cd102022ffc06b8ca702ea199440581f58e1e34520bac65b00da02d466887eb086e0d241b7810117fe035c653875519d208d41038a9d1ae2006467682cf00aa2e5c629880b067a0a8c11c8c9501ea1aa465b8105173e287456f8e3b2839040632d875500da33a405a8cd1101610dc54e8d71046a081c00c8ced0fd60d241b782cf192a032419e816b04da00a42ec8a251bba07ac2018d6713620a84237838b2b9607340f982cd02be086434986c10d6a277465384ad03f6266a05ac65b00da10dc54e8d71046a081c00c8ced0eaa33a43f5834906de0b3c64a824f016a032419e816b01ea176410a820d0fca0a540808bff03d6100c6b389b1054211bc1c594a504720734629815f07361a4c68d41018692176400c865b046a01b43aa8ce902d608343f5843706de093c05a8215052a2a746b8820719da0b3c64a87e5067a09b407a8b99005204c406b86a700aa329c48382a905462b4c1f582391a32314c5cf839b02ea040423d8cb703ea1aa414d893703c61cec95242cf81920cf45b188171caa20b4980893717fe1ba406b8ca70b8a1af4668866b2a6e13fc8f493bb19b5093e3f5843706920dbc064816b0cb61d540368ce9003233b411a85d9144a35c454e84232a6611bc15581f305fe0b346b38bff235a035c653824f03c60a541678b631caa171435e882d23d2334449b8cdb0dd24eec27f866a859f07a40f1846f1ace2ffc19e8029040e325402a86a705520a8c1f584d318a611f40ba8cb70d520a6c66893ab10c20bc214dc23901ea2e643f2890715b62b4c69f8d19173e03ec14d8cdb04a6095ca19868c85375a84701429584da33b407a8b9900522a743e494d71016205c3ff8cc519a20a6c64a424f8fd60dbc6b38bff01ae329c8d680c9067a09b467680f5173200a46b88a9d09c2137c1f58c5329ae331414a8c95049e1f2440587ff19a20a6e66d8969159a3a9c690424f852a0cf46768207049e05d465b429596c601ac107424f8d52093c5b1806b23a9093e19e8bff19da325402a86a723ee1ba4387806b126e4a04434824f1a2a3342127cced01ea1dd4699886d0069083e35e91d482eb2ffc082869f04da03d45cc8029040e325402a82a304722e7c50d8a1d14822b7c8d8890712d61f94b99416b8cb61d540368ce9003228943f584370692512419e816b06de3a1c0c58bff2c5a108a0b5c65b0eaa01b46748019289233b4512835907ae53cc5ff8acb08de52840b694d7198901b632d8019289208d401482070eaa196c00c85d9144a35c46ee8437125a0d241ac8415049e255467281eb00da306419e82d3080634b4afe846f28ba572ca5081f3059a083c14a8ccd0432202c4ec89dd13620a84980838b03a205ac4cd836902ea02f40b88cc10536328c37a865685371bfc8b5417583d634b419e840310160a844d8838b0362398c5c8896b05ea05d20b5cb91031205ac0b6886112d633043cc84e50a521bfc14d4295944a00643aa8ce503d63064696846f29420b3c14a816d14650b3e512846f294200640b88a32852b083c11a8a2500321d5467281eb183234b423795cb059a07cca50865b040e0b4c5c885d91ae2377421b8349082a0b3c14a81b103a207d449b86e90ec645ac349837b307e328a0fac83703e90dee36086b52b410a560f58c191a5a0c5c201820705a60cf45c8838b096626c497983ab29ae0a544b48163227e2a143608166841f08d451280190eaa33940f58c191a5a11bcae582cd03e6528432d820705a600a42ec843706921054064818b016a083c66682cf062e0dec1d5984e86f733345c88ddd1f72500434986c10d6a328cc068cb31d7a18b437a922115090b3e00c8c190806196c11a82070eaa3394169833d172217646b88a9d086e0d2497f82a1247e32443e494d719ae33044b4816f10f63a9c0fa8936841f02d40c580c903d634b4201833d10160b3c4d8838b054101b632d80190eaa25546728b91049e) (q (ReplayFast.packedGroup 6 0x2945d0820387ca080a1e2c3b7014a2e843378ba9077e0f2c1e28ba5173a2ec40f58685067a359c0f993f308b62f6421f87d78c4e4d6c24e9443002a1d942f094fa8f73258411b466f8cde2e741eb83dd174a2ec417a86848f1f0b3c5ee891f1a4d0bd60528ba1154e1e3c17a47a5901627123c7c33d059a116c1138ea91b4607a4697958c8ef3126459994948eab02945d087df0fa62f14a9e8bc88cdf0edc32d8ba507a22ec40f580a5174214ec5e8833d1ace57f433794a517ba18844aa8bd91a3e215c22e95fb0ec9196e1d58bb103d6196c342c53b17a1196e1d58bb1014a2e845508aa708b60bd230dc811275117ee0768d1d044e503a2fcc45d23a9106638d95e8814b029420c8bd50bb20b4a166c45b293108de48b8bd884670eac5d840a5846e17ec5e88bdd00fa01fc02d808100b20174119903f08322f543ed8963176202945d283d50bf2241c30d82cd173917e60528ba50bf62f445ee865b15a90b3620c8bd5014a2e944b18bb10bf62f445ee807d00fe016c040805900ba08cc81f87db059a0fb45d485f913d2196e0cf858b92462eb2166c69308322f544b18bb103d617ec5e88bdd04da4d6ca2195e926c22ed402b86210d36058c2c5811b1779029620c8bd512c62ec42fd8bd117ba01f403f805b0102016402e8233207e1f6c13680a50142182c5d483c904860a047188adb120e186c5ce83f90599186e5ea86a70d3e1a945da8bbd177218a470b873925b235ec6c481c10b150b3620c8bd504da2f742fd8bd112c62ec43058ba9079201f403f805b0102016402e8233207e1f6c052824301420a047188adb120e1a4c0f5935b288657a45da8057059a0592305c3e31aae33f4a2181eb289d17ee20c853b17a9106620c8bd90bb301f403f805b0102016402e84f99232349a20cc419174512fe06b86a31b6910665828bb100fa01fc02d808100b20174119903f014610645d284bf0bb22ed43ee84f9231e58f427f907706522e745dc977f01ae2f046da92a3204d13e603e807f00b6020402c805d046640fc5828bb108322e9425f85d9176a1f745298a5900da04fc5d685f917520fbc866848d075a5d4c11c84f88bf301f403f805b0102016402e8233207e029405083bb302d176603e807f00b6020402c805d046640fc05080a310265c3479a8dcb173a5b645de9475175204141218bd2897f1a4c737807d00fe016c040805900ba08cc81f86931b822ea412188f7174a0d1c1dd80a501422ed43ee828113ce357c68c839f01f612fc5de868d121614cc4038e032ea512fe5d4807d00fe016c040805900ba08cc81f817f0d2a2e748008bb888332c145d884190d26387220ccb05176259dc6e3807d00fe016c040805900ba08cc81f97530ed61f4425f8ba904862c145d88bb52472106225fcb05176224b403e807f00b6020402c805d046640fc6e590cd1b821f2440997530d262ed43b584bf091a12645ee88ef24722ef4b0484190a7a294411c89031ae60c3407d8bc10cfa1c6c79344bf80fa01fc02d808100b20174119903f219a5d4c3b58dcb10262ed46e086930f920fec13691b71c7208e420c90d71cfe12fa20ccbbd2c1223d429e841914a108ce040807f00fa017402c805b0466349a2e8c5170cc51706352870d177116de29d8bd112ba25545d88bd90a871c344288b1e845f59fc117453b92c2256c11bc23717b112863f389068757258c1d58bd8859b1a8435382cc8757257411bc91717b908ce1d5891904662f6411b8bb10f72258c0958bd4846f369c250423392322f641198bd112ae1f5a119c233046e41945e24237974a24645ec8237047213e44f485d90a7513e610980a5014209e413e83cd07aa0f4c3f48bb117aa2e74b868bb4846f0eac8d04233974a0eac136808100fe01f402e805900b62d2c27c9753046608dc0ff807905da150c5e88879206a1f122a1c91917b20eac05280a7105e1f8c4b08bd50f7e21a445b8ac1003214ee4938bac89db20fc27690fc89f309b45a583ab09f214ec87e8bd08a7709b45a584f912322f641d5896117aa25dc3df888b072113e648c8bd907561e3c5ed84ed90f2249441585d126fe41621d5c91917b20eac250c83b17a910fe4aa8bdc87571fec5d1439192ae040217fce1d02a10aee4b38bb108b60aea17acbdd05a725545ec42cf92b62f42166cbb901da2e7215dc96117b10a6e05080a7053315e43d28906852b330c1868cb4849f448c11e8e030bea150a11ac1e30eb6571a0f9c3f92bf905ce19b807a82d701ec9c88e66820305cc14c810102e63db408081732e46314c4078b6f17fe07cc48586b3196e04147ad8fff19de329c64a83b707fe101461c8c81068e10fc74a410183e6329c0b996ad0202200c0b583b707fe1024485840507e630e45ff86b31902314c1a38cb71d26476a0b5c1732f96040666881f3192a336cbbf87cf0ed646340808cb70d6605ac6748ce3121e07cc6538c9502e60ffc2048c3917fe23ac48c882f19dd04060f9977f231a33146688cdb0ed632543e796ad194e05cc34a853d11ea08d400796ed102a3d046778bff00aa30e4376810122523c7453682071abe5f84152423599b632540f98ca72efe33146688ce919c6182c376882f264507ce88e81f30d7e32540b9890f12160ffc4078803187233440e48cdb1eae1dac65b97130a7a04020f9c6bf02d7) (ReplayFast.packedGroup 6 0x57fc9ad8b7b2841029e2988bb5007e2ee430d8bc50a762f4409c80a5174225744aa8bb117b20cf442889c50143347cab0403f827202945d0829b0a762f4401f8bdd12ba16dc5d8833d138900fe14d853b17a214c45da80a5174200fc3ec8bc9110223b201fc29b0a622ed41e280a1014e067c34d803f0531067e29d8bd100862ef4354819f0cb61c345ec429b810201fc03e805d00b2016c14d878e88e313e45ec429b8a622ed402d805d00fa01fc04080592ea61f940218ba9078a17645ec895517ba416c4918bad069e0a6c6a68bbd0d52067a14dc0a517421dac7a98bc8833f25545ee8923175a258c5d88531176a010c5d483c5014a2e8439c8e170d1203ec299865b0e1602545d2819f05362854353962508e22e7232dc9010cc917163108fad0ebd04e62988bb500b6017403e807f010201640528ba10d0a202cba9861b1772171481f876b11f6535c5e087c900862ea41e285d917b2258c4aa8bb117ba0cf44918bad069e35345de8739123e1aa409c831d200647bc33888c5256a4c949b092248c371a8430d45c5814a2e843ff86848b83188400a458b8e16462a238c46f014a2e846b38bb108ee11c42c58bdc807f02945d085330a7a00fc5e445858d82507a298c2f517ba130c3dc8bd089870bd45ee80a5174210fc11bcbb112c608da21fc8170c523ce4a218e5516c60cf4443801503c6478c0358764859f0cf416743ab80a2100c0f58fb9251e073c0e68f97066e608a17ac0a5174225744aa895b17622f645e8802196c60084169c8571a3d0a4e1498bdc859f100c97f42bb81f65892149c955123a2f62051c6ed1d79010e11982f505260aec5d283c50142028c1d58b9d00860b3c4838add1ce2051c06480d70b8a2ee2167c07d00fe016c040805900ba02945d082930756010ca9e903f10220fac3aa82cf17a20cf44e28b6305a66012021c2f500862ef414980a517420fac1e28bb500aa10fc5e482591a0651342998bd10eaa0a6a1d5c2f500862ef414983c5014a2e841d58bb5087e2f2468187f90a66189414d8acb0eaa2f4221fc3c50fb214f414d43ab83d60fac36588111f7201447d396cf02321c5c03d81a90356616c00a861d1faa3dfa17ac043177a0a4c0528ba10d261a7c34b869b173a2ee45da878b10225b3c9d5404380fa01fc02d808100b2017414980a517420fac021903f05a60bd40528ba1178e0aec5d283c50142028c1d783ad276203ec07b812504aa3b7c5ce8015028a1554738868915ba1ac471d8bb485eb02945d083eb05ea0b4e14980a517421264a528bdd12b62f44405833d1f5620fc5e642cf852602945d087550fb22f445da885116c50a4e14982cf05a61a1217ac0a517424ec41d783ad178e2e7409282551dbe1a94a6f8bb885a71a4c0528ba107d62b2c5ce86a50d4e1a7c5dc8bb5177a205c3148585276e0eba167c293014a2e8424c94a517ba256c5e8862112aa2f6416787370c1a2ef472a869b17690b3e34993610ebe17045ce429380b6017403e807f01020164ba983c5014a2e8414989071b661d543f28bc917a22ed412c92dd27825292149c05b00ba01f403f808100b25d4c17a8bdd05762e941e280a5174202840518ad515b62b4c56e8a39120639c4149848d175a01b45ec82cf1792130c07d8145173a04745de92c912362f02167c2bb174a12345d6806d17b202945d083eb0f361f344ad8bd1067a0b3c42b8d2f1a3e3eba167d4a50c4202945d0833d092e2d8c4699595176a58f46a5861b0d121aa45dc429395ba39c416983c5059e02945d083eb0142028c5658afd173a347c0a2862710ae03ec149915085eb02945d083eb05762e941e2808100fe01f402e805900b612644918f5f122e2eb481f8bd900da2b546d942bb8cb610fc040807f00fa017402c805b0a622ee417a83ab2ea6186c5da86b105760494337873726d1186e1e280a1014e14343f297d9120d0eae17a8531173a10fc0528ba107ca0f14050808100fe01f402e80a300b2016c11580432a2a3c2495d8b0d207e032412a8edf028e1a2c73886b115ba2ed43ec890685eb02945d083e50fc60bd430d8bc485eb2e7421f83c50142028c15d80fb028a39c456e890707561f7c5d882f517a10aee5ce843f014a2e841f283c50142020403f807d00ba028c02c805b285a40fc6d98add1ce2051c064838105762f4417a82328a632e7421f80a517420f941e280a1010201fc03e805d0146016402d85310fc61af44369753107650b481f8db30f9a1dac56a8add153a39c40a380c90706081c78087829077016c02e807d00fe020402c80a5174221b4ba9843f078a028405180fb1076051481f8e7115ba36ca436c3e50c3520ee0528ba107ca0964a06880526051f8e5ce843f078a02945d080a1010201fc03e805d0146016402d8bb50fc65034a1681cd01f64dd409481452a9639c4a8a8add2ea620be3f289068fc72ed421f83c5014a2e84050808100fe01f402e80a300b2016c81f87d92c7a296451c89c715b6051c6d980c92a2a2f12298c43f078a0284040807f00fa01740518059014e016c35484550cde1cdc29886890d1647fc5da853301f640fc3ec857920a60512337c0a50cde2e8221fc0a517421a4c21f8b9d0d4a1a9c34f8bb9176a2ef422a85310cdf005498784a7294a2f744ae8bb0887f02945d0843f177a1a5c2fd8bb8887f))))) (q (q (q (ReplayFast.packedGroup 6 0x14ee2988ef5099e2e045588a1d155e35fc14c80e716f216dc489853b16e116de1db83f31a7114ee0738b79053200dc01e853a8a633bd42678b81155e35fc0738b79053200dc01e8b610a624ac41ff8b710a7738a44878b750d26429a298c29916c23bd42678b8115522a7455880e716f21e6c5ae853116ca0fa4713853b1c521adc1038b751aba2dc2298c0e716f20a641cc8b59143a04fc01d803700720f1c1cf83a104fe0d3c10385b6899f2ac450e813f01ce2de414c879b007600dc01c84cf16c249cc5ae853104fe081c29d8b65073e0e841a785b784ce26dc5b6847712462e6229dc39907d238a4739453181ce2de414c839916b249cc5ae83d924722db2267cab1143a2abc7388299099e2dd42988b651a720edc1dd8f6d16b914c614c80e716f2184c5b8803700724254b918b5916ba035c35195b6899f287409f829901ce2de401d80371c4238a4403880f076e2e345ae8d391d9a0fbc5b642999722133c14c44f98e8a56c2274c6291012477217ac73b2d950a761fb8ddb101608ac22c8d1481cf039c14e815380be2e62073c2f517221f345c087d3171a039c41f8b8881cf13a45ca82f50f9a2e043ed8b5d0fb22dc43e98b8d053a2e640a98b7d01ce23d427c89c916e913e6336869725721bb453d8ddd1d7a13fc3cc822b16c2258c8e8806d16da2d645b49281067a124c167888730464bf2274c29d122e2e6214ecb89053a2e444aa84f889870634871429d807a00ec0a98b7d0c6a23d401c871f0cfe29fc69f8b89053a1ecc26184f8853b054c5c482f501ce19b43cd886910d62e341848b810f9e1f445b88b5d0d9218a4b769205122a0a7446a4309836a547ca3889270611130e01e803b02a62df431a88f500721c7c33f8a83143a039c470876b1702255c4ac8b8d16da43345b289ed073d0bd60a98b7d0c6a039c47a879b007600dc01c803d05ea2e44261867f14fe28e469f8e030f622e044348b89036a1e4427f805f173221ac5c688cd0c2218a42ba8b7085eb054c5be863501ce23d433682f516ea1a5c95c91d314f61dac6ee8b89170213a427cc919172913a634b89610dda2e3427c8ebc85eb0bd45cc84cf92aa133a17ac2f5099f2e5448c8b8885eb23ec0a98b7d0c6a23d44b084cf171a14c45b8843f09d22d745ac869f07be0bd2298c961171a054c5be863501ce00dc01c803d0d3624f48e98a7f0ed628e45c48b810aee13e627f90fc89d307ac36095e90c52083ca2191af27220f1624d982a82a7054c48d8b9482a7054c5c8892112aa2e620a9c0e70f36054a102c95f16d9054e6e8977e81cf23d43cd803b007a1f240738b91040a2e043b58e0315522abc54e8a41078a2e344098b7107562dd42748b7d02a65ad2274c0e7172200f401d87c911ea08145c08e03155e290401c86350cfe130e38f847180be04021e2c03d00761f2447a82051702380c5578a4101ce2e4401c8470840b039c5c8880d16e2201c5c6880f0f9223d401d8039007a017c102886b0f622abc52083ab16ea3d441e2447180be2e644ab8b9512360f165be86350e3e19fa1d5c66d0d2a4ae214dc29b17021f243cd803b006e2d7440f945b229e0f4c5b6901b16b10a6e5c0876b0f9200ec01b8813102a2dc45ae945b229e0f4c1098d5d218d039e3e488f50cda00ec01c803d11f6535c5be8635078a1a4c34d86970d3e2dc45ba8b5905362e047018aaf148219fc38d871f1732039c47d879b171a20744b38b6d03d6100c1d58f97066e397214dc3c50d362dc4404829a878b0f145b088fb29ae2df431a87c911ea00ec01b8039007a44ec8f682f514fe1dac1ea8a391a7e2e045ae87b1101620445c68b71115215e21e2c3c50f3623eca6b8b7d0c6a1f2447a803b007200f4349869b0d2e1a7c5b88b7516b211c45c08e03155e290433f871b0bf62074073c62901ce4d842678b9488e31a5c5ba869f16b21a6c5b886930a4a34021e2c8fb29ae2df431a87c911ea00ec01c803d23da0bd43b58b89170224645ca896112aa133c5c68b991016182c5ae83c916c90bd64838ec922750a6e5c6895b05332e2448f8b9885270d44ae942378ffa3722038c03f0cee3b4453d86eb153a37743f580708467536464286a1192d04e640b9280814f42cc08488f8814318b431f8699020a0f0c45992112e1e29ec54189a906a20d4c9c38ddd1502287457b86511c960e844a5803b123a0282052ccbf001e3302050c95d096a2504675931d2ca224a40958cc319b21b6443885bf09d23f9a040c95712dd01fe8e78cb480fb0a9c15482532769017602e895917d231c46378c73132a3b0a02ecc4317ca310462280d70d321c7c0e2405b8f2a13dc6a740598e8e490a021c6f51fd1009601f8025131e013a01fc07d00fe016c040805900ba11c401f8bd5014a2e845828b5117623dbc5e8403f80b6017403e807f010201640509753007e1f7c5e887e509862ed201fc685046624140538bad00b6017403e807f010201640509753007e08e40218ba9078a03d40528ba11ec6255417a8a1d17b22ed456f861b120e2ee4353870d173a359c8b5831703a22c8a053c9230525028634280a51742202c119833d138a24144aa8bd910a2028201fc03f1772029c82d8bdd0a622ed430d8bc50a762f443508139078a248c5d68237014a2e8419e89170f462f645d29263173a067e0f584031ace) (ReplayFast.packedGroup 6 0x27601f80370139236601b803f226522de01f91e6913b00dc8254899807e4402445c037214521ee01b803f21d121b601f8037201921ae01b8978801b00dc006483b806e25d240ec03712d9204601b803f20491f8e01b89708fc300dc4b547df806e00fc68547d3806e00fc4d147b9807e00dc4cf44bd806e00fc25e47b3806e00fc4cc4089806e00fc04447a3807e25ea3ccc03f133501a601f80688f1f00fc4cb4755807e34923a2c03f1325151601b85448d7700fc68841f1807e00dc38f853d0ed6300c1098b1915862f94024869d133a197453e8edb22164b5c2858503069a2a6c4f3809d03e20a0a35cc8070d0f21847e246858a7a1a54768467dafa640ec60846779056174c81a466f8ffa518232dc6cb2fc9186e1d896870759184e4ae8ce28bb34e4485493928b7f1a8c72945b7a72247da298cd73236e28c4b4343b99476305c65f869d05eb18d438f94cc853755446334133902e1642047c3f9011e0b9c14d88fb2a86023c47d813285cf07ac35c82e723a904ce14d81eb0d722a4408983f905ea04cc1738823288e35ec31193f283bf077c08d815e87572e9c118428fac56057a047c29b011e0fe41cc828e868732fc3768ca0811f0a6c47d8823053616dc31195af0ba6178438586e90d9607aca29876700f214c41d5834302260fe42df892b13f2023c3e485d910562f2c1c180c90bf225545e18ca6811f0fe41dc86e905361b2c0f58113119a164443c94371efa4f140af801f0192023c4aa85f9996a4d5c65245d990fe23040e884e08b7f0fe41dc829b0b6e188c0f586cb0ece56bc2f0870b0dd20d0c22584dd0922005430688cd0f920e040648927195e4d5c64f45b78d964fcca42853103d622648ea8133298114c647d85312bd2246c411453187f223ec3988735002a0ee4a1289192a890ee636581eb0c52052c8ea429b8d960a6a1a1c34307920eae365829b18a20fe41d5439983d60e621d5c1eb12aa25846298c4d07330774af443438226039217ac1eb07f21d8c17a95af0e6e188c00a93f324a50b9e31493610296163a14dc1eb02260fe42fc884c853307acb144205a0d61d9a01bc037053106fe6c4801482a70cf43ff958e81cf0cec6d1403d9f7a00ee8f494148073182c1734037806e2dc40738031170900de0df805f17320a6c5bc80370d3a00e201bc1bf00be2e6401b803996b2054c8008204806f017c5cc81bf1146054c14d8b7901ce2e1401b8039007a00ec38f8b7d2d6a3b4c35f84ff01920d0c2bb8a59138e050c1db88e51c46246cb69434382a61f246e8403b85362de402f8b9911e200e401e867d14fe38c41cc8b61037e054c0738b85007600dc9f186bf16da48245ae83d906850e6601e829b16f2017c5cc88f1007219f453f8e31037e054c0738b85007600dc7c68b65232e1afc5b694f9079e2d741a1c7ef1d9906fe0a980e7170a539c5c6415385362de401b803d16ea1a540a98b59037e2e04286805f173223c41d58a7f147215dc3f487e116ba5bb45c641bf82a62d640738b850fea06fc80a8b6c837f054c5ac829b01ce2e1425a868682a7039c5c28153076e2c1c0a983b70aca04c402a829b01ce2e145c081bf16c20f3c1e983bd16da2d745b2880304b22a320dfcb750a1a054c1db829b16f21a5431680e7170a00dc01e834282a70a6c5bc8b750d2a18b40738b85006e00e401e815316da06fc5c0850d18ba035c5b083fb06873a7c5c687e10aee294c5288903227623644a141bf96ea0a6c5bc80e7170a1fd41dc8da716c1054e2b2813100aa0a6c5bc8b750d2a18b40738b85096a0e645c087f507722d840df8343171a2d7456c8a7f227623c40a943b98c5a00dc01c80d7028631744e089bf09fe1fac48187952276081c46e8ef087330a6c5bc8b750d2a18b40738b85006e00e401e850d18ba035c5b0839916ba523c5c687e100be15dc5cc8a5111e2240c1d5439996ea143414d8b790d2a039c5c2803b006e00f43f4857714b204fc766812b17190a6e0738b85007600dc01e829b170241f45b8839916b20ee45b6853116ba1fa41ec85b716ea1a8c286857714b204fc7668d6f171916de0738b8520fa0a6c29dc6ad1ada0722298c3b907322d640738b8520fa2dc414d8b81007600dc01c8e1f1006505c5b08e2116ca16245ba83470d46143406b928b11b631721dcc0e7170a38cc5ae86b301ce2e1483e8b7105362e043f4839916b238745b083d3229e27a454e83b916ca0fbc7148b75099f1a8c06b915a87730a6c0738b8520fa2dc45c087e907322d641e9914f13ce34644f48213007600e41a3924b073e38ac5ba439981ce2e1483e8b7105362e0401d803700720c9c35d839916ca2d841a394e916ba0ee41dd87e9229e084c5b689e915ce400454e88d91aba2dd21dcc39916c2039c5c2832716ca0ee483e8b7105362e045ae87e9229e084c4f487eb1df22d7c5ca891d04cd0a6e0738b131709039e14c80e711de054a073c29901ce2de414d84cf17021f3c3e88b7125622d72267c0e716f20a6414d87c91c422dd401d80370072184c486890b16e20edc34986bb0fba2d645ae972324e62d945b083472dfd0a6e0738b79053200ec01e829b0ed62e245c084cf0f62247c5cc886b1e762e3214dc29901ce2de401d80371dea2aa45588a9d027e133c5c085310a762d7414d914f28b60f4c5b6923716b1)) (q (ReplayFast.packedGroup 6 0x48e46e8919703ce30dc3ae87f51ea2314468b8bfd2052147cc35858119b222ac0528243068e012407d812715ce2e7c05882091432285c7188d3f15ee0a0467087b1064a249c4c992990e4a252a5d1c92719c1033e067977e86230c44c0c41ff83fe09925d0c55706ed2e7642994c2973301ec9f981ab07012e5e2868df120fd1e8606880d90f412e26a178aa9071a380a570c49d30450e563ed8395120d2606106836c8c9715547b446178d36323228bc8691d190b962a8861f0b310a9e02883f10c2e01ec97a8517054e0944aea8eb4854f0a9417282a68c2f148430b859a899f1ff4440823728510ce602f80a5971202920bfc3d3099d029647d80a5198632fc4c0826702020ce40bf895918e62e6461583491a8e285432586bf1b522e5a325cb9911f60294661810112b231cc65f8b9d0d662b8465d87fb130a192a570c339173a1acc5708c871932260413388fb014a330c5cc8c2b086e0d24080895918e6303c0bf8cb9215e0f4c83b8bf095c3260413388fb014a330c5cc8c2b086e04044ac8c73197e0ce4607817f1972204c570898519762e346224b9d993223ec0528cc3020225646398cbf067205fc6548167173a321c364970d102618a4570932900a63f549444b9d973230ac47d80a5198604044ac8c73197e0ce4607817f19725a3c9968bf130ca32ea5ccc8fb014a330c080895918e632fc0bf8cb924724f8c0958b011952326465d932d190d2e5e4c0826702020ce4607919729ce311465d8b9588fe34da5c8c3e902565a6474c4b8d8ed62ba61dd8ae89653234c3108627165200525c5c7fb10f2233a4c0c9271979192e19c817f20fa1fec91b8f32867348544c08b8b1976200c325805f0202330c64c817f291e5bb46158bf1171a1acc3648ca900aa0ce47c88c45152e31ca5c6c05f02022e346614b8b80be04046618957197e2e2c65486b3171b430c6d74b8b80be04046618b8b190e3e0c6d74b8b8c96326402f8101198605fc9968cb896c349045b08f308c97017c08086bf121e242c20288150c9631ca4dbc8151ba1260602f8efc88e32564238495fa42a330a325c95f197d05fe02f810102fe31cc47d864b136e330a325c05f020236bc0bfc05f171232fc5808b89197e201c486840717e2369c61584b50c96260465d8fa9181e23ec6438b8d02fe38846544b8991462e2a4c0c10117123ea44c04b8d998204045c48fa9171a32ec4c0c7f5160e36346d38dcb076e101c3498980971b321c660810117123ea49338b8d2472371c1fd8f0917e21e6c607816719520d44622915524f64dd4aa58d791df92e366158c8719823ea460784b517e22e34654817f0c962e2a5c6ccc11b4a201c5c5d1471df926066158c45068e2fc43fa8c0f006237446d28c871b2a2e2c4c04b8991de23cc65d8c45170b0fbc5834b818fa6278c1244b7daf2a1e4a5bcc7f309d92dd6747852701292dc61e38d3696db428441587b725791ee603b852708ce39e4334418f828605143dc818f27b92da640493848383070426c4b658d3a04144a0890f076e10148e28a1b1ce229040a18ec500923fea5b0d86f30d52d766fa928a96b318249cc4b518132025c2af801f04d5105e20b8bfc9667074499a4b1981ee49ea589d61b30d52c3e2ee916308a52c163638401065d0ff61fe85a095c702443324ad98136025cbd84a5d8a4e347a1feca5d0fbd03b607683fd04560e0a565c25320212b2603a981f05ca34522f3c5ed0bce15e2560d85529352ad62538ac8955b03bcb37807a952328bc8f4933b00292a3640490c494fb03ac0d74a5985da007c1184a458a42445251ac6a9196928ce5f9869f19551036a768cde8523057c0ae82910819287e14d95bd135527d67ed8c192cf2313a4f7d62b0d1527b6569890315b634fc6ea867a86f30df41bc82a893b730a431a8c2a93933e2464e49a384da2724ab389a2868b357c68c834480e70fec03996a6936f257c05247a18fc21d1223bc35117d2257c51d895915c50e866058bed192e320c1a8c7dd136d02861e1810508ee1c7c964921114f62a0c4d4895912be23841a88a9d1bba287457b80a11c960e844a586eb0dde1e844ed8217191e003c64949db9996003c66742178a1a35743bf82d9042d27363dc8744913730347fd8c0117c2302444d8edd0b0527264d98c1a8f6b30a46158be30f6a30924dbc53d0486041434e83c71eaa47b454188e124d926ce65a8c9317fa05fc61b49a382023bf4b6d829304860404b9289570e3e18d451d8c8f28fa1a74b0989471ca10a4e60b8957183500de01b829280e300dc038403f807e343a0d6c03f006e06b2033c037007e019a488c037007e24424cfc03f006e31524cec03715590e4e01b803f0725266e01b803f203d042e01b803f0215118e01b803f08c5027e01f809e933300dc01f937c932f00fc01b90bc932700dc01f96a089e700dc01f84f2931f00dc01f9062872b00dc01f839492f700dc01f928682ab00fc01b815492f300dc01f91fc802f00dc01f801692eb00fc9694217807e085a4b8c03f246525b601f980692d700dc7524969807e41024b3c03728611bee01f86fa922700fc01b8a448a5b00dc29645c3807e00dc2e14905807e00dca2b48e7806e00fc4734901806e48c225bc03f006e12da47cc037208523d601f80372215128e01b803f0945239601b803f161d) (ReplayFast.packedGroup 6 0x17c67788f306a23364a548ccf249630dc5a489290826099c94c9073096a0d3c8098e0b0e52286c4458e7113a6076c0a240a18142079c0888693034a06b46528de10d660c2466189250e650c265fe8c51196a04140d6805f19de4b2453d8ddd1c3e551a050c1e702221a4c62881a5035a32946498ccf00be33bc66c977f0ed61f3c052862f0d6632d4a88807f01423ac47b796c083cf1b34088c11103ce0c24a748c1a8613079c62881a5035a32946f08c93199e1fa4184835318fe33840a887fb234208e40d28ccf04260eec1a3805f19de493450a8a19153a38c482e8ce104f620b418f8b8a86a73fdc088430986a604420f3c11118a206940d68ca51bc2017c6678cef19b25dfc052862f03ce306c1848353883e30da184c2430ed623cc1dd8f49096d079e64981ad194a079c34a8cb5245204420f3c11118a2079c60d8309186e375c9c18150861306b4652805f2efe029431781a5199e33643b58cef11e637846498b49068e0a5454296ef13562aa43758a9b2dda5cfc6738215041a2bfc29b87a083cf06b4652805f2efe029431781a5199e33643b5811119de31444798de104da090c20f8c3729060eec7a4411198a206940d68ca51bc2324c667805f17fa1a8c0f38c7f23e60f0c1848cd92efe1dac3e780a50c5e10f41a9842f0092090c08884730f96128c37586511ca629cc2e396e488e74b1429b8a511abe4e02217c1a5035a32946f08c5117fa324c3518309085e30dc0f38c1b1bae054221ec1a5035a32946f08c930d4610bc02f977f014a18bc6678cd90f9e1dac1e18cef11e62d2414a8a852dde26ac06a8a150dd62a6c9268b71048a085a217c05f19de23cc0d68ca501ae0d1c14a40a1835a329402f80a50c5e31fc6498bfd0d4633bc47981a51bc219b429e84770e3e22d4050430998a22ff40f38309186e104e0958150861331445fe8c93035a32940d28ccf2496610460d41e7a706079a14ac05f035a32940d28ccf19b25dfc3b580a50c5e45ba0f3cc93034a333c0d68ca51c3a306c9258c36835b079c9f481ac83cf06b464984130d5a242c40a81a51926104c0f3842f035a0a545b0832918a2306c21e834f06110ca63568329161e242a21ec42f18a20a5466c824303ce2ff41e38c9308262d840d28ccf0ed6017c6778c7f249a1c2c50c84531a7e14cc9c04413885e31440d28ccf052a33643b5805f0b02079c5fe8cb5087a306c2098350887b26dc0d6442f834a333c14a8cd90ed6017c2c081ad1146079c5fe8cef16925a64580879f186e54946498d99183601242178cb52a221a7432e84ff0a06142cb5a80a500fe18d447a8edb248a29441a5834d10e215e440e85f0885f06b43cf8c1b034a333c14a8b01232e31fcb4c9525186e1afc0f38cd91b7e13fc86f8aa513ca2d7c184cba318d10a56a7381ad83ce2ff40d28ccf00be33bc5a48ce7263a1afc8cb93e31ba2243c6288c370f920edc20288f3068e306ca928295196a041417f80311926012434e90c10192032c0698ed3014a18d49648a7b14fe2a0c54e87eb150a38c44e389010506027c0d642ff99de23cc66c88ab0ed625f214ac05f263a1afc4878405183637443e493e3186e465c62881a5199e07240188cd9115607663b581d91ddd079ebdf90072002079c5b586c700be0a54258840122b90a5663f8c1b18a23364121805f19de23cc0d28ccf186e4c745ef881324ee324a0f3d00116d61fec0a841a583ce0bfc0f3815120f2324c0d28cb5194a1a5414a87f503ce31fc02f812b244e30dc5fe830908de47ccbc28c1b283625dc27f954714ee271c25d84be86130a5458383b7244e2ff40958c37194a1fd40f38c7f034a32d483c83091252099c21783491a6a476c62884ff2e4610f2184c295244e04ac83c8c93034a32d4652869500be1fd40f38cef11e202942ff97232836097c4bb97af09fe13dcaa3900f14da21a420d8f64852b079c14a82ffa3ea054214acce100be33bc0f38ba308e641e40d28cd92a2232d44788c93194a5dfc34a80a5052a26a498e8af7100e0c244348f6483cf079c66c805f034a0bfc83c8fa918361d7440387d5194a465c80093e3134631423eac1e700be1d7440388ab20f2324c66c8fa918361f740d2951105fe33bc03f8cb511e2566453f89a91a7e2bdc4a587b108de08e41218c5107de28c48db83b317fa30dc02480d707a603ec90f475d9f52306c0f38cd9034a41e46d390151b9626cc62841e780be33bc0d28cb511e241e464987f5170a31447d48c1b1ba2369c80a8ca5186e506c68b8bfd2d120d1c0f342ff85fe0c967a88dd085ff017c67781a5196a23c483c8c93194a5dfc49486950fea3ea46d39015183624346e58c3728362ff41db8c512642079e11c81052e35069679d86b31b1a1acc02f81a505fa4c720d2c6b305fe41e40f38bfd1926306c024805f19b216041928ca50d461acc61b83d301ae069407d8143137e346498e8dc130b231420d2d079064a329435981e717fa324c351805f2efe02943178c1b009230dc1e980d70eba22ac2c08cef0d161a3438d8533034a2be44a5931d1b8233844939298834b306c83c8c9319ce33643ea805f115616040f383251c6234fc3d88ce10486069462887972eae081c20b47ef8d46379432a475d89fe317407d919d0d150c9667390791926017c6778b490d5a054417e8c1b0fde))) (q (q (ReplayFast.packedGroup 6 0x17c1c84231868e335424f8bf91996305c109876b1a564a420f3c05f1e6a5a9a06dc16d01b6075e41d89b4839300ac0138656835b1f8c7f6418b947a4612088c55b0183213c34840a5824a0994348801f0abd02866198fa107a6305a04fcbed17e61dac56840879d16302203fc07f00c2017c080800f12324e3203fc061123a018403f809f00be0404007826721fe246448d84f5014a03040c580871b4a1accbab87c9121e4c841db8405022230b45f98c89166a311c0e494d3182211fc64d95a52e8601240eb80d703ce14cc07d80fd0fde1a2c280850901410446359890f080a0edc13380c103165d5c9908da50f92027c02f891b014a246400787f5296204448a18c9f189613d402f810108fe30c40eb85330d66017c0808bf701ae06b459c8c8b18261a8c02487ef0a0214240f380fb01fa1a2c050c71b12962bdc0508a0b132e4a420f3c39d1d36050a0ebc6b300be040499e868d0e3603ec526894a835b1acc60a8c8d00920c0412186a316b9044604f870d16c1021e030805f1236029448c88a700c201fc13390ff0182062c02f891b014a027c0808087264204446168bf3191232ac62383bd238a041434e8f0c8223017c7ad891b014a003c48c84f50202027c7d481a5195e1c7c625847f12962bdc0888ac31861044602f81011236029438f8fa9013e285c4d4914d0d26569cb23870d0222297433141a59f521fd46e8825c810f018403f826721fe03040c5805f1236246404f800f1b820fbc6e591970d2606947d48caf0fea3d5c05284f50202327c6188c8d182a2fdc47d834907a6021c38f81d712962bec0d680ff2279075e06b871f08de0ebc07d921f009230520d6c0d715ee02845388a0b135244a498d850908c5069654c80608317246466483fb1c3a003c7d4884d0eb207a4245958c8183017c48d80a51232062c9f18e1d1b4e48e40b381a52472369c70e83fb0eea246404f800f059a32bc060881f109a5a5c3ac924f2b190696657805f0d26040404f871f018259ca0c5c77500be246c05289190202099c04f800f0316072438686bf232e19940648c8d123632bc31a8c4b16ca2fda0c5c91904ce327c48c809f17ee2464646805f12360294317877512321434351818b080a38cc4878f2b0d663d5c61880d71211062e02f891b014a246431784f1186105165368a07204504466e8870d0d7e24fc3c48662816318bc475409f8d9a243c203805f001e127c145810080ff0184007929312321b240388dc100be5bc4080407180be040448c8071123a54a41334071801e246466e800f00621b24485880d1032243c1db80711c3a246466984f50f9230546258cc918620d14121821313be279c458827a80e3017c080800f12325c82030c09f160206b4652805f00e2027c06780a50c5e1adc67381a5199e4c7483e92052472160466c8c1b2a4a30dc088876b048636a41a38a8500c101c604f81ad034a333c02f8cef196a01c4bbf89291002099c364931d1b4e481448a9015130a54941db8bfd18a23b5470d91c480e3027c0a88f8302a2017c65a8ce7013e06946678c1b2d4e439461b80b117fa01c4364807f02233704628407f87a604141a382fe80e306b404f805f2d4e30dc65280b117fa035c60d81a5199e029465a908d19ce439434c8cef00fe23c41e980710a66014c0a888010d922614982801f214902c604f86cf1fee0542050caf515022bdc53886ef0ca6062c36d409f8142217404f40a1822202c404f805f01421b34b624111814230dc04f81a5199e015ca928145212a32d464981ad194a1a54050809f07ea017ca3180a5034a378467786cd022224543fd973e828b06946678c9318361fa402b80a1013e0fd40d68ca500be518c052862f1bc233bc5a48ce70d9a05141938cb50d2a04448988783259a20cc3b787a125ca19541e68a6d18fe240c0f59093259104463178a9b02222a8a0a2c09f034a028440f8fee81635bb404fc1ad194a017ca3180a50c5e02840d28de11926333c6778b4917fa0154351809f186e41a4b4780d70caa29b45398a771abe34f44c394170b02336414a973f0ed61f3c5c9834b069a081c10a836106ba31a405882391ec2380c3d68ce70a6e21cc7c8881d132631fc4ff81d708f20cac26240b187e60a949e7881502a1027e64981ad194a2ff4351805f28c6029431780a1034a37846678b4907d2051458b941719ce367460d804903ce081c058975718fe105c1ec87cb13d22a746ee894320fe4b3432a876f013e03343f040b183ce081c0508ce1028a505c60d81a5162e36743cd83e9192606b46528bfd0d46017ca3180a50c5e37846678cef169232d403f969716ce08c449380c906fa0b2403a82670caa1fbc002927514da29cc29a876f016228f469e87e311b2297c7f541e781420514a0b8c1b034a2c5c6ce805f035a324ca3180a519ce0fa46528bfd0d4618bc6f08cef1d5e0e0c58692bb019206a4b0682611c7219543f7846f14da29cc299841b147247648308cb500fe23c4454894a828b017ca3180a519de324c0d68ca517fa1a8c66c80a1034a333c3e783e91bc218bc3b5894314f601bc15e8cb48223240c6ff92c923ae1952050c1110d9a0284088869300be33bc0d686b3211a051403f8ba320e505160d68ca517fa31440508c1b078e0444359908d0d2606946f08c93009232d40828c5d01aa) (ReplayFast.packedGroup 6 0x56945f9978b01ae26ac5368e8881e318bc31f96b9068e2e0c8df8c088163101494b40a1867248e43598f2b014210147c88915093e2fe46478ccb0f9202c2050cf2b067218bc91c863f00be0404b7392671a6223bc04083472eae027eb5c978a810318bc31f809f1356035c54d8a6d1d12569477f808680bb00dc02f810112ae0174359929d19b9017601b805f0202256463c803700be0404018863f00ba5dfc19c8081253a371c86686930d9a32bc99f871f229a29ec6ee96e3204d017601887f500ba033a040c05f0202255c66e803780be04044ac8957006224b401b8775124a0ce431786ed01022d3c050885d24e603c4ad4812b1b8e2fe46478b412ade0a4cab39725009251f438f806f11ea3b445278a7b14fe294406685090a022a0469f86d903f2179c0d6412b8062028442e80f12b5200dc3ba805f0202255c4ac8081169e249419c86ed125a5154636916918ee547c38f853d09fe293a078c0a1006e017c08086b324724a74a2a40a1806200dc492805f0202255c0788807101e127c5fc8927014103c601b8081036a18fc018892506721bb402f8101121a242c3c88793076e1a4c36686b309fe081ca228a6d14ee240c4f2892704ce379c6b287b4810318fc0188037124a017c0808959125a1fd45838d8d076e1a4c366805d019e249c53c405d80be040409588ac806f017c0808957006224b431f805d0102217401b8e1d2472369c34987c903de04ac5fc8c8f01e2332c14989252e4a5244286833906861c7ca228a4f14da29cc29a8539147a28e436c90610b7a092c2d041ef806e48e470e83fb10ba00c402f81010c7e5dfc7ab8339267e1bb40f78c8917e6331c6088ddf152a0d443428c47019253bc5d9861a83df18fcbbf83390dda00dc91c933f00be369c018881f0f92387434983fb10ba04041808b2517d6322c6048dd903de2a6c55183271bfe010a0f7c76b0dda24b487395eb064e29b474486510192033406a897903de2d9a193c71f0ed6357c4818a3d11ea56ecafa92ef0db214fc1fe43018c7e5dfc19c86ed24724cfc02f8f571c3a1a4c1fd885d00620404286944514da29cc4818d3d064e4cb41808c0c864f0ce402f8101195a2d6c964914d01f63a5c5c843018a1a369c3e48e1d0d2648e41fd805f02024cb43b596ef21be0014103844b1722436201bc85d00be04044ac8957006224b431f945518da2c8463a8c0717d20c04095850d0fd20124bbf8c7723e22654477876b1e3a394c8b6932b040e20dc5298b910bd24b1461e803714d1020602e805f020225644ab8031125a18fc0d280812efe5b9c19c862f064e04c4366832b24ce31b463a8c0718ee4cb43b5821311de31c46ae8a9b13560d1c83a976e86573fdc61143278c7e24b402f81010062255c02e81a501025dfc19c86ed0c5e5b9c4ac8d31064e2c546128c23185a598c5f18c01265a143435180492256394c9959757106e294cb5c85e9133a2992193c05f020200c402e892d12ae0694040863f2efe0ce43178d3111de0c9cad28bf318220f4c46843278c7e5dfc19c862f0ed60c9c5f58c0907a6084c1958d2b1de10c9e3b5863f2efe0ce4317850d064e2f8410990df153626ac195c349115d0c9e31f977f067218bc06b86a3172622ba0d2cc33093e2fe46478ccb05265e7406b86a304260f4c471904f22b5020674f805d00be04044ab8031125a020420383ef034a30cc5fc8c8f199631349258292834b02041f7840700ba00c402f81010c7e24b443c87fb0f7a14cc0d283390c5e249c6d28267225656a438f830d14f62e3cb5141a590f20fbc49481a48103017402f810112b200c431f9455184631b463a8c070ff6468410987e9047202041fa965f17d2238c71b4081a44e102a02ec05f02022564496863f061e0c9ca0b880316de38cc485945518461acc82c80810a66249402e4327861e017c0808959006218fcbbf83390c5e1bb419383f308121014a588c3d184631b463a8301095e31da193c30f00be04044ac8031125a0c9c7c8881518da31d463b8915265a1acc8b4432780be04044ab8031191e332cab7932d1bf25c92187c05f0202255c018892d07fe3d0470f890f191e332cab786b3265a587a184c0b307390c065f486a318d90bfe0d58768857b078408c8162854b0054310873720310a5639b979a83db0dc45038a0f135637fc3bb865683932a7c5388a0b0392021c10981e701ae0f4c32b802d06ea549c96b844312f1079e10981c90c7e2fac51b87e920ba195c6ae92cd107220dc3b787a0834b1fec6b686b3124a3a7c3de87bf061e47bc0d2801f09f6098c04b8dc91cca5dd43ab86e6834b1acc340855d28222684bbd84d109ae461c3b240cf8fea36946e581a48103017c6d2879f1eb500c683c8b010062099c496863f00be0404b538081019e0ce431786731f0641f41458349086e255c149956f01e2127c5fc8ccb0ed607b2040c05f02025154496805f2d4e00c413381011f060a2c4ab9725052628ec31f8b8f142a1b2402f810107a6471434c9263189a0ce44c288012efd00c602f81010c7e24b4494803116025a9c0f3828b16360202145c05f2ea909ee6238ec317e508c6109929083cf017c5809455020100c679a805f020200c47c19454806300c402f810103ce5d5ca2a41e7925a079c02f975512520ce431781012eb652c44ab823084bb)) (q (ReplayFast.packedGroup 6 0x348a0a2cc5317fe32dc0828c3901ae040467686a5068e4d9ca7881451a32240c1484287987250d46538bff01ae040467686a518a60d1c9b394f10fee4634143814512060a3465b810505230e7c6c7867a851b1fdca1a8ca7020233b4352834701ae0a1c87785530f8608e418c839f01f649e473442879a320512129c94f2fa24f4424e87f70f7a1534a1a825319fe08aca34925f24e6245c146939a84a75f449e8849d038607343fb87bd0a9a23b41299435083a32c4490830116aa245c143852328d215fc14880df0e321d82143c8ed0fee5f449e881cd038650d420e830100a21e541438f7286031ef42998917093a16242528941095a2484237805f2a1a4ab453c8301186e32d45fe8c51261a34d2180c96306010b0e161842a862b47a49b742c3862a0b0a1e1c49509bd0eee1fb93a887231dac7018305170107c607f9031189d03fe07f8e0f07760fd462483f3125a531c5808c3f0722312c623895729460f3460187d107864f8c60f8925188a0ca4621971d03e10ca61948b6087e70ff4628839107e647d462643fd925a01fa1fac07f00623104a738c4d07e7255c07fc05f18a5032e1a680ff019643021ecc5030efd0f361c8807f00be1afcbb8892d2eb50f0e1c89001077730f403f805f24250e466208353806201fa1a1c93728922484903432ba8125eb400a43279aee23e2187c6210c4e58149f98aa1038607a41c58bba85bb13b443c82dc86170f7c8334301989e2fec6338ca3198230d41de9262854f11c403f4295866a22f4a4a427b954e182a125c49b093a0054264806b29f507be5b18d670da1079e19d92fa83b327946b241c98c521af4a91944319e61d9c19d81e3175d06d640485250d7a18a40d2859b0452014a0d6c48b01d6199a0d2c6bd272242fa058c2a72fe6005204fc3e30c4e1884a529512806f53fc4348941001e532466f81ad0dd200dca6b8abb03d6017404f808726aa368c22e8c9f025630543e482c906760edc1fc83ed191a137c0d28c3118923b1c2378347016106b60da893f035a347a0daccd329fe003c66f8d2f08be017404393a1193e305461883d5034906b6a7f81eb013e462a0d2d4ff001e337c43481eb013e04ac6468ec715aa2b4c54e8d19034a462c58f882d10a233247958e74834b07aca7f87111b46117468f833b07f20fb426f8c31189611bc1a38d36825718a48ea80f1ad66368a058cb3d15aa2b4c68c80f1193a32ec35080b1240103c669b8c4a8163377446f8c9f0ca2194c27585090f421dcc669409fa9fe21a404f8da30eae5aca04fc6b50d961a4ca7f805d03d6003c66f8869013e215c31393552b1a234c3b287c918620cf438d80a1982a0f54acd8906813f1b2c646869329fe003c66f8d1f163e20b44288cc91e565b549d08c31010e30541ea82131d72241a043c33d2bfd01760f5870d0d82162cb0893f10cc900dea7f87131a5d006602f810128aa01742388c77164200dc35f91f50f3e2c0463a9009180e31b4b738049010e31e435f890f076e084c3b5805f020223bc49289270672099c00c834916e627a45548a0704fe36f4add8dbb135608f440894a0810f021c3cf8b0118da301c35f90090092243c1db91f518ea084c3b588a300be040447788311072249c13380190902120c4f48aa9050636f429640878f3e301c35f890f076e47d463a8eff154a27945b982670103249c63c405d80be04042388c77006e1afc61e805d180e19cc8fa8b0118ea5b9c5c6893113be251c0ec405d88e200dc35f805f020224b4bb88ed8806f017c08096950063017c0808959006e31e401b805d006a017c0808957006218fc04380810e660c3c7c88c33068625bca0b966c8103020401b8c3107f6017401b805f0202255c66e8e9f03dd020605086cd010e00dc02e805f0202255c018863f06b25e7c078912b01021bb419c977f12521fec74f82671b960edc5c781ad142a2fcc8e28c46810318fc04380a10d9a01741ac803101e244ac02f810112ae5e7c3498037006a24b40588aeb126e10dc133892906721c7c040834706c20d8c04f8e8907de372c5368a731d3e1f244818d3d1a62356cb1b40818c7e24b402f803700ba00d4018808701421b341ac80f101622bac49b843704ce24a419c8101225623c44ab979f02560fbc6e58e9f0f923cac0408d30825718fc1ac912b035a09ea078c6cd00ba00c431f88e302ce0c2c31f88df0c5a459c6428ddf2d162fba058ca710c7e44ac0e491d117e50286043803700ba00d402f8031125a18fc70e80b106721bb40508f2b1eae5b9cb6492671b8203c2050c92d00be0404018895700ba387405040b1925a017c080803112ae017470e81a50c7e35b4bbf408780ba00dc02f810112ae00c431f892d0d6648e4043977f2afa02866b681a4810f48e4359803700ba00d402f810112b2255c01883390c5e1bb40438c25186630b49c1832b1ada34c42df8be2810f0ce4376862f006248e4359803700ba00d402f810112ae24b431f80a1052a02c40d287fb122a40544c283b729a606d409596b9068e26ac54d8a6d140e021c11881e6825718bc31f812a836b24b402f81010062255c02e9239034a1bb431780370c7e23840d68c89182256945f9804901ae498c87c8e892366099c0ea8a77085a2dfc4e38015028603ec3ce41ad97ee3054b478c8c81e318bc31f80f10257) (q (ReplayFast.packedGroup 6 0x47d4040977f1ba20204bbf81510dfe053a0a8c0810d7e5dfa0a7c0812efe0064800891b00e21594332866303062cfc49291ef13c105360a6892501010536040977f00e2159419291cb1ba102060a683530032017c080814f193a465ca518080829f017c08086b300320d4c038856511de02040a88ca1253a430c93396e7029d054612e807e829f0d4c5f6801104ce01fc613806d13d210dc1a4805f020223bc00c833900e212d4650929d2186272464d8c0b1566567c02483d3171a281c13f8b0b01fe26ac11e90cf064e1622040c07f00be0404359801900e2159400882671c524004710919701020edc6df80ff26421c2c587851f30d611fca8e80fb073a255c50a806d186505361a9833900e2159400c801104ce017c080814d1852309c61789db24ce1c7c8cb86bf17c603fc9c1869d08fe533444d414d80be040403f8353067201c42b280190022099c0368a7b029a18d438f814f193a40048cb8bf50d3a45320a7c33900be04041a9814d0022099c03f806d14f601c400c806f029e499cb44414f80e2017c080801104ce01fc0368a7b06720d4c0a6806f0d2628541a48565003240048cb890f01fe0edc202847f1e9e226a0a6c01104ce01fc0368a1500be040400c8c972002465c35f8bef01fe243c23f83bd080a3d2a038c14d00e20d4c641407180be053403880191b96204c1fe814e80e305345808071029f01840188f6a829b053c0a8805f02ce41f483c814c82cf017c9f493d930ad05460a8891f19190546080814f190a0064008826700fe465c91c900101fe4c846128e2917d611fc0368405142a30245b889571916539c647414f80320044133814f00be01fc8cb900127c61afc08080ff121e2fac9908c2508fe0edc0368a15241d053e4bf8db900be053600c93e90d86243c1f7801107f603fc2028267020201fc038828b2ade0a4c4ab8437171a332a062c92106710066008826700be01fc4968031054e054463794e723ea26dc58086bf003231dc63a8c0718da243c611876b076e10041f480ff21360d3c69b97b914322d8469f870b270214cc22940818d5a1994920814d16c101ce0368a14802301cc2df807f003200c4008938f1ecd004649485bf00fe01cc2858dd10f9214940089475124e03fc19c8081195a304c31a80c51e5600d45c18cc6818b017c2df808100fe142c6e8892d100e5b6a040c3390022249c45385bf00fe01cc285805f0202149407f8347002251d449380811e56269c69f93d527d255da040c5bf00fe01cc2858dd1010224b402f81010a4a03fc1ac8011100e36e44d18292810301cc03f80310b7e00644939001193d01ce493808124ce30c403f8031125a017c2df8525002251d407f93e312523d9c0b38c9d00e60e82040c2a70101006e10082de8023006c00780610062249c64f801b001e0184491810112b2249c63c801b1e6a00442df852520ee0ca200dc3fd00c2017c0808957124e3372008c50b0022007c28f801b160a5f1c816880d029d006e35680110a3e199c5c389e1123a1ae49f18150802316fc29280111b72006c23584b1018a049c04c81cf0abe4fb2062c6ad13d5006e0088db90d5a16fc292801b1b7e61ac58981268037004406282232b220ae46dc801b0b7e1494be3826908560bbc3c9814f900e053a062c0c50d5a4eaa062c0110b7e14946dc86ad00ea2e1cc358b13024e030e07585b680231ab4061954b0cca1c3c061954b2d3e01ec2c680c32a965a7c35686672c5603ec2df80c51c421f24403878d0f1224744918061030a006400841858b7e1494a58892709ea03fc15a8e290b1e0edc9f685331862334c60a824317ad031635685bf124e61b417e8061003230c2061c6ad0b7e354c34686091b72157a00dc6ad0b7e006c06180c509da438200dc19d1252061400d81cb1aa5171e5be941b15b2098a2dfc50b124e017c03f94e727aa04022c4ca01226d16062f08a868aff18d4b4886788abb17842e9882a8a4b017c292807e833b06740d08f308a4b04044ac850b232e1afc4968e2718460064a7381508a17249c285451b9d3e5352285c353193d13ee1338c6689e30404676430987622ecc93d40b7816e0c22276c6ab2219133e2a7801489930d343f144c58f662a4a25dc3e3075912de3538daa895f18a426744a58ba22b8a24fc3ed1409127645d88bd10ae34bc68f871303d2137c3b2831b03a2183400a448b83a212ca241cfa3163d11e619e87a488ef404c94280fd0d7511ce3148809119911c625087e704263ae2231c4631a3e1c4431388570eca13544694463887a118c69788c91f15118e3139355163e232cadc443d81e224fcb178d2e82e7347c8e684db03d205ca169c2d3010d0a16247828486730ce4660895f12aa10f2225c9ed120d10f6662891f197910be3108627002a4fcc6c4849b066a55aa20fc4972a25107619e83f709b5105e41b875488130254385809f23161d7c20484cb178e104e28d8ae288170df43324409812a0cf426d94a5150e5652203c1eb0d82162c9f9948487ff1f5c9f943f580ae44fa1f9c6e90bc502c6362881701610f36360885a86034fdc04742878ee61f8a0a2d4350fee04046768ca718724d9c1438301095a0512180cc53068e0404a7887f721de154c3e1823906321d0434880fb073e246c50a8f4700da33ba148ca7b1bba1fac8e8828d9266) (ReplayFast.packedGroup 6 0x142c22992e70809129e0b783e782da273219fc53f0a0e293a130ca81150a46141aa88e6836b23fc2538f9f123e245c0da90db094e098444b8015105a503419f891707ce12ec29843e7912e503441687b70f26504c29883e3259e3922130d0db094e098487b949484c315f400a933b04c24c7c3fb83b507ce4dda2bec09729290cfe440876130361fcc99d825f0f2256ac00a84f729ba01042be8e49067d129e55a84a9129e129c24c8917123e20b486d81b523924f44298981b0fe62e82088cab5112a23a408841b5806a33820d2c1a50d8a2184a2c41a5836a069442a8a8c90970fac19e93430e56138241ad3671ace17c230ec61d0d964d821e2c3c5288520ce2f8849b06620edc7c093669063221c6c043c199f20fbc1e084049047100c27181a902bd0c561c583148a0b1ff4282482184be141240fc6b10b1e4da400a481980e21182003c7af060a2e04003896c80cf163c144406380c6019a279c8e109e5060e07a8182849f1f4412742dd8fe60b72085c53d021520563178e888e931cdc8ff46d38da61d2238cc6d3125516e636987188b631b4c2d843398da616e20c0c181067105f60be83388b5b16b419c47078e0e0ce2384c7090671169e2d383388e871d0c19c47358e6a0ce2398c73106711cbe39783388e0b1c1419c47038e060ce2380c70106711bfe37f83388b4b169419c481392520ce2407c9250671172600f85592149019e2e4806680131bb400441838f9e060a406c8f71c29093e005824e85bb20fc16e4807803e2df21cac3c9072915863f4920c82171a6c085437786ee1582204c3f7081117e62fc83e8807b1ff401e48058eea358a401c8db20a91b561f686d490030bbcb6e460789ee181a34cc69929551fee35c96348feb59241d047478e8e50aa3f7c8e911f91a7634e8ea282d71af40b547a19016602a185c7f1061512de1ef84b6804f009c3d0435191ee0d420bac7f102e9196e1e88b428b23196c2c84001800224423d2c8ef1b790e3e3f8838e805300a44cb45cf900a173a015c02b12f1094e3d28252893f529424f42e58ffa0b923ebc80514ad1f5640293c88f9723cc7b147c38d4e20d23dac3e32bc11e2e0358f0e8d8b1b143c547b39106467a3d2c8051b091e7e1fb94048f3b1af45cd47778d824d22312c7f90c490fc640b97f2823b0fc408e476191024dba3aeca3305bd1d5e38a8a448e83212cc1447338e763582388c5652da91b9e43784f08dcb34bc95a44c7923e131a368d83307f91b3eb1384fa8d9b58fc1f446c9acd200c2363d67b00611b0ea8782de8d7f574419446b9abba13ea35bd4f309e11acea5e80308d5b558c27846aba7d600c2351d23b07d11a767e484f08d3333dc1f7468589ee51a2072c0e508091a0670883fc8cf3070c4474115822a1012339d1e925cd047608e93f88cbb1b9c19c460b8512163c12a860a80e3205cbf980708c4730dc1f483d118fd182e08e83f107610d0e16c8968801f003c1a141ef801e07ba206c00f081917fe0078cf48be3003c4fa45e9801e287a14dc00f053500fe007803e86f7003c1bd43a9801e0ea22f3c00f29150b8e00782e28ba3003c8f044c7801e131a090c00f024103ce00780f2849b003c12640af801e02ba2dfc00f30191636007906e8b13003cb38453b801e5712298c00f273514960078fb08a37003ca78450b801e1b9227cc00f104513d600794c889db003ca6244b1801e51ea23ac00f2a1911ae007946c88c3003c9c44453801e44b2225c00f201510460078e2e881f003c2084405801e3062200c00f16890ff60078c7c87f7003c20743ef801e313a1f4c00f19d50ee60078c908743003c6594353801e1b42194c00f19450c9e0078c34864b003c5fd42fd801e335a16fc00f19990ae60078820856b003c67842a78546100c02a40bb9fbe18d405d90bb147e298c36d429381222b8c7ac8666851720ec4de4269801e11d466b426792c631d212ec8172fe1088e40b80510d964a220c1c76b0c6a353434d853d0305072e4f987e121a64b320cec06d15a9061634d853d0895060e5428b8882cf003c6278cb318ce4c2c5fd415198be2fcc6238c11069e2dc20a7c7e3140105363ed8e5e8203188c2ca40ff90ee12f455f40cf9ad62332058d00309f20206444801480ff1ce41f5833d093239746c484f90e5501c6028881707e2248431486cb28860af43b3875f0b36069c2ee80b10e31018644092e680bf1a94328865301aa25e2018c00f19bd00660078cb323323b12008c4611555003e00c800f27c60064007801104ce017c03f92391c3a562408080311fe2325c3498bed00c2302c03880ff2a5a0d3c7bd83c7073a286c52092c92d620ce2038c07f0062003c00c805f02020fec28d8071001e018403f80310032017c08095891b4e0fec1848675100e5352038c00f0032562491c83fb176614c2030c07f006224b400c805f1ede3daa007c00f029a01fc018825d1941003e04080710aca0064067814d001e0184018801901021fec80a8bed00e2053c6058049184e0f4c008826700da27a464d959f0fd209fc11c91a1193d053e038856500323ea47c8414d8102539c0a7814d1ba237ecb5a414f8102539c04080191c66053c038801104ce017c03f919702025c9407f89570771053e0a680710aca14ec040414d803202040388565019d0206040977f029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x741d085ff0be204bc0f883270c3a11ac1de86b70e3e18d40368a7b15522bd423f894b10d2395477692811a0a0ee417e87c90d8614f43b587af071a19fa00ec65b027217c42ff861d067a07c40fe812f055a0edc35b851b081a24641f486bf05fa2c746b3842d003a1b0c14788d30c4e18849e9880f05570ee43e7876b064e13ec0368aa90f4a2854237866d068e100409882c70556289c5148a2b153e26b45318aef1d4e18bc1948313010621cc30043138c7619b4098848509ca06c43928015062620ac2ce91210dba1aee374902e89cb1aec3e983a31376043a242c16f02da1b5c3ef893710721d52155c32709f601b455487a5142a100425895cb02de0aac300882b10e616c43e984e513761aec08783a2858f18f40b88484851f1ad46b38b1d067a21fc43e82c70e7612440ef868f203251741758b51117e0a8200ec6b51ace07ac35f833d10163414147932f136221fc163858f03be1a3c411801d0abd1d4641c82150f010a3e405828e8d7f1ffc19e8d67250226c48f482c70e764f1a32fc8331acd18aec248b28827317c42ff861d025e04e4156461d91de187230fc6c11d0918762f3840c8913122430087710fc5180624487ad0f56091c4c945e58912264c3d843a78d6a0e9a2edc6b50b1e092c4f7428f8f6e3cf4071828e8927173c04c861e874f163cbc74139874e04e21dfc70d0d823bec33141fd83e20efc86d8c3911ee17c415685ff076e0cf4afe81f1077e436c61c82ad0bfe20d40f5883326e104be15681f10be217fc0fe82d3025e0efc86d8423a6e230e2097c1fd025e108a0b9c6ed10ed04be15683b70bfe17c40b986c303fa07c4193834709260cf419882d32bfa0cdc2c486bf025e1ad41d0869300d607ac1f483b923de113c41384fb00da294c53d85db0eca1844462808d02b2011c17e85730a661ef22edc71b0ea2566446a87ff05f904be19e95fd00d60cdc6b381eb06620ee4169882d23161d8c3b4807b10ce4f4c0e88621118a208c48f84b30716146c15093b5025e23d439782fd0c5e1dac3e791bc8b1307ac360858b11f601ea249c3b70be20ab40b981fd0bfe0cf419884ff0b7e07acafe86c1066e162c03588a500f5108e6b58030877b247c018433180a2205c04682ed05510ab60f893670ff20c9a0fec2ad03fa112c27c42ad82e60ab448f885e855b112c0fec1f1077e604c86d895b187105ce0f88173077e436c206883f108e13e20b9c8f30cbe13e422585ff02e616242f883b703fa0cf4429980483fb17fc0b9858903e20c9c1de83250be20edc0f584e10f160cc400a94432d961d942ed862a82e720b40f885f10bfe17944798173018a436c1df8347077a0c9422583e90e7a07ac30e83b9066e3e5c35f862f0dda18044a9846f092613ec21b893715d62b945388dbb084610840b8816f10ca4d8480c8693074211ac75d865103f626b428081fd004e0ab401f48658c32247c43246018e7a224430097510ec90cde19b82ef2bfd23ee03a956891ef256cc09417382e63afc20641738bfe23cc2f883b700ee13e404d8099164605ca26cc46f08fe13649e984fa81030cf49408fab010123ce41f840c8187030c9d548f1889a113c9d5424b8d6a061a0f8c1f111de31420f8c3ef0496604c49681f08cb7247c206424b87de4d9c1db824b0bfe2c742f8424b87de307c9b385ff11e2313432d81eb04961adc47988339a3e117c2288d2f1576189ca5f94af1b26120a125d3670bfe07ac419944313121884125876491eb025c04d979291e7255462848f187de25844ad8c51122e314a477c9190819197e423840c874f0b3c40b833d06320e9c44185ce8c3f205c19e809b0c3e197c1d343d586b20f5408a48ed8122227c87a82b3275523ae3f18a6883171bbc0b6818b0ca123a631791468857007cac6842b163d1c0e37492590e05236e98f9741075d234600a91e921ed232e38f9598916b28444b348b180f201d42dc48af8fd243ea456c7f31521223e46b8fab0eb6223a455c7010e0a01ea199cb6300aa0cccb5448a98eca149426a8a6e911f529426f4683922e163c24a833511522c7c49f8627111e225434183ad09a6462a454c74f1276137a073c629101227e446b80e7163d226e3498fb302411836310860d1199225e2d28014911f189c1d783b509a2134c44a888f0ec9225619a831911a5223e31389c511a656543f988a0911301241e3828090ef1884398876490df0fec26e485d8e5e1d8a42dc7f32a15048e09181d2909f18a4537484d90160cf40f189c525f520c62378d66900f4fcc31390188ff30ef41924791868e081c0f5902f27724e44064967f06e211bc5038d191a6d1d0e19d8335272201eca2181e90ec50a8e043880b067a341402a96a906320a8a312c7f31a0d055e4fc95ab27f502966c48831002a02940ab44c18fe613043c845fda14a5e0c09287b488cf17246f48743152110ae28e8466854f0cf4153923e80271fe4276851b0c4a096454881250025080682f87f32fba0804bd5807b02f210aa00dd43523221fcc3db801b0fe61e4482f94350bfa5374c0a90a48bfb026c4418e130f7d006e9e9905f0fe6123456c8807003610ac091817b23d25ec403d981b0bfa2b223fbc2432ce91ede28f87908f27248c27d418b831629b2362c3b707a640ac192457d87a60c92212c425084205b4436450b864e) (ReplayFast.packedGroup 6 0x47dcb08805d127e2c7c22f87570b160a5c25c84d30cf21cdc1cb89f08257246409548fb9bda3bc2095c8f5123204aa05bc34915aa2b4c3f58d191e3e0dc421a80b701ba26bc4808ff891331884a524885846a137a095c12b0061211e3e493c5184219f2095c12b228d121654e87eb108e1e0a095c485000a04ac60a46e38d4a035c93e412b8256332236bc285002a078c26e412b923a184c371888503d60e2400e9321193e30c4631862f08fe1b5c34986b32bd204ac44c871b10d23cac99b46d7842618bc3f384a115aa37743f596451ff213dc82b86d706e1226630981eb053218a43fe812b1b46127486548858712007464f8c3117ee08c435287eb0e5b2b5425046e3800a3054664891d0fce184c37181eb000a327c6188c4b18c60f5410983ed08ba0a6402b8c8d0d6644fc2868715195e1cb456a882d153a545a418c3ed05cd1b8e0028c15000a21f448e8cc9193e30c46318bf70fce1a941098349120e350c778465f88fa11ec482852d2be220720d1d3c51e562cba055c61307c60b3422d80050976136c19d80aa82a705c40b7803e800b068c002891709d9001647b8005122e054a002c005122e3ffa010c721000d00467959803165d001648e800511ee184c01089410022015437181a31232197c65746e38c26116c550841d16560c3c0f18d2f295e2c8a32fd1470e3e18d448c88f70c2600840d18941000a00440909321003a318c228cc4b110a2fda008c65f0c250016225861311ee068c1f5801108a2246444c8f2b0042600c1199147106a327c3718cc7195a3184645871f000a30c44188349006e2422002c0050c251b8e008844b123223dc44c81a30c2600848a38c9f106a08ccc018f2b07d61b8c6648037191a001447f46e39232068c3718cae800b116c00246e38022112c48c88f71132184c0109147193e600c79586e3191920c664f88351e5630c41a4890910624cda44ccb530c25114630983eb08a2123457e40118c26112c47b81a3123224748a38b530042017444c861308b6004244cd8031e5630c46578c63191a22641a48d4c8cbf07ac32f8086910b11fc419457f85be0ca42df953a85a71c7c2bf41a391ee245c16981a302a7184c405891910a234140a988fa85a7184c22d83f7083a2a845958d2f127e0dfc1138da28347068c30988f700420b4c486870d0d524be4b088663121e22146fe8296921f55d420689f085a7184c0f582d308061ad422e918b163d24368a381a311ee246464f86130042093430980210062600c66480310c5e184c01088ff986223fc64649098c5e600c795824d150a2b5444c890691f7184c19e849d2d52454418d86271a3e56e458f48419c86005235fc1e3092e13820d1c8f70ffe184c01086bf0e1a1aa40d18b110c4e2c7a35fc8f71082327c47b8841199223ec47b86bf0c2600844208909228d1afe30982d308061afa484c24d1211242e14284de921318bc6188c8d0fca23fe286842891fb0fac08e80551c4923ee47b80311083184c43c88411dd923de48c88f580621f0648b87c083cb0fe40f280e902c923ce28f817c91df0f5c8bc48bfa94a236a452d4a514092266ab68c308f3f03243cf489191161dfa442c6132686163a43ed5c90229219638f92c92586252a0d9c1b31132455a05fc34f0c5e05c407e80cd017d217e5bb83d717fe21660f5945100cd1bee0cc86fa908f211c3c047c192321f02423c82d0efa3b0449f48358c5e3e923e0d8372525161608492c8877f18d408287c0835b184c1df86c1035a1612419c94d1d890a1e5668287150920be1f28e608bef21e49b7428b8516043207fc5f701fd209e319863115b634fc56a8a9d0e8a128c523889d1aba093a3fcca9d1bba2a14b0387848f4722140aa478b8fd65cd454247898d2e1a8465b8e0d19291cb6483950915aa1ba43f5915f127d0fc61f880668ddf18bc377965c8e471cc445047158d4220ba1e0c3b7003a4ea41e0460b87fa0f3c22983250c1610121eec3dd0c163f722f6c7230bda1b62388c72f0d11122619483a10c5a11d424446dd8b96173475e45538aa65f342c78d128daf1db401346c38e3635d235bca9d1bba2a14b038d5c8cb71cd400a44f78c5e143c8974489a5de0c920d1cd2f0e1a450433181a3167e1da427b88bb0f7902263e98089157a1222264c34b0991187e1a488f911ce27dc562878e8a2f14cc28b44c5898a1cb230ec53307210f6638883d887bb1a041ee9622835b1e240d643d187a21a02309c917123200c448c861318f114e629c871d1f29104e209807a8023565c00888591a5e215c07785d9070a568c52c461b8b4e02421e0c3c119f60ff22ffc955120e30dc1eb8bfc8be307ac360858a89cb0a64b3296388687097c30d42ff8e1a24b40188b3d105a247458f893f18c601dc03c85bb085a05ac17f8c8d17ee1a9c2728cdd0c4e0d0c3f58ad5120e1f0c3e4915118290d0e78f8e87068513964ad8030890b245c671442997ee5b8c1eb86551446241a206c09916b10e361f789410a3613ec14d933886271e5c59d838485ff1c540f5861e858f1e8c54742ad924e00c2150c07b29820e041a982fe83fb1c0445593f30676211411a84e283e30a7c150881700a904e69ef8090803b07f400e812f901e00c200ec1fd003a23bc1f4401d83fa007427d861d055a17c42ff83b7163a10a46b3401d83fa)) (q (ReplayFast.packedGroup 6 0x248c48f90db038a05fc030801d17ee498c631417f838a21f45fb86ed0c5e498c72f8c5f0fce3012073c00501ce05fc1f482df064e0ca419284f1063249241dc8397003a0fbc92584050ffe468411c892709f60a3450a87ca872f001492483b9064e0b7c1f4927f124e101427d83d32d1e0d2421b88df1dd10c660bf8030851b035c6ee87eb051a3b5a0bfc0050626001416680e70142492412681ad02fe007418c839712aa2ffa1cbd24912aa131c60e8c532496325218cc00524922ff464980d70e2a2b546ee8815101d08c63978d1282ff00140738e0d049a06b41898e0d014249fc43e867d120e2b54493800502fe317c0368cce82ff2a740bf806d104a30145f38c5710065a3a0bfc00517fa324c0bf8c1a81cf0014073801d04620fa416f832706520c9427883a107de2a5c1fe803110f20c64202833d0ffe3bb472a88d51ad616fc31081e9070a4afc27d4385889e242a18cc005068e0fa410988fb0dda203a118c00504620c4e65382ff92aa3292118c00504620b3666782af92aa3342118c1ad01ce028400e8475055e2ffc2638c1d18a608c425042af835a039c050887912aa001400e847518a20b342308e55055d0b3600284751bc2324caa38a230e290abe0028bfd0d46306c2ff82319a8608c2073c00501ce11820ffc6f7005507160028ce081cf0014276847501ce0fa416f832706520c941d080d70c5a2d4c202803107a64b9443c83b90f663f043fe8629294a14cc2a691a12676233412f888d1ad601040bb81e303a61c6c0e2873481cf001423a80a124fe039c93f887d00a621e43fe86290f663f048d08a552676235446694a50a9a08e412f888d063e35ac29781770082078c2cd81d3075e1d2c39a84d1035e032449381ad055e0b3464d81ff18150b367889534855f00146678c1b03ff1f9c10982af094106b6002842281e3255461c40e7aeee2554bd440ab867a1ffc71640a199c6017600294f6806f03d40184005800a03d4225400591ee184c002845b00ba2144073958d1b460cec11681f306250016309805d123200dc002854311e9001602e8037035a1c3400287b8806f246447a8919006202ac050801d123200140788c31182a0174309885101ce2464359800500ba184c42880e70256247448b81eb1576368c19d84df297e11bc48c80370d6a0e9ca57831b0e9a4d5434587c901f66074483412b898237dc77040f18c2602ac0f5805d014221440738919000a10ac58f918b0d261ad40788c15006f184c48c8c4b122e2cf46718caf19a600dc1ca40f18fe6171a055c91d1232318c050800507f603c448c80ab182903c602e88510c26247448b8abb1b46117419d81e30eb6136ca5784b28157184c02e891d01424c8400e885101ce451c48c8917127e2c7c21680ab01e230c464f8ce32dc6312c669836f1c36270a078c61300ba214458f8627127e1fcca9088d70b1e135424140a1800a0174309885101ce015c48c80f103d60fb489f8fbd289e117411980150906183438d87c90fe60284b7d40f180ba184c42880e7049a001443e891901e22aec6d1833b111e1f244838ad51bba327cb71870281e30174309885101ce093400291471232245c49f8b1f0c4e02ac341848309a6078c33c84d5115a0eb423188d7063207fc3e4879709fe327c61888e9085102ae31383531152462c0f184d52b2a1b4a02ec9190062017448c87c101e202ac66440f18c26116c002870d2b2e5844697885701de176452c83848157184c02e89190f824e8400282cd01563f340958c148157184c07880ab093a5632095c919123a318c02e87c10c2624649d0914702561ba46d180f105923ddc8a184a115aa2b4c56e8ddd151639c440d8c9f17ee312c05f805e825701743e086132742451c48c958d1a5e07a417f914302550bfe34991d5049904ae02e87c1059a184c24e80ab1a5e0624416800508be24649d0914709422b545698a9d1bba2a2c09581a3150a19bc64f8bf718961db464684f7017e128c83f40ab8c26116c055809f092a163c21e42cd80ba1f0430993a112320bfcaef82cc85ff24640028c14859b017430987c1274211d448b891d228e24642508ad312060b3407882ff187631ac5f38c5b020a4b2217fc475106a45246718caf0e3e1142078c7130c264e8400280ab2a560f8c04f94a52c1a49d4b5780f1110649ea166c919123a318c3e0805d0c264e84ac68d2f03d2174438d8189105a11d42508ad5153a2b4c3f39147106a246448b8005151604ac0d18ce3195e114405583e31e9a32c2095c61311c20d3c1ab87810efe081c108802b059a310202ec44b12323324002812b0c261f0402e887d122e2464386891d2df60f0c8fb86a9072e0324331932109fe0bfc60a445f8f924f14a30867c85ff184c48c87e704260dc45068d3d20ba0bfc7ff43c3adf600140958919182a001430987c100ba21f438687e704260f0c46f88e308be12146978ad503d2128410781208787001430987c100ba21f448b872d1ffd0e5e309870d0d520e5c697893903d237f43b4858f11920f0a396c91d1232318c10991470c26017445189190e1a12d41a4845f1a5e07a4107812109422b5456d8ad317ee32343f58e3112063f2c1c7905705ee32bc2cb87270a59117e10986130e1a584449f8b1f085a117c313836d02d61fac44d872c872f1c3430986a90cc6) (ReplayFast.packedGroup 6 0x359c4cf90e71839050600280e7035a05041db862307aa2c7414c806b16c50506002800919b21dac3e68cb5211a1b3467780e7035a03d46d98ad515b62b4c54e9645150a34fc48183472bea31440e2814103621ca443f846122f607ac14c83ed1caa03ec6e286e9019217e20a0c347028209b430e8022828300143b58b49183654943d140e78aca06b4004814101cd06263e6815592aa336a0a0c0050d6218a40aa8cef19b62ffc1eb86a501ae36cc56a8add1bba39c4813872f072e1d9c07d81d5028105564aa800517fa33643e68461038a0474374828d1cbd047635886292bce1da49a2858e81cf001423a80e719de336c5ff84ad0f9a1dac1eb80d71cbe1b8c6d986f7069a2b54499932b0fd623941ba40e792aa001423a8b4917fa423466c8cb507ae035c3e6876b1b661b8c9ab8ad515b62b4c56e834b069a377469f89031ce2551cafa92ef0a0e0554264881d13aa26344ae804f0326051a03ec33d07d61afc0f8887f04aa2102031c6bf10fd002603183bd00c60ca419380e70012423c2df807d0a3600741f7834703120aec16f908f00fa0fbc1a3851b0772101410981ed023a237c322904f2091047616f811d006107b600282e2823b001484783b9068e1014109811d0fd2015c35a83e903d607b437486ed10b907b6002876d0ede0fa41a38279042607b482e8a9b15462a9468c8dff13ca195c8e18b73019210b427d815d16fe03ec08d8b9f002a08e46d641ed906e009c0f641898312101415dc3ad00610626002908f07720c9c16f83e900620624146c62f101d06263f4827904264b9408e876f0eda0f0a08ed153209101f6002811d00ae44fc2304009800a018c2788329064e0b7c1f480e70742002434a83b900fa00740188879031239541464189800a0ca41d08695077218b427684f107d20624146c9590da106260028405042621e41f783470c521ff419483e908020a64af4880f119a1ba438d882d014e04b40b9c92709f504b621b8b7308fe282c27940a793562a6c50398850f0901f6002806306520e84004869507721ff4073828d10f20aea004c00500c60ca41d084ed09e20c9c16f83e901ce0a3400483b90b7e05cc00e83ef068e062420280a7000a1ffc193834710f20fa40f5833d0806359c0438a551362136446a828500fa184427d804700da2854529839b0ae608e4299812c831300142df83b9065218b416f83e90fd24b940c4876f0eda09e41e1c027106e36440214279842620e42218f28831300141dc82df0fd20ca431683e90ac23ba449a857e82e700141dc83a10c5a13b427883e9080249fc20282130fd205fc0b980c90caa2e5c5368a7314ee20e441b8903147a34f44f2880f0e4e357496686ed0e3e23843b786db0db20dcc85d84c282ff00142304173a4fe015c31681eb07da513c0ad80fb023200540b9865114da240c964880e82e71ba40b94009851a018c19382df01ce05fc0c4801d001210120c4c00510f239542304009800a0fbc1d084ed09e20ca41f484010012029e4ac83fc8013001410983470c521b2c3fe856510f204c414c95e9101e342452a86e90e36029c18f85b903120f0c3b7876d1202003441d898b14c2273c026800913d229ec13c9621061900263168ddd150201b402180091d750f0e31693fd25ee45b215dd33b111a3ef4230428d8062018e031891f193e039c03182db21b62204491891f038a0a3434986a104661ae4b558739200601b461f868b08de285415d428da1b60a34440892312c60f0c62f8c7500da041c56a89070f92211c3df833d0806359c4d8838a8787436c4b182db051a248c48f83190ffe0c4c56a871518da041c19e84031ace26c4bc9431380da318a16dc881123e1ff43658629046e2354466944305d235443af4063800a0c4c00280e700c61a8416d908f1926255464a42db800a018c34b86cd12aa32da031c1ad051a028407a80e700c6423c1d6867d120e2b5416d82af035a0a340738063211e02841d6867d120e2b5407a82db0fd6377454e89552d5a325460e821320ba3574843893523850b6e00287eb1bba2a746678c931bc2591416d43ad90f21ffc8d38deb0bb50b6e0028c1b2a4a456c82e8d5d210e4b348e185cd05b6009a031c063055e0eb403181ad051a02844aa84c70dce32dcb568c1d120e54241098ad5125e24cc5db43ad80c606b405080e7075e0eb415743af92aa131a1d6c0050c521ff42b2828d10f203d42308955119a0a64af4880f169a1b9c65b8c1d105a35ac374871b120e4d5c238818915aa2b4c068876d00da240c2a2417f800a00f42304063800a06b414680a101ea039c0988cef196a333c84683ad18a20d1c0bf8c931bc21f9438a950915aa2b6c54e8ddd0fd646e45428a390caa1db406c80d100c6009c10a91c305b61e1a0bfc005014206b41468cef075a314443c80e7026215943fe862902fe00141a38ccf169203d43518c1b2a4a241c56a8adb0fd62a1471895271202262c0268283063e23521d6c005199e2d24451927f0d46306ca92890715aa2b4c54e8ddd0fd6240c1d68c9325ca357483f80d921221b7416d8968875b21e4407873f1f810e5e397868a851b0a341e84319806a19f44838ad5153a5e34bcc9516851b00745a983d482ff001401185510b9e1182073c0e7123e00c4073828d123e05fc64f428d88ea19bc126417f818a))) (q (q (ReplayFast.packedGroup 6 0x123427d40238192035c19286cb00a2008c1f881610a660e8407d942e808700141f483290ed626ac5368043140e2b9454d8a85155227a400e83890aca0c9c451804d22de194c37480690a765c1c0074069876e1dac14c832507a6101440b8b631caa0cf441688690f023de4056404d800a1dac1f4840101b2035c06883670eaa1e0c4c689ff144200ac026895907c256ec11e832d04f900b600282fd06520fa4471834906960d341ae835f06b600b403488391052050640984fa80d3001417e87d1080a1dac1f48069105a2d8c230406980d22bac49b86f700563aca034ca9f14e21e140ff8652805b00141a484fb06be0d741a6834b11c61dac19483e91be600b4015883912262a8c6ff90271025012e72a887f006100b600284010ed6238c1ae835f1be6141c2648a5f0a1e0d2427d84f107d21bdc3298a6d14e6357c51e8d3d1ab620b42308b63091a101436283d307420c94afa95e9053258e42d0871b06761b644554025800a002427a800705be0bf43b58329064e0fa402580251072110c10a836d141a281c5058d3d13562bac3c28647126d0096002804b000e002417e82df065200b43e8840509e213d42b2876b064e0fa4230895916c602341928025028218bc39780688283035c4d5916f140e1dec7784025800a0ca419280d707d210041d0862d150a26ac0de89c114f629b40218755004a274c24495ce811b0cf4201833080d3579c45588450061012e002800700120bf416f8329005a1f4420287c909ea1dac19383e911c60d241a384fb07de11845b1833d091a0fac198980509b613841928079085a075406b808d008e43e40a386f71382012c3f592e2809700141a5834d00560d1c1f7834909f6238c202856516c60cf424683eb105a58e4c0284e10ff20c942dd81d51382035c0128146805b001427a82fd064e0b7c1f48069009611840a0802d1072110c10a836d1a1a356a0a0c0050d6218a41f484450dee03640de836f0c5e282c3978aeb2bce1d9c49b88ab105a00c419d8234805b0014358866d0c5215943b583e908020504317872f2bd2579c3b383250dd2075406b81892c8a00b44e08aa9141a051c69e95eb0eaa0094524824e831318cc44e802b0e8a19646f795ea8097001416f832700d20bf43b583e911c60d1c1a5834d07de1184418832501ae012c0c4802b11ca20e422183751a1a244a0c4c4450dee0624329404b80961952034c00509ea0bf43b583e9074218b4230806913562a6c5368a07032606f44898839028106f622286f701b246ca0a0c76b135629b450381931536244c0a089311301064e06890b312660dba0a0c76b13562a6c489802b125e45b2034c0050ed60fa42008349068e0d2c1a684fb07de123403485070992050403288390886085448991c7154a2bac4f295e3126d050628785070f1e009c0a084450dee062653b8a7113ca2bac1ba877d126d05063c780270f4d01a63168069064a0a646b386e924161012034c62d01ae44a4025ce6d14e620b469e8b630f06084c202401180d21d1453587e10c2a140c29b8570800f001cb80800505fd001e0028011199e03d400380c5123e00d40048f2b01ce436c376862f135a2bac49b84370095039e86d83490097248c62f40118012001c48f804b0d66436c062862f3006247c0e286ed1cbe03d4073892317ee5aac00e93210021039e06290db123e071437689630c5e600c72f80351e56039c0a08e5318da07ac0c483b7003a0f5419e8e5c8313031448f90db038a18bcc0186ed1cbe039c4b180351e5605047298c6d03d603d40088319068e0cf42018e5d187d050631780f5191632b428684e7237e0d7ca8440e797d62fbc4028bf480970014004800700964f143e6843f04d1012e0028007123e012c01a80c50dda18a4004862f21b6397c073869302821ce449195e70ece22c46a88bf72d5657a40f09631016252bc00a4141800a1a4c48f8629018a11d44b186d12b5e46bc4588d5081cf436c062862f0dda397c9ce919503da241c56a8ddd0dde2662025c0051fea001e00282cd000a06b400480e73006001c02581550ed611844aa8c952d5a1a840a08ad51b66217c00e41418d4203d454e8ddd0d6e57ac73a8d5d0c6220e4497820d004e1962025c005300633bc6498de10d42118402589070bfe0edc00e806783d6513c033404b800a33643b586a1169203d456a8adb153a1fac35b8a392e7e39d431786330c62084c10682150e5e1f844c5814117fa012c80c86110af50506002862f1692035c504907b0b9a1bea003d80301ea08cc0a081550ed6255465b84ad192a5ab429e9331005e1adc5298a7b15522b542bb93bf1b62380c48393ff037a09d40034141800a33bc8468c931bc2336465a876b0d6e29ec5548e6b128a56ca073c1ad0012039c0a0819303121f343f3827919b506260028009035a039c0a081930c5203d44aa8cdb0ed61184af482e710621cbc2c7840318a618bc19a8189183909e636586291826205c02880230b36152c6e98959053231da0c9c0050c5203d466c87cd0ed61184af482e710621cbc2c7840318a218bc19a8c1b03130d1c5c18f17101905060d680e703da00240a08189032507b61e883d52bd2008c1678b331acd064e00280f512aa2d3466d8cb7095a1dac34b8db315aa2a746ee806d2c8a2a14635834708c2314c14c848d0dd2) (ReplayFast.packedGroup 6 0x29c3538bfd03d617c477183a718a2025c19a80b7142a1fac78f8371085a032426f97ef0ccd02de3a483a7012e1aa443c87cb202608e407d80f9072e05743bb85b101c635ac15f882a814f001420a86a9096a228c5a480f50c7e128456a8adb153a1fac71892cd20ae029c46f876f01ba2ff40f58ee318a24a6405b40dd80923b9c0a7913681a7001464984b50c7e32d434d84a115aa2b6c5698a9d0fd638c448192cd01a6064447091c306e2203c00281950d36237c393876f169203d438f92c921a224044d78a2d01ba11247e583210001064634d84a115a6240c56d8e3115aa2a742388783014e0b5440782830ace0c32069c005192632d434d84a115a6240c56d8e3115aa1fac25a88a316921e6c1a4905706e2032406986ff014e237c0c88bfd0d8207ac2f8916b231219ac0ae873530a614aa0c8c69b0e4e0e3c7e592ef05ee14b2053c4a115aa2a7423887830b96029a069c69b09422b4c481841b15b638c407a871f0c6a35348688727111621ec55c894b210a21d2050c005014207144b180d30d8e1a040c0c7ff1102041c19e88d523521702069c1c512c2258c05090db000e337463c80d315aa041c046867d120e185c65787390e9206fa069c06d03c1023635e87fd0c5202340c9939105de0ba446a91e903c60812053c0051692228c31f8ad515ba1fac738818112d207fc62881910dfe034c05386a717f907fe1a38973032a0db20f6c237020e2cb4a4a41e1923e230a0dec58f0d11061e354818683771d7c8b587630ab2189c0f4852b230619aa069c0050dfe029c0698bfd1d9e012450141878ffe061c43c9059234e37aca19858f26a61a2a0ccc7ff105a00d443c928082c31ffc35e86290b6a09c40b08552831357bc2c74181800a2d240c481808323001456e8e7115aa2a043f580d306ea0dc40c6819111c61b6c25b871f22fd034e00280c901a62ff4360918883271ff4046862921964e420c4c19703320dd20c0c2c70df905866b4935323d1050631080d983d20e12053c3ed03d61b04a278877057a0052046c7fd0d7a0a64a9b805323d20b946848085866a0052040c18103a5010e31487fd1199001e0028043000e0ef427c40518c5e0a1a026c9611995010e021891f000e60940e24043800a001c27c402d8faa023424940238156015412c8673092e3f5a004cae10101001e00383270652008c02183b7003a00241dc824d0d2a0e84033860a80130014021801d000e0c9c00483fd08a60f3c2028819064900260168043076e008c0038329064e0b7c0048051080a0f4c026839906490146021801d076e008c349881700d22d8c72a833d08ea034435f977305da21fc5e38d510b8a5292026c00509ea0edc17e876b07d2084c3e883d3064a0b9c1d0862d13562a6c50387830f02193449883728087001c1de80050046001c16f800909ea01342df846106520ee434a83a105fa0934349876b064e021402884051ace021c237842d0f16285405380c906de281c02189aa814f500482380fb073a0fba042c349068e13ec91e83ee809b002427a8023000e0b7c17e876b06520c9c016804d0fa210140bf8b63010a20b4321877b014d0216002800700120bf416f87d1080a008c349876b06520c9c1f48b6300d220b423a832501ae036410380d107de0214317864102c210dc0a0416186de272c49b4085800a0ca419380d70ed60fa44d5808514da24cc32b40d1867a39541f586bf01a207c206cc3711a1a1e12068c25525fa163c9b4404d800a00b4314800709e2002427a80230d260b7c17e876b06520c9c1f4804d09fe190c3268a8513562aa4503895906e20ff410984051caa145c099404d800a00b400484f50046001c16f82fd06520c9c0268051080a1184034c08d16c501463b5821321be48bc54d864513550136002802d000e002427a80230d260b7c17e8329064e11d419280d7245e1014230876b16c639544168869237a0dac31785330e2100b600383270692009615684fa8047001c16f800905fa1dac194832700460ee42df87cf004a0ef427a802d209a010e317812e805b001417e87cf0ed60fa420088a309ea13c401686330c62010c026820d0fc6014410a81890dea1e3a028c4450dee48aa026d04f1ab9010e00288a308020fa4278802d0c5e18b41d0872f0c6218cc3e7876b01ae1924192837b206e0fbc021877f08c234f480c81eb15da18843b18937115610b421b833b121613ea021c0d701b220e441b8755004e26e4b228245142a2e7c1cd81bb021d00b63e7876b0d6e5bbc0de89ab237a45bc5298aa90dea2a6c41c80d10f4a35741068010804b1f3c3b58329008600b401284f08087238c1ae835f1be500b600287cf0ed6237419488e30d6e2aa43d28a53068e0fbc1a484fb07d2228c01692e509ce37cc202882d0062081c4ac83fd091a359c03e402d800a0d1c1f7834d0696238c3e7876b06520fa420080c901b2035c1b28363064a5b7c8fc86f515d6004441c800f265a411c1d04023800e0ef4011402586921e4a011c009000e0bf4194832705be13d42788025076e007401680230c5a18bc1d086b10e5e11543888397206e152c2a7832501ee00541e790f3092a0ff2011c005003a0edc3b58329064e0fa44d58a9b00461d440214023800a1dac4d58a0707d21f44202802322de1dec4ac837307fa10b421b833d09b6)) (q (ReplayFast.packedGroup 6 0x1f421f833d014e1ce4354892300fe1a246d08533037a2aa47018e8d047221a44a9831d131247bc338858110ce18843728337264a07c20dec76b0f9a03d454e8d710fd601b47828acd150a000c9dd93c318ae083431e84ff1d4e1f8433187450dd2111449b40a780fa10fc9ce80a715aa36cc349812103d6100c6b3935b1312510c37c40a780fa10fc48f8035273a1dac3e680c501ea2a746b8806d0006356c9dd8c7b041a085448f8035018a0d341b0893706d21bcc3a287e107b2248c62b407d923e00d49ce87cd01ea01f45548ad51b661a4c05387390d1214cc746886912a60c744c485810c424b643a182b911a9029e48f8caf124603d403e8ad51b661a7c0628635123e1dac3e68617014e30145f38b8307320fb461d40a78ed60d2421b89ad16162bac5f089370dd20a6203eca9d00da3bfc4918c0480d300147fa800b800a13e40028461037a203c1388c39169a08143b587cd037a029c19e800b01ea001c03e8a1515aa36cc3498069196e037464a8e3b17fe0f3404381eb0be2359c0568c53264210b42378c6b2c4a0e6c07d82452802208c064807b06de0b245068a071a7a36ec4d58ea70c76187a03ecb4d0ed61f3407a8a9d0fd601b463580ad17fe09e465b86a901ba062464a8e3b1d4e1a9c56d8ad3147201f43a881e080fb2ffc7cd92d7068e081c03e8c5283c31dac451878f03c246e4542834d0992004428185370b3e269213cc69f04f236ca0f0c8e303c109e6569890315b634fc3b587cd067a09b407a86350d3e26ac8dc8db10b2e0d1c629839107d614f435f8c9510fe3952138c9550015092634d806e840b002c02c815483131aa46b5870f03d2113c0c4876283c323e41068f04837b58ec00541958d524d0c0de414f8c523954783813280d31a7c34d8bff00d23252056c0870be24f4a005c005014e01640038c3719b233bc27c8461038a053c35480dd1926002c5548ab11a7e1fac50e8adb1c762ff41e680871ace3144216846f068e58941b780fb01925002005c005000e01640a7880f19b21dac3e680f5001621cc18280ad0a66091c0ff8c5080170014003814f01ba324c02c8cd90f9a1dac3d2895b186e09b407a8205144a065457b8a1715ae078471d80ad17fa002c1e680870be2359c628842d27a611bcb128c6903723d72102c0050d521dac5a480f5142a2b5471d8bfd079a021c2f88d6718a210b49e9846f068e5894634839b01f60914a0080c906de281c6dd8205135506560028007029e0374649805919b21f343b587a512b630dc5a480f50fd628940ca81e1143a2b7c71d8bfd079a021c2f88c51085a4f4c1a3836d18d22a14106820590223d720cac7cd04da03d40568239032a002a0f0c0050fd62a74003814f01ba324c02c8cd90f9a1dac3d286a912b630dc13680f510d2251c1028e030472002c0458c51068e4a14b128bfd01f6021c7c394008117001c06e833d07d60f340ff81f10116081c57997e31ab5002e07a87d303c2278c0058acd068e0922102c0050a661ea40ff947318a107fe35486890b1e4d14a2841e1800a1fac54e876b0f9a2d2407a84bd0fa62adc2648a85278623e4106883d1ab5053e002805919b232d40a781e11b662b4c481830d101d0786002869f0d362ff40348c92837f1aa43884195800a1c944a5846f090e3814628414f800a14cc02c8cd90ed61f340038cb52a221af43148b6300d204cc4168bfd09fe1a7c3bf8d451b65037608e93e116c5034e35e8e552a6e21fa053c00500b2001c9e280a701ba053c27c846112aa336c60e876b01a627a45548ad51b661a4c0ca8cb7037e064c02b8c951c762ffc89f8c530d3a15a482841bf90d221fc777845518a5065634d869f192a2ffc31495e905324e44422918110d221fc77781d109ca314a069c95500da034a0c8c87f119a233c3108084829f03c405340ddac76029e0028059000e30dca928cef09f2118405381c4816f04749c8870b108a0cec0a7823525f621fa053c00519b2256c05b80051836029c50a8ad5138636cc628869301ba32d422a887f0322064e08e93e1029d06460028057192644fc71d8bfc829f18a4213811c81bb001434d869f19262ff405ed5e9053213949c894a5108a0cecaca40a7800a2d2454e87eb1dfe437c82b8f1f0b9610d44b440a194020cb202cc005000e02846678c2d12aa258c4b08cd118ea332c0838923030202344238c5f182232240368ad5120e1f0c349869b17e632ac02c87391b11028600280a1000e247c27c846110f2029c93f87ff067a3bb472a84c711aa35ac4228955030e18840f4838519264a6465a87e50d36241c5698d190b123c92053c0050142247c27c8461000e023433e8057014e255461c8c1d192a02f448f895501a7249c63540bd800a247c4aa8b4d08c212d427c88a301ea01b456a84a10f861a4c34d8bff196e07ac771874918a60e9c17980bd11be1dbc06986ff0e5e45aa069c91f196e084c5b98a0d1a7a4b345058aeb140e28f46dd8437169a034c82e893709fe1aea069c92f107220dc47394a10db61b7c23e85ef098902f61098b73141a34f49668a071b7601b44f4843706921e043c189ab107215b413f9137047627f44f987e1017a4372053c0050142247c0038c372a4a00143518c1b09f21184677808d1926015c06980a7016f249c63440a7800a1aa43a488790692) (q (ReplayFast.packedGroup 6 0x1f603e817e83971f6c3ec8c088377202c79e407d825e01f40cac80f038901f6005881300fa06944aa8cdb1872062664a8cb718d61f6434d806d2fd9058643b94a509c1050641f8190825b00c4065cb791696419205cc6af170e5cea016c31315a9002e00583bd02fe00b428d84f509da383400584f105be001c0dd8023028202e2016c00b077a00b2023c4991096221c3bc402d808e002c27882df000e04b40bf81410196002c5a983ef005a05841d04141880a02343f483b8825b011c00582df000e0bf43e787d1077210140bf810f814e00c2023c04702fd03de9c881eb0be24f4c03d877728ca29f2065c4fb028200c2023c00b09e20b5411e804701960092069c48d03d617c41f697308197002c05c83a10c6a1c7c19382df050e1004003806d142a032c1f791c520260c9407d81090be200b4202808d01a6015c09689010eee1bc4379807b05921d12016c00b050e0c9c0368a15238a0c94003802d02d1032e0058287064e01b453d89e905be001c5a98405011a084c0698057006210443b7876d01961b040f585f123120fb407582bd289e35ac03d8469002902e60058025000e1d24354866d00160c9c16f828708020d24036843713d228540b08405011a084c5b983b9141a281c69e8dbb259a00c407b83ef08fe404c3e58f5d084202e411d823f02de207443589b913f6043c158804905960a0a07bc455294a234400a85591cfa0cd41da82e101ed05860058287064e01b450a80070d521ffc5a9816107de404c3e580fb04721a2c153858f29b63824bb940478016011c01840b7832a12341b485552ac9011e00582df05fa1dac27882d5047a0a1c1938007008e101405b83a10c6a034c0b940a98d7a18a41079537053246ec0f480530da618246b580a90461034e1a48d2b16e502de35480d309f6062405b82b90322078c39d849106d61d8a069c6a9080a0b7c17e876b050e0d2421b8ae916160fbc416845510fe06440c982b8808f002c17e84f105aa0764493823d00160e8431a871f05be1dac19382870802001c27d834900da10dc69d89ab135a2aa45318a9b15ca281c51395f51aca085410680470dd24e4449b86db0db2211441b816d02e2239c2778b63084a1d1418281cb0771011e0058287064e13ec0368a7b074208f400380d3008e0ee4310889b00dd0766493800b000e0b5406e83b9067a0bf4278823d064e0b7c143840109f610dc0ec83ef048e0c942f884032bfe359c175828f297e01ac155424780da28543e582470ed62aa43d28349250a11dc3ef863b0a0626ac8de8a071f360132175c00b09f60a1c193806d142a0fbc80980fb086e001c06e86a9067a0bf416f81eb0be2100c8b58d6710460a3c39b8d6b055507660058287064e01b455480070d520cf416f82fd0ed60f340ff83eb08aa14cc43f87af047207c4045820703b22a9211ec00b025d05a61a387ff067a0a1c036847f142a0e6c1ce920f047203ec19282a70d8217c4aff82eb280104a600381bb00f9032e1dc83a1064a0484024872725de09fc14180cb05ee00fa023c00b050e0c9c27d806d155229ec21b834907420b7c003876b02d22c2c20280d3008e0ee4422853d2b661ebc4a2823902520fbc2c18589064905a600582df0ed60a1c19384fb00da2aa41d095f513d20d244ab84b50802001c31f882d106e011c202821316e62b3c5068a071a7a36ec4d590df0c6e18e4196816914862074288823d1d5505a6143832709f610dc43d87df02d212c2196cb73140e36ec1098837107201b44f4804d10da1d144ff95cb12d60cb48b9404780160b7c3b58287064e01b455483a12bea29ec5298a1506921004003833d01a60ee429e95b30f5e21a44a389450472234c308812907de404c2c1897101f60c9428186c11b0e011c2ba4129867a0faca52963903e20ecc26d86bf02524ed20a0c879067a1ffc77688d5028235aa1b5d3910676113444242318d7a46ec314820f2a6e0a647be81e910fe014c3ce94fc8377001c35486ff0e5e08c438881bb072d0da659893432e81001600288b086cf00142ff428f800a0a3a038c00500e10d96002871886c700142dc4361800a188a1afc00514690d76002951080670014019435b800a179a1a6c0051da90d2e00298808683001440a4337800a3782198c00521190c860029804863300147234269800a09a217fc0052e7d0bbe00286cc85cb001436342e3800a14c216ac00509f10b3e002952e859b001494c42c7800a551a15dc00523dd0a360028b48850f00141f4427d800a31fa13cc005186d09c60028bfc84cf00146524205800a33620f0c005192506f60028cb481cf00142364069800a219a02cc005199d013641c8416801700140058ccf009a00140058ccf04ce002c034891f00b23cac0738cc7000e06f40f093c5087e5f6a0f0c005018a247c07a8cab0c6a2a1456a8d4d120e32243ae81c903d617c4af483c510cd06f6002805900d2247c795800b198e30b466780f5000e248c62f806d142a2aa439c86a91c2e362434480fb0a6606f443488870f560e9c7e3843f278906f64a98d8108de589462340a796c64f84069407d8dfe1aa40df872f0ec61d7c8b591bb03d218844f8855f13c219aa034c005059a002e034800b0682002c03e806900ff247c1d4407d800a002c48f800700b2436c9ce87cd018a250407a8069006a) (ReplayFast.packedGroup 6 0x249c0e240e389c6137c24683fa81871aa44788d292172199400a82850abe0cd4bfa80d9097100be05c880904ca00bc071805305ce030c9e984d12dd5038e13286b1034a202431485990e2e153c1b18015066a0362061d5e903d62dfc2c7402f84ca1ac40d28479067a39541b181e930920362013c17f005e13ec143832700da29ec50a834905fa13c4013807d0016078c06183b901c60e8438f86350a7a232c037867f06521a4c09080fb0b16062419e88230f41038e0f1828700da28541a482fd09e21cec07181710d6a406408d81b30ec6189c19e882306c5038e39d81e305fa13c435484550b161d8c1f7870f172a1e8420240c383c613ec143832700da285421b834905fa026400581a501720ca41d086ed14ea0c9414c95e9044600140e781d1080a2e541f783ed1b8a13740d580e6805f05fc013809900fa002c0178cdb2c1630e4635811f00da10dc56a80e3192a1f641188e3b120e329c5ff86930d3617c465b873b0236115406180b50d1e314c03a855f13e21e842b187911839038eb058cdb013218a40d280b9194e32dc376869714ea241c5ff87db0d96097460e402f805e083205cc1e30c5202e2017c027096a06c403e800b0eea038c1a480f112aa0a3410282670c5e05740f087d9062608c43509201037a2b543b98ddd0dde00bc3998270805f08c456e8e7115aa1fac06b802f1de20dbc28482d70eaa1e644e989dd03b612fc10c415d81e22554133862f040a0a340f18629017206f4177871f02ba1ba40e2883f16c611ccaec88690fb60e549ab8e5f1c1e0324138811907da37120aec34902ba10cc21a81e30c5202e40de820505de4874133828d053247543b282e104e2074441f80d703de57643ed9357120e1bac56a8ad30e8a1fac540890314b643b446c8d970b4105760f1862901720bbc0de8267040a0a340ae86e9038a426453a883f019209c45b184730d9657a4aec8869039e0e540af83ed1c1d05760f18629017206f4404826705320b84138883f2da2476a078c1e30c7e06944aa820503c20c4c0de835f0e76162c22a87631c1e1c3c9c8833b0f4203c42168d8b0d1503c60f08313037a015caec815d138609c450e8adf1c75038e4aa965681731cec3588766804f009c27d817f001601f419380f107720a1c0368a7b142a0d2417e84f101c60ca446583a102e206cc40580b88367101402b8b95227e0fba0b8c329050e0c94126926281c7002c03e832701e20ee4143806d14f628541a482fd09e205c41d0871f0c6a14f4037867f0d260bdc09080fb0e1e07ac4308189101606eca0087b701c50626202805702c60fb45ca83ee82e3002c03e80f102e200c40bac70f10c24e44354887f230218843a68015056e19dc34441718d5247dc33190b91a52149c2af85b105d600c2078c80902fe02e60a08030804f01f400581890dd206cc05c960b04f20814b2b81e106921f640bf8313037a03c4133862f04621a849008ad50ee21dcc6ee87eb038a1944329883f10fe1424682802720ae5762078c00b00fa06240d980b92c1609e40bf939106761c3c430965703c20814078880b00ae57640b8842d02ea09c471d8ad31a32270c70781c5067621fc11a91811132137a0bac1eb227e137c70784b32a361e343c8417190165764354863f2cae0d24b05815d04e238ec56a87eb06de032433384ff02ea0d94308887f230105761a4828d026244fc70789c3142a1fac5128acd1e3e0dbc7ae820902e2075c8b840f1a7220cec38788610f6e235c7d5874d0abe496a05cc0f103660624005895519b631ac08f8c9500da1f6450a8ad512c6241c71d823119021a4c34d8bff194e07ac65b9391016a0cec05c880b00ae3074771985d18a603ec69b815d08de1984b3f879681734e4405c97dd0f6e235c7d5962b0e9a27c434741b3801606cc0bf82b19012050467141b3801625540bf8809028207120c4c07d056206cc0d6836919b60624b05436992aa0cb610281bd03c20c4e3ec869b1e4201ba17bc12111361884369916a836705fc0d682b100fa002c0d98cdb2c1631ac64a806d0fb22b544838e3b04621a4c5ff8ca7217234a42f891f70abe16c41758ce2836712d4158807d0016255414682052cae078417b82670c5e08c43508ad515a62b746ee87eb1a3239c40e286ef0282202c02b95d91386383c89f827101ae00bc02484b70a1206cc47742f78d5247dc33190b91a5227c429385b1038a0bae41f887f10560afca9842b182fe0ac400581a5101201f40a0829918620b8623a805d2c160b2e6358bff24c6329a158c00b02fe0996358862923aa1d7c0f4858f10c20cd4427407d90260994005807d02fe08f4018426590260992155c2572e790a9e23c93d3010d09960bf8265001601f4147c23d19c5099603e824702fd045e35a811681031fcc517872f16a622b4a52846703c604944318080822f4ecc08b8396848f002c02e823d8fe62de441f932f166e417a111c629044506a624681eb07da3c2ca27815b09ba09940d48bbe80fb204c03e420fac5e218203ec07d0016083c66d8c3918d605fc65384f12c1601b456a8231047732541098ce284631f643508906841f083c097421590160cf435f814084272024314883f0282213c0f18735067622ac3b2420f901e01720ecc72f2bce07643828860841b255413c41d98e5e579c427833b1155))))) (q (q (q (ReplayFast.packedGroup 6 0xefc5fb4009867a202c05a800880fb004c48f80310026247c0e28013018a247c86d892300fa1ce46c48027010102b6062862904ca27e46bd81e906c5029639c8d89004e1a4c12686890172133a040cc9f17ee1a946318c9f2dc63c4203ec00b00262da439c80ad0d52362434480271f8e221c694870f10c20c72013c7330549006e009891f0062004c24c800b003622043f991b48037004c00d8027123e436c0e280c5106a247c4918047005a11d403e96a517ed01f66308c5917ce301402ec6ed029900b667e83ed03d60772013c01309321fbc0238739016202e4052401b8026247c0188013003600b448f8027038900b60058013093222043f98761284e50d4c07981b2f46097cbfc40278016004c86d801b123e248c02381a5004e0484016890703962fd464587c31825009e24c86c10be21d0cb1c401b893202c43548454802705fc00d84ed09ea002c28d88ad0e761fcc70680f500260204056802303c6125c6f480f101cd006e0bf80d300fa030c00d8835004e002c02e960b09e230e465b8ca718a61a5c37680cb028a2ffcb858c95020a0a4472f8a770cf6271c2b588ee8197017406c800b004e0a9c0658ce280bb034c00d80c300fa002c3ba805d01be0a1c193832506520e849bd83ee81bf11d407b8955129209e40de826704e2383c1a3810501ae3b0c459921f0dd629ec5208ddd0fd62b74163834d06ce13ac13b856f0a25017606c802700160a9c065805c81b305fc0058027047a338c02ec05d0061034e0bf801b0186002c01380df01a6008c014849703c602645a987f32836097c117905f1a2a016c06c88bd0f79037e00580270186006c011802903c62d4c06980cb092e02643f989f925f64f4c19d807b02f20b0c12f8201117a4daa069c00b004e008c061801b08ea01f411e80d32c160b2c61c40d388ea07144aa84fb064e0c94931832880531fcc8f494152676606c1a980150aae1824a08875f0ece23340d3886080472d4c0f583ed289e008c04c849e80471fcc8f480150f7e606c310825f0aae2334aea886101be371200dc17f004e002c8c880c300fa008c0f180290036034c426849127a621ba069c00b00fa009c0618023003650d4014812101a604ac005807d004e030c01180290036034ca1a812281a7002c03e80270186008c00d8029286a034c193811f09e1034e990800b004e08f4061812100fa58ec039401b83c60264a1a91910fe62d4ca0d80cb06ca097c97d801b205a22f4a6e87bc805300a411e83648047002c013919101861fcc03e814101a6008c09693d30036218438781e916fe038c00a88c92f4658ba07bc0f712aa09e41a38e0e825b002c013807d0fe605041b2412b89e2101419284fb07420bd41f74123a642048403989551872325460e8bff18d606743e14073ac160b3407b40238016009ca1a80c300fa034c09091e923221fcc011833d0f42235438781e90c42005436980d904ae1d8c990950b0c0e19a4593846f00e603dc193811f89f60e840b483ee80e7582c61c97a100e631aa07bc955037a09c479b8e0e81a747a43f987bd01a6182436940d38d8207ac9b08f9701a6188418a967e8187030c0bf40e7864e05c427d40d38fe607d43b140c38016009c03e80ad018602e406980e706520c941268287064e498c27d884d0259039e005807d004e02b406180d3017203dcb058c39194e3254376862f0d422ffc9318e5f18d61fc44268c1c81a7039c06940f7841a002c061873b0172078c04b80ad0fe628bc1238285109a047c6f480cb067203c41fd86d7089e4f4c313940301ee21841f940f792aa078413395d904e218bc3f88e5e81e30494431812281cf214c39d80b9012e1fcc517824b0d6a4d842ed811f0a5222eca5287950f7e37ac70940d38e7602e40f180970fe628bc35a85db023e1d8c10f94a50255030e05687f3145e0054bc197ab1b9246a4342902c815b1fcc5179191015a47a400a88ad2f261efc19a91a92c2a02d41fd8320815b1aa43f981e30e761d8c345939103ea0734b3f402f8b3a1b62014c1a5015a057402b80f6804f009c156817f004e01f400588a301ce336c5a68c39005232dc31a802f0362213460e87db0186325402b853d0d36241c56d8ad3021638c451c8d3f1206314c6cb893d01f6005c5ff80d30351030e31a960b0c5220240d28ca70dda1a5ca848e5f120e13fc5ff8ad30b2257a448186c2805f32dc31a8b4d2c16336c1588c950fb21a6c4838ad515b62b4c6ee8e31147234fc4818d97127a39ac07d8721005e329c37693572e1603240f582a71b8a30741f6810b18a500be66d8cb7192a14f4451815d03122ffc60e8017802e012412082fb0f6100a60738c392c16336c013807d001600bc64a87d900521244078811f194e2ffc3768e4c8053039c66d800b00fa009c0178c950fb230e4b0580c3194e1bb431782310d42397c56a8bff1bba1fac91e81eb054e0a9437781fb216619446298c1d16fe14041a3842d00520db2061c0c302ea338a07bc1e301a617c40f380f6831311e4493833d27a6068438781e92c1e06220d0c47910c201ec11482a283130cf44058479002a1e843108fad2c5d057636080d3015a07ac2f8805727a603dc5bf8855067618ac00a411f8e76078c35a811b20321d8c0e9862703420d8a078c73b03c61aa42c587632cca4bea073c02712aa) (ReplayFast.packedGroup 6 0x5fc07a8ad515a62a745428d1900de3f6469b8245183a22744ec802d192a39d46ae883926c500b6668876b18d6314c1a78ad5150a02e401696bb1ca901be56d8d3f1472334466d876b194e03d456a92ab069e2a143e68b4d114611bc23e847b005a3254300936d011100b60038cd10ed62b5454e95eb1ae21cbc5a6866d005a579c37488ab126e0b24b01843b104e3072036c20b258a23ac976402d800e1cbc01a86b10c5202e408e876700de135c0fe4011800e009407a802d040a595cb05805904ce1f340bf82d512b60f8c033809f04e21a944838ad5153a00449dd8d5b09fe0cdc10386b10172034412d93da8023001c56d8d3f14722b546ee8a9d15a60f8c033827100b208143b5960b051a065431784f715162a141ab806d03c20d0417f87a501aa0b64008406d800e2b546ee84f70c5e20b454e83e300ce09c404f876b051a1ac405c8b6304b6014c2c984ff0f06195416c80d512d100b60bf82af02aa001c012808707c60b544aa8067194e2d346358bff0d4a241c56a8adb15a62a746ee8d3f01163074873808100da00b4b5693ba81171dac07a833d00fa4eec27f96ad0d62053a043c2b5278a600c9a180b9103d020635280f50c5e1bb48138a8b019a017a03ec007013e0f8c35f806f905a571c01a406d800e1ac422a825b0e2100b64078034804b001c01693c5004a0814b2b960b00b257643b5806d1c1e270c4ad8a19143a071471f817f1a7e2b7c2038eef1b6609c443486a703260782036c17f00d20b52012c007005a4f14354889f0cda03d40bf82d512c625544b08025080e336c5a68c6b19a230745ff806918a60d3c0368db30f8632540b582c900de090c3b58aa915622a1409f8a1d073e04f4140827f041623e469b82f9014101be6298cdb19a21dac60e8eef10d2064c671406d98a60d3c66d8cd10ed630745a68ad515b62b4c54e8acd150a38c469f8d1921ce18f434e8eef1a6e0c1c2fa847d0cbe1f7c3e98049103a366c1274069800e1aa444f845500d2529424a87371a5253ac14b870b0442526a034c007013e0f8c354889f0976544c03c8581052e22542c7402d800e1aa444f8047005a05fc16a83f7080e0cf401b94bf03e20c5c1c5858f01722d441914047800e089c10e9391082500de003833d080e0fdc3549605083a292c313870b0b02102c0f18d2911a64bf40f8402d82fe001c3548455268602542c780150e1618643af40258d521bfc331872f05aa34a40df91bb13e1008e1ac8007800e007616a8013923e0b92004c72f0511001e0048013000e0094004800706c20f4434090db12b21ab2003c013001200745a98115000e57242be8326800f002400e801316a60edc01181eb000e513c04686c10be2015c0b282bd01d647a400a807b0c420cec8c0876900d657f2012c50b10f200c2009c0090026247c86d802507a200c2012c01321b6002400e8047005a04541ea857c8027002400e83b700d20c9c012832507a60f3c20283fd067a004c10a847910160ccc430832103d252945bd84e2802701a4012801305fa13c401b83b9024200c41d08327050e01bc036817280df29ec037880e806f001c1938009064a0f3c1fe83d3021e1012012c17f002601a41d082fd09e20c9c14384f5001200741db88a3006e045403e80810772015c0438329011601b4012408b8c5a1a543ee853d14a629ec55491030e4e1ca44a287b1048209d42e1408783d6513c36085f1057a059400a80eb0c42612443094fc8103002400e83b700fa01a401888090d960a640d281eb0282084c08c800502be27e4afc407d83d600dc0348009003a0edc00386c100fa015c15c8031057a05940c880eb1ad501f605e803080d306b400483d707aa0f4401b8bff00120f5c1ea83d100fa00de19e8009003a359c04381eb294a2dec310880b000e1b04c24876900d6234a009c4f50012007401b832709e2182c1938009003a0edc033832507a6101400982150061004e0188009003a0edc0338327064a0f4c202800700260ee417e82df0f9e1dac14380b70d9e01b455487a5086e0d24094833d0d7e100443f81ff0a660c147468e03128e08e40458a9b1b7626ac25895cb03ee204201bc0370359004e354862901ba2d8c00980d10266177c1768068806f00241db8037003a019c1eb885f00fb2554138403787ba0072009c54b0a9e5294ab240098026247c01b800880bb2204257862904a608dca4a40098026247c00481c480371f640c24009802601fc00983bd0026002486a400b8fb23532004c07d0036004c005800911021fcc3b081810c4a041c430885503d2408402e83fb26b6510c00a93d10c424074387962e80bb2204c0d81070fe602d402d8b2d01bd002603e801b0026436c48f80c5001220d404080d308ea01746568c9d18922fd460986ed068e035c0828e5f11f609cc13b928a80bb20d464f8bf700ba3052069c91f01a6334a06fc1eb0c521b2c14c91af00d60a5426f40d983d618a436582992bd246bc035873d2886262450940d3923e327c59e949f195e312c60a80c3068e1f6caf489070e36510c17989748103002400990db123e0314005880b1246020419e819e801301f400d8013123e002c0d280090185032e29e80168187334c59e8caf18963234a9f8c150d36042c48340098016069403e801b0026436c48f80c50012334c6578c4b191a)) (q (ReplayFast.packedGroup 6 0x2b5454e833d07ee317c203843f1ab6015462b8207053e08e43d785330a7a316c39c925a801b09ec003400982fe0b5400380092c16595c102800d053a57643ed80b304ce005c70789c3143a071456f8231120e078404482ee802f002400b800d0166582c03780d3065902ce0038009001a0a74aec8017040a00940d28407010a06f40f082711c1e18d41a84017832a002616a8007001225546358b4d19b6003414e8c1d0fb602d465386ed002e314c0598cb70d2e241c1ca810b10d2338c2748c94816730746298243194e18bc07a80b3192a015c11886a115aa2b4c6ee8d1919c619447c9883f09fe1e5c07d8207016e0e3c5ff40b38112338a00bc0070012255405a8ca70c5e1bb466d800d053a30743ed88a3169a03d41c4806f01a632dc64a90c92a124d5c118853d0a022b5456d8ad31c6228e469f890303f2365c7ca93bf0e4202cc00b828a816b001c4aa800d053a30745a68cdb016a314c0128cb7034a101c64a8bff02161f0a05ac0850019002616a800712aa31ac5a68cdb001a0a7460e87db0012314c0688ca7016a32dc34b8907021608ea05acc1d04860d3c3ed88a3169a12d407a81d9192a015c11886a115b62b4c7188a391a7e346469b8f9308f611f407d80b717fe02d41c740b7800e07ac1fc86b502c502d618580fd00920b4429685e50bea17ac2bc4009800e25540068cdb016a329c00480b7013e02f465b84ad192a432456082310e022b4c959852480ef0b1432e4075800e01dc03a81e908b20a8206bc007013e0f8c29285e30b521814a5286d3012e0104af940d3800e027c1f1829d101202a402980d300ee11647ce95130a3252942a4859481a7001c14e80a900a6202404f8861158211cc4278523066a165487e8440810b001c1f1809f1fa2218456085270e165fac33485e30122168c3cb94a506fa137426d81e3010902de05e80b681a3001c37f880f01a2218400897eb044a149c7038d5527e60cec17882b301a6188400a87352695034e8c087230ebd004606880cb10c2034c00385270a3e1e3400840d3800e1bfc3cb8669155a024431385a72355034600386ff03d2116407781af0cd24b5447940cb8d0e001a05ec00707c601dc0f487052a2621dca5240b7800e0a740548053101e202404f88611582213c23987010a460cd408085e30c06228205ac007013e0f8c7e886ff10c22b0429397eb0bc6186c33440a9800e0f8c40481568143072c64587f11825022e00393f710b20fd2044c80901720502037c007053a0f8c04f80671e120c247398b19024a0d9441f814110fe1e34469864b01090026003829d0e5e0f8c004809f061239cc7848b19045a22acb178ac1263201962d3865c804b001c354889f275601e45608457045a218419d856305e25104a5a88ed155a163c3308d290e561d8a00dcb75000d004604894b4801b05fc003801101ea009410296572c1601640de876b0f9a0034707895b1c7e017c1388407011e0cc400d81e080bf1a7c68d91c4801b001c0128059040a1f343b58011037a582cb2b828d01ea0f8c02f826706620bbc4838ad515b62b4c6ee8a81150a34fc20d890315160d5cafa82d5013e019400687e3103a298443d806f0e3e13dc4a588730fa616840b786e080df001c10281bd0ed657d4146881d10f61f8c1778331038a07f4044806f059d02263b595f5053209c497787d310e656ec4a595d90e362d8c0e2962f1ad5019629f8991128a440a02fc007004a016410287cd0ed600440de960b2cae03d416a840704e21a7c4838adb15a634fc48195f5032a0cb431a830d25921af4545853f00021024add95d8804b001c00880f505aa25544b08cdb169a32dc6358cd10ed61f340128c53009e2ffc203808f095a006c64a404f869e03d434f8105120e2b5456d8ad3150a34fc68c89030c72483c7c9830308fa091445b87ab01fe3f3a012c00712aa334466d87cd0ed631ac0088cb705aa03d41f1809f004a12b46538697120e2b545698a9d1bba35c49958a85151657ac28396ad009e1ba492b806500be20e4041c439126d017e07a8a8506ae37745a6805f04c210645ff4065800e1ba445581fd059200d44bd8936809f03d43e68697120e2b4c3b58a8b169a141c4b389d113162b545428357103a240c56d8d3f1b62143454e95eb15ba39c46b88ddd096a0a645ff80890106022c03290e7107210e40ed804f126e193c0a3408b8e8a1bdc02f40898a1a141c34b80f500021f7c8bd8ac7036e035402790e70055009600382d512aa334466d87cd002232dc2038bff0d3e241c56d8ad31c6228e469f890301120094671408992aa203c671406f8e361492016c0070d7a1292012c00707c63f4465b80f5013e101c6b58bff0d3e165c6cb80250d7e571a012c007080e2ffc4518cb7067a0cec60e93910152032c64a401181ea0094008817f05aa00b4102965700b2099c707876b069e022456a8f3f00dd02260038db304621a940f0808f04e101be0118e0f069e0164102876b04ce582c14680f515aa2b4c54e8a851a321f2c4e182452bb222744ec806f03c20bfc73a82d926c501be00383f70e5e579c5b18801115500b60bf8011004a03d44aa8cdb194e31ac6688c530ed60d3c0378ad51e7e00b2037c0071b6608c43528c95011e2ffa016c02312aa31ac0088c53069e334466d87cd0ed62d340128ca705aa) (ReplayFast.packedGroup 6 0x19f4059890715a6240c68c80e398960d3c0628bf7195e59ac4c1846f0e36509a00bc00301a2005c06fc0070126350206ec00707c60ec470c8691092e39f206cc0b118c50346058963a8183001c1f1809f0a4a1cd43988892817f001c39783e3013e1d940f191e9017e236ca8985a5242d02fe09b80c08167001c2038120816302c448f817e81630d6c407802b0006247c05f80b104660ebc06c40b1800e02cc42193f31ad602fc001891f10f2203c01580b101de19f4a4292830242241c4aa8ad30e1e31ac64a8c1d196e314c5ff8d19120618d44c18f55069e259438d8533047258bc46287c4816702fc001891f101e00ac06882330166036633e890715aa37744aa80a3994e5ab40518cb681a3001c05f8003123e12d4407802b01ea02c40688955080e31ac64a8c1d196e314c5ff81210f8618d41a7810500922b4c56e8d19120639c418185970be6063a068c003016202fc061c00707c63f4443c8407013e0d0ca90918129de0b0403d80910b5220aa05fc003123e203c01580bf018620b4068867d12aa33446538c95183a5ab476386ed0d422eac56a40d1800e35ac43c87ff235228bc6f593af002a54142d540c3817e000c48f880f005602cc4aa8ca7192a3074b56862f1d8e1bb43508b56817f001c05f8d6b108a03bc2db40bf800600ac03480b5800e02d405f870b27e502fe00388790d5202d49c8833b2302086c3a682930ab21a2205ac007030e21e4354874923ee198c890882b062246843e380f922c602442eb819b057d02ce43c8eec8163001c43c80931dd900ae058802b002502c616a802b800e000c3fe8629005602c448f8881095e017411b8553008623543eb82db288652541748cf30956070c6a885d0816300ac0bf40adab56001a041c09b012e1b4a03fc00704b20f94282402b8c52000c015888103d900ae0038003010201fc04780f30cde25546358cb7095a2ffc015828f19a100ae6718081194e03d443c880f0dce010c376890726ae20b4a848ad515a603540668d711516020c015408d8ffa47a49638d0905760cd419d807b002a177cc2f4081800e02340498b6280ff000c01d963a8053001c3ea808d007a0f8c706802913f2107a028c00711020f8c7248d812812073ca1b8b468077001c3fe83e3104241643d9803b0a9a01043da4009800e28bc2fe40038006004c00440038012247c0e28009000601fa005d439000d000e0058009123e000c3ed8cd28007001c001829d2c3a0022006c0070152023a005c009123e334c0038003053a002448f827b001a030c003800d001209ec0058003053a247c0628025014a241c56a8adb15ba38c4738881b18c62fdc625834f1bba03d460a8c8d193e090c376862f0ca602fc0fd8051071e0c2c06a82d10f1d0036003800904f6002c001829d123e03d40d280ad08ea241c5698d1918c62fdc6258c15195e0d3c3fb400b800e000c14e80d08007002448f83a90012000c00693c48007002448f8cd3001600240018907014a11d406c82328007001c004891f006a002c059827b1e56031407a8ad515a62a746ee80b50006037405888351356318c1a78be51882300c87380808163001c004891f1e5602cc56a8a9d01ba03d4062827b016a02940588c6301be0d3c8a181a281bf310473a8c3e8163001c39c827b0c521ac405c8d7b273202c426684cb0701037600380d1801209ec48f80d90186009e00383f903d64d6c01340b3801203d421f804f049a241c003804f087e0cf41fb827b123e3cac0628ad515b62b4c54e8d3f120602d46ad820703e208e43d68869176602ccb618d8920061c6c41a87fb2ca61a6205acc5f188e4d9464d40b3800e2ecc135404f800e0cf41fb81eb1ace0ffc58e400b8012247c0058cd2802f1aa4027400b800e002448f8f2b006a031407a800b278a005c4838693080e09ec029804f02421d74059943f069e034405a84ff277646f454d86351a321fd205ac007113e05ac22b81c905da18a405a849b28864c941bf40b5800e227c0b5845703920ba405a84de81a3001c203827b287e0d3c349889f024205ac22b81c905d2014c48f80c501ea11bc26f80b509fe229c8de40b58c52198c2cd874f1172254a059cbe70d3e316a027c007113e09ec20387391c2e0a5c22b833b23c610bc0589399024e4c945b34017800e002c9e28009123e3cac01a80c501ea2b5456d8ad3153a34fc68c8903080e09ec00b804f02a24eec27f80b30fea18d48a489aa8167001c13d84070e721aa405986890cce10344c4404f800e09ec9e2891f1e5603d4237804f018602ce39c86a920063c1c344404f800e11bc203805304f62a7448f80c501ea18a435e81c9052a16049f991e30162312c1a78a850c6a303465582431d964eea00bc00704f6101c07a8c3b180a2f9c777824310d21ebc299801708de26243dd86a928ed005e062900312a6316c38d898280170024005800d887e600a005c009001a002c483400d800e0fdc3498407087e227c0908055008e00dc39c830f2a320dfa005c0070012003419e83f7123e3cac01a80c501ea2b545698a9d1a32005c005840718960d3c7ec839d150a08e407d863503e2385c9608caa8017001c07a8009123e00d4795801715aa2a74001800d114603144a0846f080e10fc01b804f18960d3c0058cae809f30fc642804f17d5005e0038adb1a7e))) (q (q (ReplayFast.packedGroup 6 0x1cc00b8003076e023c2038d67163a11649f987010c4e149439a84b3295e35acb1d4073800e0a7419e801700060edc03e86bf00e603544aa8cdb18d632dc6688bff0c6a1a7c07e8ca70dda394c03b8c9481fb001c5ff869f19b60a7466887cd0c6a1dac5a6809f11460edc2048fd1012a1af42dd8c950a7a03f4ad994f5248a5b1c55785030e3a0d5c1aa8d7f1482207449e8a67027618542bc40fd867a21a44698d6b19c503560038073053a0cf403e80170226101c119883512aa336c6688c9501aa329a039c007053a0cf403e801700060edc07e895519b632dc6688bff0ed61f3434f8073095a329c0808c952d5a139c995813514f64efa080c955067a000c1db86bf00ef231c72a4073800e1f343b58003076e03f419e86bf013e03d437f840900e602540b08753192a14f40808a9b1abe1eac43488d30bbe175403b86688203000c1db87cd2776356c27f82070cd207c41628255112e197207ec007067a07ac58e81610e024fca00bc003002e03f407fc95515e103f600b8003011603e64aa80f08173001c045805300d21ac405c825b245a03e400285dd27e60d8c1d595f681f3001c35880b904b6022c029922d2bce34a42c794a521e6544c28a8b1881e330741ef8bfe802f000c1db8017010e038a023cc4107962fb201bc007010e0cf4354889f008e00dc0f894bf0716078c2c58094810f001c35a81eb1ace2c7404381d109664fcc313814b2315038e4aa9358810f001c4038b1c802f001c14e833d00060edc034808b00fa1afc0439343103e09344aa8cdb19a2329cb568bff192a1dac3bf8aa31bfe005c31780d58dda394a00bc0072686005c2c7808b00d202f406a86e90e021e7c76b40d5800e02f419e816101aa169432e96f326324a0c2658e1881ab586400340cd97ce0f2c61d40ab800e529436a87b521e65752039c007012a1c1c19e88170a4219a4331807306fa0de40f8858704a202442d384fc80e7001c04a87070a4219a409c85a7268613f42a487b5294a070400a405f90123dd200bc0072e821ed2001c003002e4352004c88100c246d41bb84a9074a0caa001c0172cae000c16a817f2c16002403980f9000e008c0de81e10d360a3407a80590fca241c56a8ad31bba34640558e0f069e017c80982710212101c1338331066e2a1475e86551202065cb4e40ab800e06f40f0869b00b21f944838ad31206106c56d8e3115aa377407a83e316a6576402b80ab10ca18d438f853925922a2c88b80fb018209c402482fb00010306003840703d6099c0ad80c9068102ae0038b532bb20f8c0de81e10d3601643f2890715ba39c456a8ddd0156101c37f8271068601245b380c9096e038c0a140ab837a099c06083370dd23af2039c007002e002416a817f00060204177965701e2383c047834f00e60652004c0172c1605fc16a9657000602ac70782cd019a1fcc05980e70b920d94003866f03c2039caec87f10fe602b405f80110e5e045c45590b11a9e09c44838009040e012456d85331c6228e42bc82830c220c7c10788d6819b19bc0f080bf069e228cb05828d01ea01643f2890715aa2b6c5698ddd1472106c68c87cb202608e407d80cd01aa576402b823f016e09c494280fd009203fc13383370c5e13dc54292ed1116299a07fc0f50d521a2c346871b0a66252c2bc85eb0b8503563ff91a10389033600380590cde0784336872f072e1a441af86b50a66099c1388055066e22bcaec83f7289902fe00386a10d4e099c20382708157001c33781e100d2022c1f1826700aa02acaec87f11d8e2b5456d8a9d1bba28e405f87f3145e22fa05fc66f0116015405595d900d20934138826703c2016419b88af0a6602fc1a084f701aa033205fc007017e1c4438088ab0eb24fcc19d8ea881f302cc0e240f7800e02cc3f980ad232201ec07787090cd2147c04b825f25aa38249f290f4819b0cdc0f0805911460a341388055019a02acaec92ed14ca299c48088910eaa0b6482440f180760712071c0fb03aa21dc3da4017802e258c34040c78046001c41681b52392071a057c0070d264a34057409782fa031c2d9865d2f464e540e797b0802f005c00e402b800e0fe4360832e802f001c00b802b00061fcc073809701c642c40288955183a1fc464a40e3800e000c00b80b30fe602b48c8801127e601ec07792d500a20d9204bc0070006005c01580b30fe6038c858963b00a3001c07387f30ec2014404b40eb839e1ed2073c0070fe60eea071c0070006005c3f980ad005625448c8805727e601ec077928325aa0344483895515a6346448180e30ec2025e1318097085e3722071c007002246449f987f3015a01ec07792d5250625446358c95183a314c20393910b6e07a41a78bff0cd232dc0d789650a3e18d47aa8177047214cc42d40d1800e1a4c0f280ae8023001c8c893f30fe602b403d80ef25aa0042059c7f3015a2de485085f6816322040889002802f005c05883a8802f02c41728007002e034406280b1006a00ac00181810cfa09ec05980d9120e2b545698ddd1ae234644818027193e1bb41a08937019210b41c083f901c5009e003810704f6220439c9003004e36243a38015024e156c6be87c681b3029411940b381a20314058803500561ae462b8c5918be241c3769552802f02c4c1280d1016200ac001801701b2001c13d840701be) (ReplayFast.packedGroup 6 0xedc07a891f00c23cacc01801d00b2099c0f081bd040a0cdc29e894314f62aa41678539004219ea00ec013001a031401a826912c631d46388c6f06964c8c636401b801a004c03882e28027001c00680130006006c7e6802d04f62584046401b8006004c00e801b0019007600380130072003200dc91f01ca0f246254013800e000c00e801300d6006c14e80788037000c00e801300d601e4006800300260074a8080c500d6006c02386ed0c5e247c0c0843f01b200d407e8e5300ea2faa009c00d0026013c006401b800e007401480ed0036000c62583cb17ed00a6001801d0052003403380df011d019e00e800300ce00a4047c06b00f325847964067803a0034001891f005203f4033950100f210fc625800d018a000c1e5834f17d6060c5f74079800e000c00683b71fa2025403c86a90e720a5a00ec007001a2a9c00e400d801a0b52046cbf907be305a039c6a92755019e0668002805317ec003400d82fe00340148073000500360338029001a000c1db808d26b22554035408d800e0cf43ff8113080e359c58e93f30c4e3e3cb7591e903a2149203ac3cb187d019e014800300ce01ce57889552bb20f247074067800e003400183b70ffe039c19e80670cde015418782ab0552235446b858f10f247a415d86e528cd01ae70783cb04e1019e0148003076e021a014c17f000e003400183b7013e00bc03580670fe602b4014807500f621845ce88cd0a4a220c07591e880cf01ac0068003076e00bc5a980f500ce582c65b80f1095a329c01e88a5014e1e2444180a314da240c671807304be3adc79183b080e7001c00183b7114a220c04f807301f657548bd85570b5e1c6c3074073800e229444181eb16a6027c1d88dc501d203842ab808f0f79019e006800316a601cc0334041800e00ec0468099092e1ed4a8980410a2a15345844073800e01ac0068003076e00bc5a9809f01ea00f445281eb014e08cc441895504ce06f438f807314f6440c964853301f61ef475b87c71b8a03a407081c5011f35ac2d7918116d901ce0038267007a0cdc00183b7005e06f40538835114a220c04d8b5300ae08cc04f8ddd0182195475e80c90dd21494a1b8eb729dd01ae003800d00062d4c20380f100cf255401640339ad6030a017c00700ce01a401788bf0132220c2ad8737115a3adc33a80dc805f1ffcba4833d11f900b6aec83df04e10036006817e802f09f41ed95d8801b001c0118003076e003414682052cae582c00b827107be0f2caec8e0f053a01643e6876b005a0784353802f04ce0cdc01981bd06620d7403582490e3e29ec58193fd03162a743758355042d01ae003833d0d7e027c05e81c500c721fcb464033800e0a7410281e1005e099c19e86bf013e01649a1858f032a18bc0e2887f11a620b46b590f11ca500be003833d0d7e027c04a81c510fe210c469402d801a000c00b827107be57641e58e0f067a0edc35f8e5510fe071200bc007001a582cb2b820500060edc07a801703c21f640168e0f07920d3caec829d00b21dac20380bf010e06f4198835d1db62514b63402d800e00341028003076e595c00b81e10fb2582c07a840703d6027c04580a7017e099ca2781bd06620d74124871f14f629fc0e28a9d1bba28e469f8e5903f200b4aec802f109201d4560807900d643f4bf5803305821574460806280d7001c27f851d0caa03246e28e5b2ba900ce00397eb01ad00be0f0820505fe09bc18c402d800e008c0f08205051a09b414e8059066e1dac0c58216802f001c098960b040a0a3407a808f022602a41c495d900b21dac20381eb060257a414c80a704ce06f417783310e361ba419f801714f62aa46cb80bb259256ec07d896d1b8a06e40648fe10db5005e01180f51bba2a045429257230a0d5c1aa80da801b000c03980ff00e6000c00680f8802b001c04f86bd002a4e4438584572a26526c94194a504421984aab8090802b001c8dd802d003e3df43ce93f3275a4a0a006c007013e038c039801700060edc07a8131080e07ac41a944f001a08cc00a807510c22b0403c895519b632dc64a8ca70dda00bc2ee8b9d2fd60b0401988c10aba338a019c007013e1afc46388d2805f14f43b2871b2b32293c53d84ff150200bc2f140158466028415c895519b632dc6688c95194e028c0ac8ddd0725003600380e3002e101c41a81eb00e6000c1db80f51b06003414c871b278a1ba44aa8cdb169a31ac60e8cb719a2329c3b58697067e005401985bb00d610ec21c82610e8a29ec45a80bb15360272035c6970ed603d449b882915d62b9454f89a9147a2a2c87393bb0176266a019c00703d64fcc1b180e91b8a0e1c07d82071fbe4a9c3c04015800e000c1db80150d2e101c14c80050dd207ac6c1871b0d96003404f80f5105a00cc41c883702020984a2985d314f645ec88180fb0a661644460882b21420ec200ac29903d6360ca2786bf2bfa005403595948203001c20380051731038e039800301fe01cc00183b701f2029e003809f03d6513c03b87650e0222ac9f9833b03e501de398865a80e7000c039807701c5020e19e86291caa205c35e80a701aa5bac2e2875f0106228203bc00700ee01cc14e8017011e255466d8c6b18a632dc6688c95069e060a03bc073000601dc07140fd97ea0f2c62440d5800e4fccb028aa1297e0c6c3954077800e)) (q (ReplayFast.packedGroup 6 0x1f1c96486d901f616746e78b6c800b000c00080050fe650d48c880ad005201ec00883fd00e64e441d0800b0c6a005444087611246606c27d800907de503c04680af0cd20c94b8786070e3658c200ac01102fd002e00280010fe602b49c880730022464403d8029286a002c00a801d0cd2147c04b804f1596103a00ec001000a249c059401580020014a1a881301ed00460018001000a46443f980ad00f600a4a1a80e7002201842028057013a0284068805107de13c40158073272207a419283a10cd206bc17a851f02f613ea002c003077a000c156817f0006005420284fb09e200141928001010200741f7801f0742048417a812e803f0074002801f06ca1aa40468001010235ac05a401f8d521cbc37f839723ee564c3b1401d802a0014000802d005e011c1a18067011e00740198364803b027c00086ff003a1254a5280771106155c2d6860e803b0004016802f006a024c9759375039e019200ac17f00021ffc19e8b5300e24a0446b862701a9001600183bd014e05fa000c003077a000c018892702fe000c0188003019613c400a83a10e3e000404c8405000a0ca431784fb09ea0bf441f801d003e0ee434a88cb0fba14f44d48e5115ee08e4121894b07de11bc054401f800600040658005002a20fc27883a10e3e0ca431784fb1012034c4fc805f012a0fbc14d806100f611fc04d8059076e0c9423a8832803b0304001871f0dda18bc434887110e611cc1dc869511961f7429e8a7b14fe293c5408d3f0a0246140fc8152802b000c01880c10006000404c84050196001419486ed0c5e13ec27884f505fa20fc00e806f01120fbc14d83b900ae11fc12187dd000e0c941268049078e2dc41a28a1513ce4b4402240078006030419486ed0c5e07ac35a8007002a1c6c3b190190c4e0d8a00ec003018603040008099080a032c00283290dda18bc27d84f109ea0bf4037808907de0a6c1dc805708fe090c4a28015064a0f1c5b8908b142a285c3b984f31bba10e44c740158182030c23f800d03d602dc07d811b07460a9450a8a17066a2a14271842d09e50016001803102fe000c00080cb05fa00141d08635000620fca2c83b9017a10140158085064a0d441f74005804a00060bf8003055a000c06080c301960bf416f876b09e213ec00a83290dda18bc01b84050fa2012c1d0871f16060ee40628001000a0a6c2f4838d0b1a2a6c43888731512439caf584a723090006060800309e20e8438f82fd05be1f44194862f0dda1dac27a832508ea0cfc00f8eb10a8200fc00e89a705a634fc8918000807f1204add8eeb1295007e00180c101860bf41d084f10e3e13d416f86ed067e18bc3b5887110e600742c689ab05a645b45448a9b0206143c8c290e707cd007606080030e3e1bb41ab8355000200fc964816f14f62a048c240058c5256bc002801d1f7a21fa00ec02d003a210c051401d805a07aca2781010aba0b0459b90a1003e02ac035801d012255ea025c003006e10140658015065218bc27d82fd05be1dac27884f500960fbc14d847f04862a148458a15076e0f1c1d1832501f60b9c02b80b68097000c06080c305fa0b7c20287d1065218bc376876b114600b405c808b077216fc126832500c65b7c88c8e5306ae29cc41b8a3900d900de00180c10196005419486ed05fa0b7c27884f500260cf401b83a10e3e2c0c02683b90d7e012a01bc0c10006004c194862f0dda0b7c27880370536021c026871b00c639545b195e70bc20352031c00306520ee412696ee809b000c06080c30c5e0b7c3b5829b135a2a2437684fb071a4614434887110e605b40b78e550fbe0ee402687cf237d00de0608003067a004c19482df00fa1afc0459343103e0ee41268e52802b000c27d80cb05fa0b7c3b584f1014e0c9401b83a10c6a1c7c0318405002a0fbc14d847f078e382a00ac00305fa0b7c20287d1014e014c1d083250ed600b404f8047002a0ee415c924510d2033c01840638006032c278803707421c7c31a80a705fa0b7c3b5806302ce020c090406380060cf4009809f0d7e011c0318030806f000c053832509f60bf416f876b09e201a435483ef0536023423f8037080a1f441218b71143238c469f8eef006221a46b5819307720ae4444831f119d00de0348013006d032e001812e818b000c01840c380061002060c003050d00a601480ca817f02fc3f9887905ba43f434287bc80e71aa404680728007000c06081c48007000c060963a8007248c00140c1924e000a003c1e5000d02fe41780068047008c0da40bd93ae001a05dc30f000d02a625d8006813f027c00340a7880e001a051cb99000d02869418006813b4b54003409b9f3a001a04cc29d000d02563a080068127544c00340918292001a047c091000d023644f800680f342c4003407581e6001a038c093000d01ae1c1800680cf53bc0034061a7e6001a02cd4c1000d013e9a38006808f3f4400340399542001a01ace19000d00b61f18006805303bc003402181d2001a00ec37f000d006e0118446802f08ac003401387ee001a006c3f9000d002e00386ff2af1000e006891f0006004c355800d123e000c009801700260b8c00d8003076e002a00dc0030026006c006891f002f0ea400b401b8006006c009800d123e1b2200dc01305c6001c10185fb003608cc00680c5106a0e2413681310006) (q (ReplayFast.packedGroup 5 0xc00a8009002211ac1d0800707de001419480cb0dda18bc16f871f00360ee42df9119149e29b45388535120628f4575801920e2161436d8937064a03ec216818d001a07ac00995fd1b8a101419d80c900421fa45cb807b0b76128a00dc0030062000c00080cb00220e8400a800907de21e472a840500360c9417a81728037000443c8043108a1ff452a8058802b000c0188003000a000403a800d00220e841948695077218a434981eb23aa052c16d95e90ffa002443c892714aa122c04940118006030400380050652032c3768001002219bc2df911914e22bac49b842d0026009c060800305be0044002832901961bb4000866f0b7e44645398d3d000e0ee45388aeb126e10b400984050fd21dfc3b684110f0e08440188a77138e28e45368a3d1a3219b425a800907de18bc3cd84f1002a0c941e38049115e280c29985ed0f8e151c11c8a490f961fb400d4015800219bc0098057001a57f40f580b7124e0cd426e811b0965004e00087ff00260cf458e803900aa078c05d91e911a9004600180c1000e0024002832901961bb431780010d2601d4006866f014a07ac2df80110192195c5388aeb126e10b4afe84dd163a0cd402b965b054900460f580010cde00340b281df00ae0a946b3848f010d001e06080030012001419480cb0dda18bc000882d0062247c43c84f10a36066402183b90b7e001c1d086950e3e44645278a6d0a6628f436c859d10560c443e340078182000c0618931000a00040188879105a010c2df8009123e146c27882df106e20e41f7832901961bb4317892709f60a6c0038075223245b4536876d0ede36ec4738f5c800f03040018009006200040cc8879105a249c14d84fb0086015c48f851b09e20fbc0658005016e001c08d8239054a36b43e384652a420afc31390348013030400180050652032c376800907fa004400a83b90b7e00741d08695223229c4575800f08621e4c0bf401d80120004058817e802b0024000807f095e05fa008c0090002008c0bf400980060024005c3bd09e10026060800301860014004832901961bb400883b900162bac49b8a890b7e00b41c4862f05be00044a0802f074213b45a9871f0d2a101452786db0db244643f48535031a29b453989031a7a28e496490bb0f0e06e444884a3137216f4830810c802300b400087fd007a208402087d500a5002e0018a710062030400180050652032c376862f000249fc01d80570b7e446432b869300ea03248c440098182000c0168001000a0ca406586ed0c5e20b4018802310f249fc01d84f1077216fc017809f074213b446691810e3e1a5475e8a4f14da14cc4818a3d1d6e) (ReplayFast.packedGroup 2 0xc018891f05aa03040018001000a001c3f9800907fa003444080c70ec2248c02e981b047213ec03c805b0862005c0078aeb142e002c1f783c11afa3d0c801846a801b00240bf400b8006001c0008009000a02fc0184009800600c40038001124e08f2003c003077a05fc001800b0182))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462268 : (runProg 6 (evenMask 217) (s2462268,get4 s2462268 0) p2462268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h53 h58 h64 h112 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2681,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3547,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1417,Z4032,Z1417,Z1417⟩,(R u71 Z1994 71)⟩,⟨⟨(R u7 Z287 7),Z2837,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3722,Z976,Z976⟩,⟨Z1549,Z4101,Z1549,Z1549⟩,Z2201⟩,⟨⟨Z480,(R u64 Z3059 64),Z480,Z480⟩,⟨(R u7 Z1126 7),Z3897,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1695,(R u112 Z2357 112)⟩,⟨⟨Z619,Z3333,Z619,Z619⟩,⟨(R (R Z1318 u89 89) u122 122),Z3965,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1828,(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2697,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3582,Z876,Z876⟩,⟨(R Z1450 u61 61),Z4049,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u112 Z2045 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2858,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3780,Z999,Z999⟩,⟨Z1572,Z4119,Z1572,Z1572⟩,Z2237⟩,⟨⟨Z513,(R u125 (R u121 Z3143 121) 125),Z513,Z513⟩,⟨Z1164,Z3913,Z1164,Z1164⟩,Z1730,Z2395⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1347,Z3981,Z1347,Z1347⟩,(R (R Z1875 u5 5) u53 53),Z2601⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2781,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3627,Z905,Z905⟩,⟨Z1497,Z4066,Z1497,Z1497⟩,Z2118⟩,⟨⟨(R u65 Z396 65),Z2892,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3827,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u64 Z1603 64),Z4137,(R u64 Z1603 64),(R u64 Z1603 64)⟩,(R u112 Z2262 112)⟩,⟨⟨Z550,Z3211,Z550,Z550⟩,⟨Z1212,Z3931,Z1212,Z1212⟩,Z1763,Z2419⟩,⟨⟨(R u71 Z717 71),Z3433,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1380,Z3997,Z1380,Z1380⟩,(R u6 Z1915 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2801,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z3670,Z942,Z942⟩,⟨Z1525,Z4084,Z1525,Z1525⟩,Z2161⟩,⟨⟨Z450,(R u57 Z2927 57),Z450,Z450⟩,⟨(R u70 Z1091 70),Z3866,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R Z1638 u128 128),(R Z4160 u53 53),(R Z1638 u128 128),(R Z1638 u128 128)⟩,(R Z2302 u61 61)⟩,⟨⟨Z577,(R u64 Z3275 64),Z577,Z577⟩,⟨Z1274,Z3947,Z1274,Z1274⟩,Z1796,(R u112 Z2483 112)⟩,⟨⟨(R u112 Z772 112),Z3500,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1400,Z4015,Z1400,Z1400⟩,(R u70 Z1951 70),Z2659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2685,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3564,Z847,Z847⟩,⟨Z1421,Z4036,Z1421,Z1421⟩,(R u71 Z2002 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2841,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3737,Z980,Z980⟩,⟨Z1558,Z4106,Z1558,Z1558⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z490,Z3098,Z490,Z490⟩,⟨(R u71 Z1139 71),Z3901,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1704,Z2362⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨Z1322,(R Z3969 u53 53),Z1322,Z1322⟩,Z1836,Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2730,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3595,Z884,Z884⟩,⟨(R u125 Z1458 125),Z4053,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u112 Z2054 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 Z2867 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3786,Z1003,Z1003⟩,⟨Z1579,Z4123,Z1579,Z1579⟩,(R u112 Z2250 112)⟩,⟨⟨Z522,(R u125 (R u121 Z3150 121) 125),Z522,Z522⟩,⟨Z1181,Z3917,Z1181,Z1181⟩,Z1741,Z2401⟩,⟨⟨(R u70 Z676 70),Z3390,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z3985,Z1356,Z1356⟩,Z1884,Z2613⟩⟩,⟨⟨⟨Z161,Z2785,Z161,Z161⟩,⟨Z919,Z3644,Z919,Z919⟩,⟨Z1505,Z4071,Z1505,Z1505⟩,Z2124⟩,⟨⟨Z421,Z2901,Z421,Z421⟩,⟨Z1057,Z3837,Z1057,Z1057⟩,⟨Z1615,(R Z4148 u53 53),Z1615,Z1615⟩,(R u112 Z2266 112)⟩,⟨⟨Z554,(R u64 Z3221 64),Z554,Z554⟩,⟨(R u57 Z1223 57),Z3935,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1773,Z2434⟩,⟨⟨(R u71 Z726 71),Z3441,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1384,Z4003,Z1384,Z1384⟩,(R u6 Z1923 6),Z2647⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3691,Z949,Z949⟩,⟨Z1530,Z4088,Z1530,Z1530⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z459,(R u57 Z3001 57),Z459,Z459⟩,⟨(R u70 Z1099 70),Z3875,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u1 Z1647 1),Z4164,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2329⟩,⟨⟨Z583,Z3317,Z583,Z583⟩,⟨Z1286,Z3951,Z1286,Z1286⟩,Z1808,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u112 Z781 112),Z3509,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1405,Z4019,Z1405,Z1405⟩,(R u7 Z1965 7),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3570,Z858,Z858⟩,⟨Z1426,Z4041,Z1426,Z1426⟩,Z2011⟩,⟨⟨(R u71 Z308 71),Z2846,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z3749,Z985,Z985⟩,⟨Z1563,Z4110,Z1563,Z1563⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z500,(R (R Z3102 u122 122) u123 123),Z500,Z500⟩,⟨(R u71 Z1148 71),Z3905,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1715,(R u112 Z2369 112)⟩,⟨⟨(R u6 Z647 6),Z3359,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,Z3973,Z1334,Z1334⟩,Z1846,(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2765,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3602,Z894,Z894⟩,⟨Z1485,(R Z4058 u53 53),Z1485,Z1485⟩,(R u57 Z2072 57)⟩,⟨⟨Z368,(R u64 Z2874 64),Z368,Z368⟩,⟨(R (R Z1027 u5 5) u53 53),Z3792,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1584,Z4128,Z1584,Z1584⟩,(R u112 Z2254 112)⟩,⟨⟨Z527,(R u64 Z3173 64),Z527,Z527⟩,⟨Z1194,Z3921,Z1194,Z1194⟩,Z1745,(R u112 Z2410 112)⟩,⟨⟨Z686,Z3413,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),Z3989,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1900 u69 69),Z2619⟩⟩,⟨⟨⟨Z187,Z2790,Z187,Z187⟩,⟨Z926,Z3652,Z926,Z926⟩,⟨Z1511,Z4075,Z1511,Z1511⟩,(R Z2138 u58 58)⟩,⟨⟨Z431,Z2908,Z431,Z431⟩,⟨(R u6 Z1069 6),Z3854,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1624,Z4152,Z1624,Z1624⟩,Z2273⟩,⟨⟨Z559,(R u125 Z3253 125),Z559,Z559⟩,⟨(R u57 Z1231 57),Z3939,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1778,(R u112 Z2466 112)⟩,⟨⟨(R u71 Z732 71),Z3469,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1388,Z4007,Z1388,Z1388⟩,(R u70 Z1938 70),Z2651⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2823,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z954,Z3710,Z954,Z954⟩,⟨Z1535,Z4092,Z1535,Z1535⟩,Z2181⟩,⟨⟨Z468,(R u57 Z3011 57),Z468,Z468⟩,⟨Z1105,Z3880,Z1105,Z1105⟩,(R u1 Z1658 1),Z2337⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨(R Z1293 u58 58),Z3955,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1820,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z795 1),Z3515,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1409,Z4023,Z1409,Z1409⟩,(R u7 Z1974 7),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2693,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3577,Z868,Z868⟩,⟨Z1434,Z4045,Z1434,Z1434⟩,(R u112 Z2039 112)⟩,⟨⟨(R u71 Z312 71),Z2853,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z3763,Z990,Z990⟩,⟨Z1567,Z4114,Z1567,Z1567⟩,Z2227⟩,⟨⟨Z506,(R u125 (R u121 Z3136 121) 125),Z506,Z506⟩,⟨(R u71 Z1155 71),Z3909,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1722,Z2380⟩,⟨⟨(R u6 Z653 6),Z3376,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1342,Z3977,Z1342,Z1342⟩,Z1850,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2771,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3615,Z898,Z898⟩,⟨Z1490,Z4062,Z1490,Z1490⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z379 1),Z2886,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3820,Z1035,Z1035⟩,⟨Z1595,Z4133,Z1595,Z1595⟩,Z2258⟩,⟨⟨Z534,(R u125 Z3193 125),Z534,Z534⟩,⟨Z1202,Z3927,Z1202,Z1202⟩,Z1751,(R u112 Z2414 112)⟩,⟨⟨(R u7 Z697 7),Z3424,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1376,Z3993,Z1376,Z1376⟩,(R Z1904 u69 69),Z2630⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2794,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3660,Z933,Z933⟩,⟨Z1519,Z4079,Z1519,Z1519⟩,(R Z2143 u58 58)⟩,⟨⟨Z440,(R u57 Z2920 57),Z440,Z440⟩,⟨(R u6 Z1076 6),Z3861,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1634,Z4156,Z1634,Z1634⟩,(R Z2297 u61 61)⟩,⟨⟨Z570,(R u64 Z3268 64),Z570,Z570⟩,⟨Z1269,Z3943,Z1269,Z1269⟩,Z1786,(R u112 Z2474 112)⟩,⟨⟨Z751,Z3488,Z751,Z751⟩,⟨Z1392,Z4011,Z1392,Z1392⟩,(R u70 Z1946 70),Z2655⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2833,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3716,Z972,Z972⟩,⟨Z1544,(R Z4097 u53 53),Z1544,Z1544⟩,Z2193⟩,⟨⟨Z473,(R u57 Z3015 57),Z473,Z473⟩,⟨(R u7 Z1118 7),Z3884,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),(R Z2351 u48 48)⟩,⟨⟨Z609,Z3325,Z609,Z609⟩,⟨Z1307,Z3959,Z1307,Z1307⟩,Z1824,Z2548⟩,⟨⟨(R u1 Z806 1),Z3522,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1413,Z4028,Z1413,Z1413⟩,Z1979,Z2677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2682,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3548,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1418,Z4033,Z1418,Z1418⟩,(R u71 Z1997 71)⟩,⟨⟨(R u7 Z295 7),Z2838,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z977,Z3724,Z977,Z977⟩,⟨Z1550,Z4102,Z1550,Z1550⟩,Z2203⟩,⟨⟨Z481,(R u64 Z3069 64),Z481,Z481⟩,⟨(R u7 Z1127 7),Z3898,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R u112 Z2358 112)⟩,⟨⟨(R Z627 u69 69),Z3335,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3966,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1831,(R Z2565 u58 58)⟩⟩,⟨⟨⟨Z35,Z2698,Z35,Z35⟩,⟨Z878,Z3589,Z878,Z878⟩,⟨(R Z1451 u61 61),Z4050,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u112 Z2048 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2859,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3782,Z1000,Z1000⟩,⟨Z1573,Z4120,Z1573,Z1573⟩,Z2238⟩,⟨⟨Z516,(R u125 (R u121 Z3144 121) 125),Z516,Z516⟩,⟨Z1168,Z3914,Z1168,Z1168⟩,Z1731,Z2396⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1348,Z3982,Z1348,Z1348⟩,Z1879,Z2603⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3633,Z907,Z907⟩,⟨Z1499,Z4067,Z1499,Z1499⟩,Z2119⟩,⟨⟨(R u65 Z399 65),Z2895,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3830,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u64 Z1607 64),Z4138,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2263⟩,⟨⟨Z551,(R u64 Z3216 64),Z551,Z551⟩,⟨Z1213,Z3932,Z1213,Z1213⟩,Z1768,Z2421⟩,⟨⟨(R u71 Z720 71),Z3436,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1381,Z3998,Z1381,Z1381⟩,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2802,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z945,Z3680,Z945,Z945⟩,⟨Z1526,(R Z4085 u53 53),Z1526,Z1526⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z451,(R u57 Z2928 57),Z451,Z451⟩,⟨(R u70 Z1093 70),Z3868,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1639 u128 128),(R Z4161 u53 53),(R Z1639 u128 128),(R Z1639 u128 128)⟩,(R u125 Z2305 125)⟩,⟨⟨Z578,(R u64 Z3277 64),Z578,Z578⟩,⟨Z1275,Z3948,Z1275,Z1275⟩,Z1798,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u112 Z775 112),Z3501,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1402,Z4016,Z1402,Z1402⟩,Z1952,Z2660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2686,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3566,Z849,Z849⟩,⟨Z1422,Z4037,Z1422,Z1422⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z301 71),Z2843,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3739,Z981,Z981⟩,⟨Z1559,Z4107,Z1559,Z1559⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z493,(R (R (R Z3099 u122 122) u123 123) u128 128),Z493,Z493⟩,⟨(R u71 Z1142 71),Z3902,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1705,(R u112 Z2366 112)⟩,⟨⟨(R u6 Z638 6),Z3351,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1328,(R Z3970 u53 53),Z1328,Z1328⟩,Z1837,Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2749 u113 113),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3596,Z886,Z886⟩,⟨(R Z1475 u89 89),Z4054,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z2868 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3787,Z1004,Z1004⟩,⟨Z1581,Z4125,Z1581,Z1581⟩,Z2251⟩,⟨⟨Z524,(R u125 Z3155 125),Z524,Z524⟩,⟨Z1186,Z3918,Z1186,Z1186⟩,Z1742,(R Z2406 u48 48)⟩,⟨⟨(R u70 Z677 70),Z3403,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z3986,Z1365,Z1365⟩,Z1886,Z2615⟩⟩,⟨⟨⟨Z162,Z2786,Z162,Z162⟩,⟨Z922,Z3645,Z922,Z922⟩,⟨Z1508,(R Z4072 u53 53),Z1508,Z1508⟩,Z2126⟩,⟨⟨Z424,Z2904,Z424,Z424⟩,⟨(R u6 Z1060 6),Z3839,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1616,Z4149,Z1616,Z1616⟩,(R u112 Z2267 112)⟩,⟨⟨Z555,(R Z3237 u61 61),Z555,Z555⟩,⟨(R u57 Z1225 57),Z3936,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1774,(R u112 Z2462 112)⟩,⟨⟨(R u71 Z727 71),Z3443,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1385,Z4004,Z1385,Z1385⟩,(R u6 Z1924 6),Z2648⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2811,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3696,Z950,Z950⟩,⟨Z1531,Z4089,Z1531,Z1531⟩,(R Z2169 u122 122)⟩,⟨⟨Z460,(R u57 Z3002 57),Z460,Z460⟩,⟨(R u70 Z1100 70),Z3876,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u1 Z1649 1),Z4165,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2334⟩,⟨⟨Z586,Z3318,Z586,Z586⟩,⟨Z1290,Z3952,Z1290,Z1290⟩,Z1809,(R u57 Z2490 57)⟩,⟨⟨(R u112 Z784 112),Z3510,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1406,Z4020,Z1406,Z1406⟩,(R u7 Z1968 7),Z2664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3572,Z860,Z860⟩,⟨Z1427,Z4042,Z1427,Z1427⟩,Z2017⟩,⟨⟨(R u71 Z309 71),Z2847,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3754,Z986,Z986⟩,⟨Z1564,Z4111,Z1564,Z1564⟩,Z2223⟩,⟨⟨Z501,(R (R Z3103 u123 123) u128 128),Z501,Z501⟩,⟨(R u71 Z1150 71),Z3906,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1716,(R u112 Z2371 112)⟩,⟨⟨(R u6 Z648 6),Z3372,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z3974,Z1336,Z1336⟩,Z1847,(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2766,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3609,Z895,Z895⟩,⟨Z1486,Z4059,Z1486,Z1486⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z370 1),Z2875,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z3813,Z1031,Z1031⟩,⟨Z1586,Z4129,Z1586,Z1586⟩,(R u112 Z2255 112)⟩,⟨⟨Z529,(R u64 Z3174 64),Z529,Z529⟩,⟨Z1196,Z3922,Z1196,Z1196⟩,Z1746,(R u112 Z2411 112)⟩,⟨⟨(R u7 Z691 7),Z3415,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1373 u123 123),Z3990,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1901 u69 69),Z2620⟩⟩,⟨⟨⟨Z188,Z2791,Z188,Z188⟩,⟨Z928,Z3653,Z928,Z928⟩,⟨Z1512,Z4076,Z1512,Z1512⟩,(R Z2140 u58 58)⟩,⟨⟨Z433,(R Z2909 u128 128),Z433,Z433⟩,⟨(R u6 Z1071 6),Z3858,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1625,(R Z4153 u53 53),Z1625,Z1625⟩,Z2276⟩,⟨⟨Z562,(R (R Z3262 u123 123) u128 128),Z562,Z562⟩,⟨(R u57 Z1232 57),Z3940,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1780,(R u112 Z2468 112)⟩,⟨⟨Z735,Z3470,Z735,Z735⟩,⟨Z1389,Z4008,Z1389,Z1389⟩,(R u70 Z1940 70),Z2652⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2824,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z955,Z3712,Z955,Z955⟩,⟨Z1538,Z4093,Z1538,Z1538⟩,Z2183⟩,⟨⟨Z469,(R u57 Z3012 57),Z469,Z469⟩,⟨Z1110,Z3881,Z1110,Z1110⟩,(R u1 Z1659 1),Z2339⟩,⟨⟨(R Z601 u5 5),Z3322,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z3956,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1821,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z798 1),Z3517,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1410,Z4025,Z1410,Z1410⟩,(R u7 Z1976 7),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3578,Z872,Z872⟩,⟨Z1436,Z4046,Z1436,Z1436⟩,Z2040⟩,⟨⟨(R u71 Z313 71),Z2854,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3775,Z992,Z992⟩,⟨Z1569,Z4116,Z1569,Z1569⟩,Z2231⟩,⟨⟨Z507,(R u125 (R u121 Z3137 121) 125),Z507,Z507⟩,⟨(R u71 Z1156 71),Z3910,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,Z2382⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1344,Z3978,Z1344,Z1344⟩,Z1851,Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2776 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3619,Z900,Z900⟩,⟨Z1491,Z4063,Z1491,Z1491⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z382 1),Z2888,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3823,Z1037,Z1037⟩,⟨(R u64 Z1597 64),Z4134,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2259⟩,⟨⟨Z535,(R u125 Z3194 125),Z535,Z535⟩,⟨Z1204,Z3928,Z1204,Z1204⟩,Z1752,(R u112 Z2415 112)⟩,⟨⟨(R u7 Z703 7),Z3425,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,Z3994,Z1377,Z1377⟩,Z1905,Z2639⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2796,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3661,Z935,Z935⟩,⟨Z1520,Z4080,Z1520,Z1520⟩,Z2154⟩,⟨⟨Z442,(R u57 Z2921 57),Z442,Z442⟩,⟨(R u6 Z1077 6),Z3862,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R Z1635 u128 128),Z4157,(R Z1635 u128 128),(R Z1635 u128 128)⟩,(R Z2299 u61 61)⟩,⟨⟨Z574,(R u64 Z3269 64),Z574,Z574⟩,⟨Z1270,Z3944,Z1270,Z1270⟩,Z1789,(R u112 Z2476 112)⟩,⟨⟨(R Z763 u48 48),Z3491,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1393,Z4012,Z1393,Z1393⟩,(R u70 Z1947 70),Z2656⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2834,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3718,Z973,Z973⟩,⟨Z1545,Z4098,Z1545,Z1545⟩,Z2194⟩,⟨⟨Z474,Z3052,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3885,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1679 65),(R Z2353 u48 48)⟩,⟨⟨Z612,Z3327,Z612,Z612⟩,⟨Z1309,Z3960,Z1309,Z1309⟩,Z1825,Z2557⟩,⟨⟨(R u1 Z808 1),Z3524,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1414,Z4029,Z1414,Z1414⟩,(R u71 Z1988 71),Z2678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3550,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1419,Z4034,Z1419,Z1419⟩,(R u71 Z1999 71)⟩,⟨⟨(R u7 Z296 7),Z2839,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3733,Z978,Z978⟩,⟨Z1552,Z4103,Z1552,Z1552⟩,Z2205⟩,⟨⟨Z484,(R u64 Z3071 64),Z484,Z484⟩,⟨(R u7 Z1129 7),Z3899,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1699,(R u112 Z2359 112)⟩,⟨⟨(R Z628 u69 69),Z3337,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3967,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1832,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2699,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3591,Z880,Z880⟩,⟨(R Z1453 u61 61),Z4051,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z2861 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3783,Z1001,Z1001⟩,⟨Z1576,Z4121,Z1576,Z1576⟩,Z2239⟩,⟨⟨Z519,(R u125 (R u121 Z3148 121) 125),Z519,Z519⟩,⟨Z1170,Z3915,Z1170,Z1170⟩,Z1733,Z2398⟩,⟨⟨(R u70 Z673 70),Z3386,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1353,Z3983,Z1353,Z1353⟩,Z1880,Z2604⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3641,Z913,Z913⟩,⟨Z1500,Z4068,Z1500,Z1500⟩,Z2121⟩,⟨⟨(R u65 Z405 65),Z2897,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3833,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1608,Z4139,Z1608,Z1608⟩,Z2264⟩,⟨⟨Z552,(R u64 Z3219 64),Z552,Z552⟩,⟨Z1214,Z3933,Z1214,Z1214⟩,Z1769,Z2425⟩,⟨⟨(R u71 Z721 71),Z3437,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1382,Z4001,Z1382,Z1382⟩,(R u6 Z1920 6),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2803,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3689,Z947,Z947⟩,⟨Z1528,Z4086,Z1528,Z1528⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z453,(R (R (R u57 Z2929 57) u58 58) u61 61),Z453,Z453⟩,⟨(R u70 Z1095 70),Z3873,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1640,Z4162,Z1640,Z1640⟩,(R u125 Z2318 125)⟩,⟨⟨Z579,(R u64 Z3279 64),Z579,Z579⟩,⟨Z1277,Z3949,Z1277,Z1277⟩,Z1799,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z777,Z3503,Z777,Z777⟩,⟨Z1403,Z4017,Z1403,Z1403⟩,Z1958,Z2661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2687,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3568,Z854,Z854⟩,⟨Z1423,Z4038,Z1423,Z1423⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z302 71),Z2844,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3743,Z982,Z982⟩,⟨Z1561,(R Z4108 u53 53),Z1561,Z1561⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z495,(R (R (R Z3100 u122 122) u123 123) u128 128),Z495,Z495⟩,⟨(R u71 Z1144 71),Z3903,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1707,(R u112 Z2367 112)⟩,⟨⟨(R u6 Z641 6),Z3352,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1330,Z3971,Z1330,Z1330⟩,Z1839,Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2753,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3598,Z889,Z889⟩,⟨Z1481,Z4056,Z1481,Z1481⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2869,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3789,Z1006,Z1006⟩,⟨Z1582,Z4126,Z1582,Z1582⟩,Z2252⟩,⟨⟨Z525,Z3158,Z525,Z525⟩,⟨Z1187,Z3919,Z1187,Z1187⟩,Z1743,(R Z2407 u48 48)⟩,⟨⟨(R u70 Z679 70),Z3408,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3987,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1889,Z2616⟩⟩,⟨⟨⟨Z163,Z2787,Z163,Z163⟩,⟨Z924,Z3647,Z924,Z924⟩,⟨Z1509,Z4073,Z1509,Z1509⟩,Z2132⟩,⟨⟨Z425,(R Z2906 u128 128),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3840,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1619,Z4150,Z1619,Z1619⟩,(R u112 Z2268 112)⟩,⟨⟨Z556,(R u125 Z3251 125),Z556,Z556⟩,⟨(R u57 Z1226 57),Z3937,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1775,(R u112 Z2463 112)⟩,⟨⟨(R u71 Z729 71),Z3445,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1386,(R Z4005 u53 53),Z1386,Z1386⟩,(R u6 Z1925 6),Z2649⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2812,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3707,Z951,Z951⟩,⟨Z1532,Z4090,Z1532,Z1532⟩,Z2170⟩,⟨⟨Z463,(R u57 Z3003 57),Z463,Z463⟩,⟨(R u70 Z1102 70),Z3877,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u1 Z1650 1),Z4166,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2335⟩,⟨⟨Z590,Z3319,Z590,Z590⟩,⟨(R Z1291 u58 58),Z3953,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1814,(R u57 Z2496 57)⟩,⟨⟨Z786,Z3512,Z786,Z786⟩,⟨Z1407,Z4021,Z1407,Z1407⟩,(R u7 Z1971 7),Z2665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3574,Z863,Z863⟩,⟨Z1428,(R Z4043 u53 53),Z1428,Z1428⟩,(R Z2035 u48 48)⟩,⟨⟨(R u71 Z310 71),Z2849,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z3756,Z987,Z987⟩,⟨Z1565,Z4112,Z1565,Z1565⟩,Z2225⟩,⟨⟨Z503,(R (R Z3104 u122 122) u128 128),Z503,Z503⟩,⟨(R u71 Z1152 71),Z3907,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1720,Z2372⟩,⟨⟨(R u6 Z650 6),Z3373,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z3975,Z1339,Z1339⟩,Z1848,(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨Z88,Z2768,Z88,Z88⟩,⟨Z896,Z3610,Z896,Z896⟩,⟨Z1487,Z4060,Z1487,Z1487⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z373 1),(R u64 Z2879 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3816,Z1032,Z1032⟩,⟨Z1587,Z4130,Z1587,Z1587⟩,(R u112 Z2256 112)⟩,⟨⟨Z530,Z3178,Z530,Z530⟩,⟨Z1198,Z3925,Z1198,Z1198⟩,Z1748,(R u112 Z2412 112)⟩,⟨⟨(R u7 Z694 7),Z3417,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z3991,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1902 u69 69),Z2626⟩⟩,⟨⟨⟨Z189,Z2792,Z189,Z189⟩,⟨Z929,Z3656,Z929,Z929⟩,⟨Z1513,Z4077,Z1513,Z1513⟩,(R Z2141 u58 58)⟩,⟨⟨Z434,(R Z2910 u128 128),Z434,Z434⟩,⟨(R u6 Z1073 6),Z3859,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1627,Z4154,Z1627,Z1627⟩,Z2280⟩,⟨⟨Z565,(R u64 Z3265 64),Z565,Z565⟩,⟨(R u57 Z1234 57),Z3941,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1783,(R u112 Z2470 112)⟩,⟨⟨Z739,Z3471,Z739,Z739⟩,⟨Z1390,Z4009,Z1390,Z1390⟩,(R u70 Z1941 70),Z2653⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2829 u53 53),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,Z3713,Z959,Z959⟩,⟨Z1540,Z4095,Z1540,Z1540⟩,Z2185⟩,⟨⟨Z471,(R u57 Z3013 57),Z471,Z471⟩,⟨(R u7 Z1113 7),Z3882,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,Z2346⟩,⟨⟨(R Z602 u5 5),Z3323,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z3957,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1822,Z2541⟩,⟨⟨(R u1 Z802 1),Z3519,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1411,Z4026,Z1411,Z1411⟩,(R u7 Z1977 7),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2695,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3579,Z873,Z873⟩,⟨Z1440,Z4047,Z1440,Z1440⟩,(R u112 Z2042 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2855,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z3776,Z994,Z994⟩,⟨Z1570,Z4117,Z1570,Z1570⟩,Z2232⟩,⟨⟨Z510,(R u125 (R u121 Z3138 121) 125),Z510,Z510⟩,⟨Z1158,Z3911,Z1158,Z1158⟩,Z1725,Z2393⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1345,Z3979,Z1345,Z1345⟩,Z1852,Z2597⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2777 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3620,Z902,Z902⟩,⟨Z1492,Z4064,Z1492,Z1492⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z386 1),Z2889,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3824,Z1041,Z1041⟩,⟨Z1601,(R Z4135 u53 53),Z1601,Z1601⟩,(R u112 Z2260 112)⟩,⟨⟨Z536,Z3204,Z536,Z536⟩,⟨Z1207,(R Z3929 u53 53),Z1207,Z1207⟩,Z1754,(R u112 Z2416 112)⟩,⟨⟨(R u7 Z704 7),Z3427,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,Z3995,Z1378,Z1378⟩,(R u6 Z1909 6),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2797,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3663,Z937,Z937⟩,⟨Z1522,Z4081,Z1522,Z1522⟩,Z2156⟩,⟨⟨Z443,(R u57 Z2922 57),Z443,Z443⟩,⟨(R u70 Z1086 70),Z3863,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R Z1636 u128 128),(R Z4158 u53 53),(R Z1636 u128 128),(R Z1636 u128 128)⟩,(R Z2300 u61 61)⟩,⟨⟨Z575,(R u64 Z3271 64),Z575,Z575⟩,⟨Z1271,Z3945,Z1271,Z1271⟩,Z1794,(R u112 Z2479 112)⟩,⟨⟨(R u112 Z769 112),Z3495,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1394,Z4013,Z1394,Z1394⟩,(R u70 Z1949 70),Z2657⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2835,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z974,Z3719,Z974,Z974⟩,⟨Z1546,Z4099,Z1546,Z1546⟩,Z2195⟩,⟨⟨Z477,(R u64 Z3057 64),Z477,Z477⟩,⟨(R u7 Z1122 7),Z3895,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1687 u105 105) u113 113),(R Z2355 u48 48)⟩,⟨⟨Z613,Z3328,Z613,Z613⟩,⟨Z1312,Z3961,Z1312,Z1312⟩,Z1826,Z2560⟩,⟨⟨(R u1 Z811 1),Z3545,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1415,Z4030,Z1415,Z1415⟩,(R u71 Z1991 71),Z2679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3563,Z845,Z845⟩,⟨Z1420,Z4035,Z1420,Z1420⟩,(R u71 Z2000 71)⟩,⟨⟨(R u7 Z297 7),Z2840,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3735,Z979,Z979⟩,⟨Z1553,Z4104,Z1553,Z1553⟩,Z2214⟩,⟨⟨Z486,(R Z3076 u58 58),Z486,Z486⟩,⟨(R u7 Z1130 7),Z3900,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,Z2360⟩,⟨⟨(R Z630 u69 69),Z3339,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1321 u122 122),Z3968,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1834,(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z2728 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3593,Z882,Z882⟩,⟨(R Z1454 u61 61),Z4052,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u112 Z2051 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2862,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3784,Z1002,Z1002⟩,⟨Z1578,Z4122,Z1578,Z1578⟩,Z2243⟩,⟨⟨Z521,(R u125 (R u121 Z3149 121) 125),Z521,Z521⟩,⟨Z1174,Z3916,Z1174,Z1174⟩,Z1736,Z2399⟩,⟨⟨(R u70 Z674 70),Z3388,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1354,Z3984,Z1354,Z1354⟩,Z1883,Z2607⟩⟩,⟨⟨⟨Z141,Z2784,Z141,Z141⟩,⟨Z916,Z3642,Z916,Z916⟩,⟨Z1502,Z4070,Z1502,Z1502⟩,Z2122⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2898,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z3835,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1614,Z4147,Z1614,Z1614⟩,Z2265⟩,⟨⟨Z553,(R u64 Z3220 64),Z553,Z553⟩,⟨(R u57 Z1220 57),Z3934,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1772,Z2427⟩,⟨⟨(R u71 Z723 71),Z3439,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1383,Z4002,Z1383,Z1383⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2804,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z3690,Z948,Z948⟩,⟨Z1529,Z4087,Z1529,Z1529⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z457,(R u57 Z3000 57),Z457,Z457⟩,⟨(R u70 Z1097 70),Z3874,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R u1 Z1644 1),Z4163,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2324 u105 105)⟩,⟨⟨Z580,(R u64 Z3282 64),Z580,Z580⟩,⟨Z1283,Z3950,Z1283,Z1283⟩,Z1803,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u112 Z778 112),Z3508,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1404,Z4018,Z1404,Z1404⟩,(R u7 Z1962 7),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3569,Z856,Z856⟩,⟨Z1425,Z4039,Z1425,Z1425⟩,Z2005⟩,⟨⟨(R u71 Z303 71),Z2845,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3746,Z984,Z984⟩,⟨Z1562,Z4109,Z1562,Z1562⟩,(R Z2221 u123 123)⟩,⟨⟨Z496,(R (R (R Z3101 u122 122) u123 123) u128 128),Z496,Z496⟩,⟨(R u71 Z1146 71),Z3904,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1710,(R u112 Z2368 112)⟩,⟨⟨(R u6 Z644 6),Z3353,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1332,Z3972,Z1332,Z1332⟩,Z1841,Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2764,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3599,Z892,Z892⟩,⟨Z1482,Z4057,Z1482,Z1482⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z2873 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3791,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1583,(R Z4127 u53 53),Z1583,Z1583⟩,Z2253⟩,⟨⟨Z526,(R u64 Z3172 64),Z526,Z526⟩,⟨Z1191,Z3920,Z1191,Z1191⟩,Z1744,(R u112 Z2409 112)⟩,⟨⟨Z682,Z3412,Z682,Z682⟩,⟨(R (R Z1371 u89 89) u123 123),Z3988,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1890,Z2618⟩⟩,⟨⟨⟨Z164,Z2788,Z164,Z164⟩,⟨Z925,Z3651,Z925,Z925⟩,⟨Z1510,Z4074,Z1510,Z1510⟩,Z2135⟩,⟨⟨Z427,(R Z2907 u128 128),Z427,Z427⟩,⟨(R u6 Z1067 6),Z3841,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1621,Z4151,Z1621,Z1621⟩,Z2269⟩,⟨⟨Z557,(R u125 Z3252 125),Z557,Z557⟩,⟨(R u57 Z1229 57),Z3938,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1777,(R u112 Z2465 112)⟩,⟨⟨(R u71 Z730 71),Z3446,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1387,(R Z4006 u53 53),Z1387,Z1387⟩,(R u70 Z1935 70),Z2650⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2813,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z953,Z3708,Z953,Z953⟩,⟨Z1534,Z4091,Z1534,Z1534⟩,Z2179⟩,⟨⟨Z466,(R u57 Z3010 57),Z466,Z466⟩,⟨(R u70 Z1103 70),Z3879,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u1 Z1653 1),Z4167,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2336⟩,⟨⟨Z596,Z3320,Z596,Z596⟩,⟨(R Z1292 u58 58),Z3954,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1815,(R u57 Z2497 57)⟩,⟨⟨Z792,Z3514,Z792,Z792⟩,⟨Z1408,Z4022,Z1408,Z1408⟩,(R u7 Z1973 7),Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3575,Z866,Z866⟩,⟨Z1431,Z4044,Z1431,Z1431⟩,Z2038⟩,⟨⟨(R u71 Z311 71),Z2850,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3757,Z988,Z988⟩,⟨Z1566,Z4113,Z1566,Z1566⟩,Z2226⟩,⟨⟨Z504,(R u125 (R u121 Z3132 121) 125),Z504,Z504⟩,⟨(R u71 Z1153 71),Z3908,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1721,Z2374⟩,⟨⟨(R u6 Z651 6),Z3375,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1341,Z3976,Z1341,Z1341⟩,Z1849,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2770,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3613,Z897,Z897⟩,⟨Z1488,Z4061,Z1488,Z1488⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z376 1),Z2882,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z3817,Z1034,Z1034⟩,⟨Z1589,Z4131,Z1589,Z1589⟩,Z2257⟩,⟨⟨Z533,(R (R Z3183 u58 58) u61 61),Z533,Z533⟩,⟨Z1200,Z3926,Z1200,Z1200⟩,Z1749,(R u112 Z2413 112)⟩,⟨⟨(R u7 Z695 7),Z3422,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1375,Z3992,Z1375,Z1375⟩,(R Z1903 u69 69),Z2627⟩⟩,⟨⟨⟨Z190,Z2793,Z190,Z190⟩,⟨Z931,Z3658,Z931,Z931⟩,⟨Z1518,Z4078,Z1518,Z1518⟩,(R Z2142 u58 58)⟩,⟨⟨Z437,(R Z2911 u128 128),Z437,Z437⟩,⟨(R u6 Z1074 6),Z3860,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1630,Z4155,Z1630,Z1630⟩,Z2283⟩,⟨⟨Z567,(R u64 Z3266 64),Z567,Z567⟩,⟨(R u57 Z1235 57),Z3942,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1784,(R u112 Z2472 112)⟩,⟨⟨Z745,Z3472,Z745,Z745⟩,⟨Z1391,Z4010,Z1391,Z1391⟩,(R u70 Z1944 70),Z2654⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2830 u53 53),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z967,Z3715,Z967,Z967⟩,⟨Z1541,Z4096,Z1541,Z1541⟩,Z2191⟩,⟨⟨Z472,(R u57 Z3014 57),Z472,Z472⟩,⟨(R u7 Z1116 7),Z3883,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨Z607,Z3324,Z607,Z607⟩,⟨Z1306,Z3958,Z1306,Z1306⟩,Z1823,Z2547⟩,⟨⟨(R u1 Z804 1),Z3521,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1412,(R Z4027 u53 53),Z1412,Z1412⟩,(R u7 Z1978 7),Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3581,Z875,Z875⟩,⟨Z1445,Z4048,Z1445,Z1445⟩,Z2043⟩,⟨⟨Z315,Z2856,Z315,Z315⟩,⟨Z998,Z3778,Z998,Z998⟩,⟨Z1571,(R Z4118 u53 53),Z1571,Z1571⟩,Z2233⟩,⟨⟨Z512,(R u125 (R u121 Z3142 121) 125),Z512,Z512⟩,⟨Z1163,Z3912,Z1163,Z1163⟩,Z1727,Z2394⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1346,Z3980,Z1346,Z1346⟩,Z1863,Z2598⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3621,Z903,Z903⟩,⟨Z1494,Z4065,Z1494,Z1494⟩,Z2117⟩,⟨⟨Z391,Z2891,Z391,Z391⟩,⟨Z1043,Z3825,Z1043,Z1043⟩,⟨(R u64 Z1602 64),Z4136,(R u64 Z1602 64),(R u64 Z1602 64)⟩,(R u112 Z2261 112)⟩,⟨⟨Z537,(R (R Z3210 u122 122) u128 128),Z537,Z537⟩,⟨Z1210,(R Z3930 u53 53),Z1210,Z1210⟩,Z1760,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z714 71),Z3432,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1379,Z3996,Z1379,Z1379⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2800,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z939,Z3665,Z939,Z939⟩,⟨Z1523,Z4083,Z1523,Z1523⟩,Z2158⟩,⟨⟨Z448,(R u57 Z2926 57),Z448,Z448⟩,⟨(R u70 Z1089 70),Z3864,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R Z1637 u128 128),(R Z4159 u53 53),(R Z1637 u128 128),(R Z1637 u128 128)⟩,(R Z2301 u61 61)⟩,⟨⟨Z576,(R u64 Z3273 64),Z576,Z576⟩,⟨Z1272,Z3946,Z1272,Z1272⟩,Z1795,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z771,Z3498,Z771,Z771⟩,⟨Z1395,Z4014,Z1395,Z1395⟩,(R u70 Z1950 70),Z2658⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2836,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3721,Z975,Z975⟩,⟨Z1547,Z4100,Z1547,Z1547⟩,Z2196⟩,⟨⟨Z478,(R u64 Z3058 64),Z478,Z478⟩,⟨(R u7 Z1124 7),Z3896,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,(R u112 Z2356 112)⟩,⟨⟨Z618,Z3331,Z618,Z618⟩,⟨(R (R Z1317 u89 89) u122 122),Z3962,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1827,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3546,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1416,Z4031,Z1416,Z1416⟩,(R u71 Z1993 71),Z2680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462268 ok2462268)
