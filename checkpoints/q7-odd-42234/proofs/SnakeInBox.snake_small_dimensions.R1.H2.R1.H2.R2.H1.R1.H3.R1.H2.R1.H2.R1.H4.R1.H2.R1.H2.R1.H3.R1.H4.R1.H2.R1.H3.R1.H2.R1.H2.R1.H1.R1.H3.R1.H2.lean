import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2462028 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (lf 837769598330101906) (lf 16040714439) (lf 136904835915977)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (lf 136901614280873) (lf 122609976533143) (lf 62129856946257)) (node (node (lf 1269787) (lf 16643981329) (lf 1269787) (lf 1269787)) (lf 12685090993) (lf 14832853197) (lf 136904768684216)) (node (node (lf 127005875314855) (lf 16912957564) (lf 127005875314855) (lf 127005875314855)) (lf 57729259986953) (lf 1603345245998456900) (lf 3227913))) (node (node (node (lf 1188989885655154697) (lf 3318163) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 828761849185206420) (lf 5839167571) (lf 9150634525732254580904)) (node (node (lf 117110136348821) (lf 14630821978) (lf 117110136348821) (lf 117110136348821)) (lf 1126003273486450842) (lf 66526426767385) (lf 1085498367919587504)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 15235342531) (lf 1826911) (lf 1144052860663316666)) (node (node (lf 92919941079177) (lf 136353669906516) (lf 92919941079177) (lf 92919941079177)) (lf 8560262142083443769540) (lf 13208400242012188368966) (lf 3473689))) (node (node (node (lf 1679517) (lf 3359083) (lf 1679517) (lf 1679517)) (lf 105015642742935) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 100615985488019) (lf 14362402902) (lf 100615985488019) (lf 100615985488019)) (lf 16980091061) (lf 136903762026649) (lf 137454121795762)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 125907840344261) (lf 122610245099727) (lf 1139548160517701820)) (node (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (lf 119860459299010) (lf 1071984270166769830) (lf 3375413))) (node (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (lf 66524279021593) (lf 990909030104334484) (lf 8523735119)) (node (node (lf 88520954929301) (lf 1523729) (lf 88520954929301) (lf 88520954929301)) (lf 17114325167) (lf 138003676356811) (lf 8523800663)) (node (node (lf 10805829785) (lf 117659958689846) (lf 10805829785) (lf 10805829785)) (lf 118211393167559) (lf 14832771233) (lf 140203706269886)) (node (lf 11879702701) (lf 1695823) (lf 66527500738633) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (lf 11363716799950966136852) (lf 12396576851988690042896) (lf 132506789388489)) (node (node (lf 46731190542357) (lf 3309953) (lf 46731190542357) (lf 46731190542357)) (lf 16711622809) (lf 999917878962077846) (lf 111225344864161882050265136)) (node (node (lf 120407194837147) (lf 17046683665) (lf 120407194837147) (lf 120407194837147)) (lf 855787295642878112) (lf 139103053766869) (lf 8523849851)) (node (node (lf 1035927981128999046) (lf 119860189937736) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 99135754527527676485877768) (lf 128108474425509) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3424613) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 34638441930775) (lf 14698586323) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 173731159187484) (lf 119311441764505) (lf 1085497268139327664)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 46734412161093) (lf 69825364451359) (lf 8389501021)) (node (node (lf 101716705222821) (lf 125358687682646) (lf 101716705222821) (lf 101716705222821)) (lf 8560262142083443769480) (lf 1612353545167495238) (lf 3277083))) (node (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (lf 855785096552431766) (lf 102762974726248130400632852) (lf 1135039063399366860)) (node (node (lf 6715326495144419672198) (lf 16107233392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100905971869) (lf 136903761928345) (lf 8121131061)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 8412634141899923931268) (lf 140202699612319) (lf 8523735135)) (node (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 7315497029) (lf 66527500755045) (lf 3506485))) (node (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (lf 101717107974297) (lf 47834326425623) (lf 132507192058031)) (node (node (lf 119307280507017) (lf 14227767313) (lf 119307280507017) (lf 119307280507017)) (lf 140200551866551) (lf 9224371956933029675162) (lf 7986667575)) (node (node (lf 1319069) (lf 131953610063926) (lf 1319069) (lf 1319069)) (lf 127007486173379) (lf 122060556402848) (lf 8523817073)) (node (lf 16174686383) (lf 6375989323) (lf 66528037642281) (lf 3211591)))) (node (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (lf 101716973740197) (lf 132505178595529) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 10201636888) (lf 99516071190675) (lf 99516071190675)) (lf 138001528627387) (lf 66526426882133) (lf 132507192074449)) (node (node (lf 102815008776339) (lf 100065759117336) (lf 102815008776339) (lf 102815008776339)) (lf 104465954111648) (lf 14832804045) (lf 8523833435)) (node (node (lf 1333096279248805896) (lf 136352864600136) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 128106595147973) (lf 128108474179749) (lf 3162383))) (node (node (node (lf 147339658625040) (lf 3359079) (lf 147339658625040) (lf 147339658625040)) (lf 11437512784544570728470) (lf 14430134467) (lf 7315693645)) (node (node (lf 47832447000599) (lf 1187975) (lf 47832447000599) (lf 47832447000599)) (lf 16980091067) (lf 136903762043081) (lf 1007699)) (node (node (lf 12684894365) (lf 116559507521576) (lf 12684894365) (lf 12684894365)) (lf 1459221259950293061) (lf 14967070927) (lf 114852565098911132447113276)) (node (node (lf 128104984289417) (lf 138552827412566) (lf 128104984289417) (lf 128104984289417)) (lf 6107553867) (lf 131407277777063) (lf 3408169))) (node (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (lf 31339772813337) (lf 121510599237829) (lf 1135037413527748780)) (node (node (lf 7896026205551422750854) (lf 10200743953) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 174830805049374) (lf 52232909905995) (lf 7852564565)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 1630279) (lf 14967087321) (lf 115457101795695841518534718)) (node (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (lf 15906480331) (lf 62129454243913) (lf 3424567))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 16711622839) (lf 103367511432038939215052822) (lf 140203773452463)) (node (node (lf 119307280490633) (lf 14630469649) (lf 119307280490633) (lf 119307280490633)) (lf 140200551833759) (lf 1810525) (lf 8121147449)) (node (node (lf 125906229469349) (lf 13423296584) (lf 125906229469349) (lf 125906229469349)) (lf 8486430125394151096454) (lf 15504023779) (lf 3350935)) (node (lf 16174686377) (lf 14027448523) (lf 108807751488355205487591464) (lf 3457353)))) (node (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (lf 103916265447573) (lf 16174948557) (lf 136904835670185)) (node (node (lf 117110136283283) (lf 1523845) (lf 117110136283283) (lf 117110136283283)) (lf 855787295844221082) (lf 66526426882073) (lf 132507057856689)) (node (node (lf 837756402579759250) (lf 117657945423896) (lf 837756402579759250) (lf 837756402579759250)) (lf 14161584323) (lf 16980353181) (lf 16980598971)) (node (node (lf 10920940896786848227336) (lf 119860995244116) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 128107668906183) (lf 1044961022799544484) (lf 3326223))) (node (node (node (lf 1286277) (lf 3506535) (lf 1286277) (lf 1286277)) (lf 105015777091735) (lf 1744981) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 12214919222) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021037) (lf 16711885013) (lf 2056371)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 117111747289283) (lf 17114587351) (lf 139104127525053)) (node (node (lf 8560118005452542083208) (lf 131956025983066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 120410282221763) (lf 131407143297191) (lf 3522857))) (node (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (lf 66524279136281) (lf 990910679573217476) (lf 69826572574823)) (node (node (lf 84628054252200188107210772) (lf 12080021521) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 17114325179) (lf 138003676373211) (lf 8121147495)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1468220762757857351) (lf 14967054497) (lf 140203773386943)) (node (node (lf 1071961176731410598) (lf 138555109113976) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14832738501) (lf 57731273269289) (lf 3211577))) (node (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 12416622761) (lf 122610110881943) (lf 1144046262788145326)) (node (node (lf 7969822190145161576596) (lf 15435874321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819341473) (lf 68725718556749) (lf 136904835801273)) (node (node (lf 1026919682362613892) (lf 15302344804) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 44535120453701) (lf 1876069) (lf 3514795)) (node (lf 12148170899) (lf 13893198023) (lf 128108608659625) (lf 3342667))))) (node (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 16040845519) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614280857) (lf 999917878962176198) (lf 7584211025)) (node (node (lf 155033153011739) (lf 16644186232) (lf 155033153011739) (lf 155033153011739)) (lf 12685090977) (lf 16980353243) (lf 136904768684216)) (node (node (lf 127005875364007) (lf 17047175294) (lf 127005875364007) (lf 127005875364007)) (lf 48933703852101) (lf 1603345246266892356) (lf 3293449))) (node (node (node (lf 1188989886728896521) (lf 3514795) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 846776247694688404) (lf 6107603027) (lf 9150666052578913616040)) (node (node (lf 6641530511650192507012) (lf 15301910628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1126004372998078618) (lf 14564384981) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 136349643374616) (lf 6241361941) (lf 6241361941)) (lf 14161633475) (lf 52232909938767) (lf 2072701)) (node (node (lf 128104984289447) (lf 138552693194836) (lf 128104984289447) (lf 128104984289447)) (lf 7969930299079227113608) (lf 1612353545167503463) (lf 3490073))) (node (node (node (lf 1679533) (lf 3391851) (lf 1679533) (lf 1679533)) (lf 855785096552530086) (lf 48933972254741) (lf 139104396091565)) (node (node (lf 118208171532435) (lf 14630838362) (lf 118208171532435) (lf 118208171532435)) (lf 16980091053) (lf 16711885001) (lf 8389599349)) (node (node (lf 4228112407) (lf 100067638165556) (lf 4228112407) (lf 4228112407)) (lf 125908377215173) (lf 140202699612375) (lf 1139548160517701820)) (node (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 119860593516738) (lf 1071983720075411622) (lf 3391797))) (node (node (node (lf 270353) (lf 3375481) (lf 270353) (lf 270353)) (lf 11511308765289750265880) (lf 990910679573102740) (lf 13503584177088541540430)) (node (node (lf 101715094462613) (lf 1523857) (lf 101715094462613) (lf 101715094462613)) (lf 17114325151) (lf 138003676356763) (lf 8523800631)) (node (node (lf 1319071) (lf 119858981978166) (lf 1319071) (lf 1319071)) (lf 127007486189767) (lf 14564335777) (lf 1148555359906676926)) (node (lf 132503030849709) (lf 5436465223) (lf 66527500738601) (lf 3350935)))) (node (node (node (node (lf 106662426886276) (lf 3539285) (lf 106662426886276) (lf 106662426886276)) (lf 1387172460663054356) (lf 12396716465226540220432) (lf 132506789388457)) (node (node (lf 46732801155093) (lf 1106053) (lf 46732801155093) (lf 46732801155093)) (lf 136901614182553) (lf 999917328870719638) (lf 132507192107241)) (node (node (lf 102814874558611) (lf 17046839422) (lf 102814874558611) (lf 102814874558611)) (lf 104466222612656) (lf 121510733455517) (lf 1024123)) (node (node (lf 8486322024707362447494) (lf 125357748158536) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 99135754527527676485861384) (lf 125909316706469) (lf 3260685))) (node (node (node (lf 7379454313395251101828) (lf 3457381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1396180759832100919) (lf 14295916739) (lf 7584194661)) (node (node (lf 7822230220957885309060) (lf 16912523388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12685107381) (lf 14564384969) (lf 974965)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 55531042054213) (lf 69825364418639) (lf 8389500989)) (node (node (lf 128104984289445) (lf 126458199326806) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443753096) (lf 131407277777123) (lf 3211553))) (node (node (node (lf 148439304486928) (lf 3375473) (lf 148439304486928) (lf 148439304486928)) (lf 855784546461073558) (lf 102762974708232082422267924) (lf 1135039063399366828)) (node (node (lf 7895918115861830975622) (lf 16644104312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9298010295745849426076) (lf 9150562459341049888920) (lf 8389566565)) (node (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (lf 8412670170696942895236) (lf 140202699579599) (lf 8523735103)) (node (node (lf 1062952877965025444) (lf 131956831289446) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14027432139) (lf 57731273498697) (lf 3522869))) (node (node (node (lf 1319057) (lf 3473785) (lf 1319057) (lf 1319057)) (lf 136901614297269) (lf 103367511432038939215151174) (lf 140203907735759)) (node (node (lf 88520954912905) (lf 14228267092) (lf 88520954912905) (lf 88520954912905)) (lf 140200551866543) (lf 9224371956933029609626) (lf 2039929)) (node (node (lf 1319065) (lf 136351656640566) (lf 1319065) (lf 1319065)) (lf 127008023044291) (lf 122060556337312) (lf 8389599345)) (node (lf 11879686313) (lf 6375989319) (lf 62129453998121) (lf 3342663)))) (node (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (lf 103915996995733) (lf 16174948559) (lf 136905372803273)) (node (node (lf 117108257235091) (lf 11275378728) (lf 117108257235091) (lf 117108257235091)) (lf 103916399648923) (lf 48934106603545) (lf 132507192074417)) (node (node (lf 120407194820755) (lf 12483493912) (lf 120407194820755) (lf 120407194820755)) (lf 103366442483872) (lf 16980353237) (lf 1007707)) (node (node (lf 1333122668064800809) (lf 138551887888456) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 119311039013063) (lf 130307497435301) (lf 3211535))) (node (node (node (lf 1286289) (lf 3408231) (lf 1286289) (lf 1286289)) (lf 105015777091763) (lf 14430134419) (lf 8389501005)) (node (node (lf 47832447049751) (lf 10201653272) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665325) (lf 119311441666201) (lf 1666398940256174162)) (node (node (lf 14832378013) (lf 117659019165736) (lf 14832378013) (lf 14832378013)) (lf 112713432342723) (lf 17114587355) (lf 139105067180253)) (node (node (lf 6789194545579406164104) (lf 139652339056726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1486237360290627659) (lf 128108608413863) (lf 3424553))) (node (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (lf 66524279136309) (lf 121510599237781) (lf 1957999)) (node (node (lf 1253401) (lf 10201735192) (lf 1253401) (lf 1253401)) (lf 12819325111) (lf 104576584825608357357961290) (lf 7852564533)) (node (node (lf 12819095703) (lf 131953475846196) (lf 12819095703) (lf 12819095703)) (lf 47834058006599) (lf 14967087313) (lf 140204578824415)) (node (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 62129454243881) (lf 3473719))) (node (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 101717107875993) (lf 103367511432038389123694614) (lf 1144046262788341966)) (node (node (lf 119309428007061) (lf 14630920282) (lf 119309428007061) (lf 119309428007061)) (lf 9371806279240076607646) (lf 51133398294605) (lf 8121032793)) (node (node (lf 125906229502117) (lf 14228602964) (lf 125906229502117) (lf 125906229502117)) (lf 8486466154191170060422) (lf 15369789635) (lf 3416479)) (node (lf 8855234388183685070992) (lf 14027448519) (lf 132506789404901) (lf 3490121)))) (node (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (lf 103915996881045) (lf 16174948553) (lf 9150666052579048063176)) (node (node (lf 99516339658901) (lf 13422862408) (lf 99516339658901) (lf 99516339658901)) (lf 1126004373065261234) (lf 66526426865737) (lf 132507057660081)) (node (node (lf 981871590655615122) (lf 119856968712216) (lf 981871590655615122) (lf 981871590655615122)) (lf 15235326147) (lf 139103053717709) (lf 17114816731)) (node (node (lf 10920940896786848227336) (lf 125358553464916) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 128107132035269) (lf 1062975421309026468) (lf 3375385))) (node (node (node (lf 1417349) (lf 3539303) (lf 1417349) (lf 1417349)) (lf 101717107859607) (lf 51133264076883) (lf 139104396091621)) (node (node (lf 100615985504407) (lf 1523847) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021021) (lf 14564368537) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125907840311491) (lf 14967038111) (lf 139105000063196)) (node (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120410416439491) (lf 1071984270166999238) (lf 3178801))) (node (node (node (lf 1695903) (lf 3473779) (lf 1695903) (lf 1695903)) (lf 31339638497305) (lf 8117540287063797563540) (lf 62129856897103)) (node (node (lf 84628054252196339615170568) (lf 12080783412) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819292335) (lf 121510733439131) (lf 8121147479)) (node (node (lf 1318945) (lf 12483739702) (lf 1318945) (lf 1318945)) (lf 113812943986883) (lf 14966988961) (lf 140204511707358)) (node (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 66528037642341) (lf 3178813))) (node (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 12416622745) (lf 119311441649815) (lf 1144045712428351662)) (node (node (lf 7969822186296669536392) (lf 15436226662) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308721) (lf 68725718556701) (lf 16712007896)) (node (node (lf 1026919682631049348) (lf 15436562534) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 57729259987013) (lf 13134604257418583777348) (lf 3547567)) (node (lf 12550856883) (lf 14966972619) (lf 136905372803303) (lf 3178833))))) (node (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (lf 1387141674337476628) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (lf 12416524441) (lf 999917878962176150) (lf 7584210993)) (node (node (lf 87421711769747) (lf 16912449553) (lf 87421711769747) (lf 87421711769747)) (lf 12685025441) (lf 14832853149) (lf 136904768684216)) (node (node (lf 819750800968704134) (lf 116561655005256) (lf 819750800968704134) (lf 819750800968704134)) (lf 99135754527527676485877828) (lf 130307766132963) (lf 3178765))) (node (node (node (lf 110512261243017) (lf 3375461) (lf 110512261243017) (lf 110512261243017)) (lf 846777897163456660) (lf 6107619411) (lf 7449976907)) (node (node (lf 7822122132367603810436) (lf 15436128358) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1548349) (lf 119311441764553) (lf 1085498367919390896)) (node (node (lf 6241624093) (lf 138548666662936) (lf 6241624093) (lf 6241624093)) (lf 8338874188302428700867) (lf 69825364451415) (lf 8389615725)) (node (node (lf 101716168335497) (lf 139652204838996) (lf 101716168335497) (lf 101716168335497)) (lf 8560226109437932765320) (lf 1612353544764842054) (lf 3522841))) (node (node (node (lf 918828892453732484) (lf 3457387) (lf 918828892453732484) (lf 918828892453732484)) (lf 855785096552530070) (lf 102762974726248130400632900) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (lf 16980091037) (lf 14564270233) (lf 8121131109)) (node (node (lf 10805829787) (lf 12483723316) (lf 10805829787) (lf 10805829787)) (lf 125908377247941) (lf 122610245099679) (lf 139104060407996)) (node (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 1908841) (lf 3424565))) (node (node (node (lf 401425) (lf 3408249) (lf 401425) (lf 401425)) (lf 12416639157) (lf 1761367) (lf 140203907735783)) (node (node (lf 119307280507029) (lf 13422362641) (lf 119307280507029) (lf 119307280507029)) (lf 105015911309487) (lf 9224371956933029675210) (lf 7986798679)) (node (node (lf 10805813401) (lf 125356540198966) (lf 10805813401) (lf 10805813401)) (lf 127008023060679) (lf 122060556402896) (lf 8523849849)) (node (lf 11879702697) (lf 7449747535) (lf 57731139051561) (lf 3547567)))) (node (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (lf 1387172460931489812) (lf 114912858317001) (lf 136904835899593)) (node (node (lf 46732801187861) (lf 1089553) (lf 46732801187861) (lf 46732801187861)) (lf 9150418326558640242840) (lf 1777753) (lf 132507192107217)) (node (node (lf 120407060603027) (lf 92369177608216) (lf 120407060603027) (lf 120407060603027)) (lf 104466222612640) (lf 139103053766861) (lf 8389615707)) (node (node (lf 1035927981531652230) (lf 126457259802696) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 114912455614661) (lf 130307766132933) (lf 3293453))) (node (node (node (lf 237585) (lf 3506533) (lf 237585) (lf 237585)) (lf 11437512784544570728470) (lf 14295916691) (lf 8389533805)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 12685107373) (lf 16711885015) (lf 958547)) (node (node (lf 14832345243) (lf 12483625000) (lf 14832345243) (lf 14832345243)) (lf 55531042086981) (lf 69825364418591) (lf 8389369917)) (node (node (lf 101716168319113) (lf 131955757547606) (lf 101716168319113) (lf 101716168319113)) (lf 1663051) (lf 128108608643239) (lf 3277089))) (node (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (lf 1515577) (lf 102762974726246480931749908) (lf 1080994217999302828)) (node (node (lf 7896026202252887867526) (lf 16912539772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564735) (lf 1794139) (lf 8389566549)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 8412670172895966150788) (lf 140202699579551) (lf 8523604031)) (node (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (lf 13758980293) (lf 57731273498665) (lf 3359031))) (node (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (lf 12416639145) (lf 103367511432038939215151126) (lf 140203907735727)) (node (node (lf 101715631349909) (lf 14362001425) (lf 101715631349909) (lf 101715631349909)) (lf 140200551866527) (lf 9224362949183415074970) (lf 8121147497)) (node (node (lf 99517413531813) (lf 138550679928886) (lf 99517413531813) (lf 99517413531813)) (lf 127008023109831) (lf 122060287901856) (lf 211114689265776)) (node (lf 132503030833321) (lf 7449731143) (lf 66527500509225) (lf 3375433)))) (node (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (lf 99517816152213) (lf 14027432137) (lf 136905372803241)) (node (node (lf 99516339626131) (lf 12080685108) (lf 99516339626131) (lf 99516339626131)) (lf 105015911276699) (lf 66526426882121) (lf 132507191877809)) (node (node (lf 120409073901723) (lf 109961363914776) (lf 120409073901723) (lf 120409073901723)) (lf 13356277955) (lf 14832803997) (lf 17114833147)) (node (node (lf 1333122667527872520) (lf 139651399532616) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 128107132035271) (lf 1062977070778040516) (lf 3260687))) (node (node (node (lf 1417361) (lf 3424615) (lf 1417361) (lf 1417361)) (lf 101717107957927) (lf 14698569923) (lf 68727060930661)) (node (node (lf 87421443301523) (lf 11275395112) (lf 87421443301523) (lf 87421443301523)) (lf 103916399665309) (lf 136903762043033) (lf 2056419)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 117111478853827) (lf 14967070879) (lf 139105067180221)) (node (node (lf 8560118009301034123428) (lf 125358956118106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113813212455107) (lf 131407143526599) (lf 3457321))) (node (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (lf 31339772715033) (lf 119311307415701) (lf 7584211047)) (node (node (lf 13745439023113) (lf 11274616849) (lf 13745439023113) (lf 13745439023113)) (lf 12819325103) (lf 104576584825608357357961242) (lf 7852433461)) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (lf 56630687899719) (lf 14967087265) (lf 140204578824383)) (node (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 66527500755017) (lf 3506487))) (node (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (lf 136901614297257) (lf 119311441748119) (lf 1144046262788341934)) (node (node (lf 6789122479188201341064) (lf 15301640209) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819341497) (lf 68725718605909) (lf 8120901689)) (node (node (lf 810742502202318980) (lf 14362820694) (lf 810742502202318980) (lf 810742502202318980)) (lf 8486466157489704943750) (lf 15504007363) (lf 3449251)) (node (lf 12282405043) (lf 14966989007) (lf 136904835916005) (lf 3539273)))) (node (node (node (node (lf 40134926082057) (lf 3440987) (lf 40134926082057) (lf 40134926082057)) (lf 846777897163571364) (lf 8855378520966094717072) (lf 9150666052579048063144)) (node (node (lf 117108525703317) (lf 14228168788) (lf 117108525703317) (lf 117108525703317)) (lf 9224227824150620029082) (lf 48933972287513) (lf 132506789224625)) (node (node (lf 981886983952629915) (lf 125354526933016) (lf 981886983952629915) (lf 981886983952629915)) (lf 13624729795) (lf 139103053717661) (lf 17114816699)) (node (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (lf 128107668906181) (lf 1062977070777794724) (lf 3408153))) (node (node (node (lf 1679493) (lf 3178857) (lf 1679493) (lf 1679493)) (lf 105015642841255) (lf 48933972369477) (lf 132507057823949)) (node (node (lf 118208171548823) (lf 13422878792) (lf 118208171548823) (lf 118208171548823)) (lf 12685058221) (lf 136903762026697) (lf 1859763)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 125908377182403) (lf 17114587343) (lf 139105000063164)) (node (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113263389532354) (lf 1071984270166999206) (lf 3211569))) (node (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (lf 66524279119913) (lf 990910679573217428) (lf 8523735143)) (node (node (lf 84628054252200188107210760) (lf 12214255633) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12819292319) (lf 138003542139035) (lf 8121147447)) (node (node (lf 1297054836638056464) (lf 109963377180726) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 118210990497987) (lf 14832836817) (lf 140204511707326)) (node (node (lf 167129056083984) (lf 139654889193596) (lf 167129056083984) (lf 167129056083984)) (lf 15906611405) (lf 62129454227529) (lf 3277117))) (node (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (lf 16711622837) (lf 122609976631447) (lf 1974385)) (node (node (lf 7969822190145161576584) (lf 16107044881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308705) (lf 12839492372788972978204) (lf 16712007864)) (node (node (lf 100617059377319) (lf 16107651184) (lf 100617059377319) (lf 100617059377319)) (lf 48933703852103) (lf 1603345246266916965) (lf 3383707)) (node (lf 12282388627) (lf 16040714443) (lf 132506789404873) (lf 3211601))))) (node (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (lf 1387172460931514421) (lf 1712209) (lf 136905372803301)) (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 16711622825) (lf 972895731106496662) (lf 62129722499121)) (node (node (lf 102815008792731) (lf 16912621692) (lf 102815008792731) (lf 102815008792731)) (lf 12416589985) (lf 121510733455565) (lf 2056315)) (node (node (lf 1035923583082487942) (lf 117661166649416) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 99135754527523827993837576) (lf 128108474425541) (lf 3195149))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499191) (lf 14430150867) (lf 1630370142700273738)) (node (node (lf 7822230218758660702340) (lf 16107217008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570810909) (lf 136903762043093) (lf 1085498367650955440)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 1613893) (lf 52232909938719) (lf 8389566573)) (node (node (lf 128105521160359) (lf 119861129461846) (lf 128105521160359) (lf 128105521160359)) (lf 8560262138234951729288) (lf 13208400242012188368966) (lf 3162395))) (node (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (lf 828762948696850582) (lf 102762089264516544363790356) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 15436144742) (lf 118209782210711) (lf 118209782210711)) (lf 139100905971885) (lf 16711884953) (lf 8121131093)) (node (node (lf 10805829783) (lf 109963242962996) (lf 10805829783) (lf 10805829783)) (lf 7822338331541218279556) (lf 140202699612367) (lf 2089087)) (node (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 62129454243941) (lf 3473717))) (node (node (node (lf 663569) (lf 3424633) (lf 663569) (lf 663569)) (lf 101717107974313) (lf 48934106488855) (lf 132507192058063)) (node (node (lf 101715094462601) (lf 13422960712) (lf 101715094462601) (lf 101715094462601)) (lf 105015911309471) (lf 8191345281055680184474) (lf 7986798647)) (node (node (lf 10805813401) (lf 126456051843126) (lf 10805813401) (lf 10805813401)) (lf 118211393151171) (lf 999920078052524192) (lf 8523849841)) (node (lf 132503030849705) (lf 5302214727) (lf 66528037642313) (lf 3178821)))) (node (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (lf 103916265447603) (lf 14027448521) (lf 136904835899561)) (node (node (lf 86321931657363) (lf 1187973) (lf 86321931657363) (lf 86321931657363)) (lf 105016045559963) (lf 48934106603593) (lf 132507192107185)) (node (node (lf 120409073885339) (lf 98966247473176) (lf 120409073885339) (lf 120409073885339)) (lf 104466222547104) (lf 139103053766813) (lf 1040507)) (node (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 119310502125765) (lf 130307766132901) (lf 3326221))) (node (node (node (lf 630801) (lf 3539301) (lf 630801) (lf 630801)) (lf 1396180759429439510) (lf 14698602707) (lf 8389501029)) (node (node (lf 47830836387863) (lf 1105937) (lf 47830836387863) (lf 47830836387863)) (lf 12685107357) (lf 14564384921) (lf 974931)) (node (node (lf 10805813397) (lf 109962437656616) (lf 10805813397) (lf 10805813397)) (lf 1459212463857270853) (lf 14967070935) (lf 68726792364093)) (node (node (lf 128105521160357) (lf 136353804124246) (lf 128105521160357) (lf 128105521160357)) (lf 6107537483) (lf 131407277777095) (lf 3375401))) (node (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (lf 31339772813353) (lf 102762974726248130400518164) (lf 1135039063399170220)) (node (node (lf 7896026205551489900678) (lf 17046757502) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216672799) (lf 52233044189259) (lf 8389566517)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 8412670172896167501956) (lf 9371950412022486253726) (lf 69826438225983)) (node (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 14832738507) (lf 66528037642343) (lf 3408183))) (node (node (node (lf 1712273) (lf 3539321) (lf 1712273) (lf 1712273)) (lf 12416639129) (lf 103367511405016791359471638) (lf 140203773452495)) (node (node (lf 119307817394325) (lf 14362484822) (lf 119307817394325) (lf 119307817394325)) (lf 140200551833775) (lf 9224371956382669815962) (lf 8121147481)) (node (node (lf 125905692598437) (lf 139650191573046) (lf 125905692598437) (lf 125905692598437)) (lf 7896134315035445444742) (lf 120960776274080) (lf 3219847)) (node (lf 16174686381) (lf 7449862223) (lf 108807751488355205487820872) (lf 3408201)))) (node (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (lf 103916265447589) (lf 132505178579145) (lf 132506789159081)) (node (node (lf 117108525670547) (lf 12214902838) (lf 117108525670547) (lf 117108525670547)) (lf 138001528610971) (lf 48934106505241) (lf 132507057856721)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (lf 13624713411) (lf 16980353229) (lf 16980599003)) (node (node (lf 1333122668064743432) (lf 117661971955796) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 114912455614601) (lf 1062977070778040484) (lf 3293455))) (node (node (node (lf 1679505) (lf 3457383) (lf 1679505) (lf 1679505)) (lf 105015777091751) (lf 14698569875) (lf 62129722662989)) (node (node (lf 100615582834835) (lf 12080701492) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021045) (lf 14564368585) (lf 2056403)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 125907571876035) (lf 14967038159) (lf 139105067049149)) (node (node (lf 8560081976655523119240) (lf 126458467762266) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 120410416455883) (lf 127008828350631) (lf 3506473))) (node (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (lf 66524279136297) (lf 121510330671253) (lf 8523751535)) (node (node (lf 48929945329673) (lf 11275477032) (lf 48929945329673) (lf 48929945329673)) (lf 12819325087) (lf 122610379350227) (lf 8523817079)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 56630687948871) (lf 14967054545) (lf 140204578693311)) (node (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 66527500754985) (lf 3522871))) (node (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (lf 136901614297241) (lf 122610110881991) (lf 1080995317645164718)) (node (node (lf 7969714099905612644488) (lf 15302008932) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341489) (lf 51133398294557) (lf 113643491687329514818043960)) (node (node (lf 1026915284316102788) (lf 14631256154) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1646665) (lf 126459139875010) (lf 3482023)) (node (lf 12550840499) (lf 16040730831) (lf 128108608659657) (lf 3162443)))) (node (node (node (node (lf 1188972293469110281) (lf 3342685) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 846777897163571348) (lf 1728595) (lf 8855486620552901755048)) (node (node (lf 117110136316053) (lf 14362386518) (lf 117110136316053) (lf 117110136316053)) (lf 1126004373065261210) (lf 66526426865689) (lf 1085498367919587536)) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (lf 14161600707) (lf 9298154428528259072156) (lf 16846119099)) (node (node (lf 101716168335525) (lf 131955623329876) (lf 101716168335525) (lf 101716168335525)) (lf 128107668971721) (lf 1892455) (lf 3424537))) (node (node (node (lf 1417373) (lf 3309929) (lf 1417373) (lf 1417373)) (lf 105015642841239) (lf 48933972369429) (lf 132507057823917)) (node (node (lf 118209782161559) (lf 14228185172) (lf 118209782161559) (lf 118209782161559)) (lf 12685058205) (lf 119311307448473) (lf 1728691)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 117111747322053) (lf 17114587295) (lf 139104999932092)) (node (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 119860593524939) (lf 1044962122311188646) (lf 3326257))) (node (node (node (lf 927837191354318982) (lf 3539315) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279119897) (lf 972894631594852500) (lf 7449927759)) (node (node (lf 84628054252200188107194376) (lf 12215001142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 17114325175) (lf 122610245066907) (lf 8523800679)) (node (node (lf 10805829785) (lf 116560447045686) (lf 10805829785) (lf 10805829785)) (lf 127007083520195) (lf 14832836769) (lf 140204511576254)) (node (lf 167133284016144) (lf 8707854109071898132676) (lf 62129454227497) (lf 3309885))) (node (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (lf 101716973658265) (lf 118211661586583) (lf 7584211053)) (node (node (lf 7969822190145161560200) (lf 16107315312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819243169) (lf 14832853205) (lf 16711876792)) (node (node (lf 127005338443943) (lf 16644522104) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453641) (lf 1603340847951945796) (lf 3211529)) (node (lf 12550824083) (lf 14966972615) (lf 132506789404841) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2462028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c106824d179b0a941894b2188322c8203dc07b01912f2e1368bc9830206ea553c2c5154d2f1e1eb83d30b292f1621784270a3d2f0e1368242977b2ef45e0c5170c8a1cea5decad117792efe0b485190ad12ef639d873d0a322a9a5ddc75b0ebe0b8c5194b6186da2d825dcc3dd008a14643284bb787b20d1a5dac43106d62ecc2dd848b0cd2199c063805e97670dac2dd85bf0cd206125d8c4ad13512ebe26184ad130d2eb61ec834c971b2e345d6892f0bbe262a5d6c5eb0bba24da5d5c6690d4d2ea6035806f11de12b42b64ba7974e19ac332805f116a230446384b10bb222f25d3c8d711de12c447385eb0bb223fc5d2c66511f52e8e00b801b091623025d0c035006e01bc32886a8973f26542f289c8971b2e344e14b97972619143238b96973b17140088013113617642f288a511462e6e2b8859897332e4c3218641172f282c0228b95858a1cfa5c9c73b0e7a0b0c5054b9184b62e3e00e80de971b263c2f2893a97172e2c4c685e512712e2e2e585cd125d0e4e242839309152e260a38153061d282e2878a0a970f0ff41f886a6970b0b845c1c66d0ec12e0616f8b7f8e2a1d7a5bec28502d603f25bdc4c50ad92de6160821e96ef0d8c2dd4abf89522afa5bac5370ac92dce3348a3696e317f42de4b6f813e12ec07c4af782660f7457b4b6d83e20c2a5b5c3370b312da635481d10d3d2d9e0f581bc96cb1afc12247f190a61fc25b1c53706c212225b0c6670b752d7e549886496bb1de44364b5b838a01125acc2830dfd2d5e14186fc94df29bc2d04b559526111a5a9c8250cb21df443f875096a31df441885a4969f22044124b4d90d220425a5ca31032d2d26508846a968f22044064b45949620923f0c795108e1f825a1c4070ad52d060b8860b0b2d2cfe1aa85a0967b107c2454b3b84f22b9a557c279155d2ce60fb82ab04391e6613c81f106111dc602587710f312cde41888810fd92cd64058b338f96081257ec42f15f92cc618a8370965f09ac3804b2d822e0a8a595c63d008921be160873e8f7321bc0cb877b8ef61ee23d9c8690f652ca651885a4964f2a745234b2586861652591c6410d512c8631e86a8963f18ec39e4b1d8c822bda58dc2df156929be5378838963319642d04b1786aa1692571c2d315c52c560c085bc96271604588caf90f612c3e20086a6961b152c585c66f0eb52c261b285ba95531d74554875e960f074c02f4b058bf61bea581c26b0dfd1f6e3ed82a8960309f437f4aff90ee1f0a57ec52f09092bee3f78af990ee209a57bc64300892bd650287ae95e721b43d1c8230f452bc630986fa95df19742d44aed867e11623d3c8710f4d113e30c8a90888f111c356844e95d707ec158829c95d30b04132830c95cf07c41884ae5856e0a72571c1fb04892b8650f85a495bf116435b873a95bb10842254adb83ea09ac1224ad98f8e2b5e0cb87b58eee1ed256ac6b30f82220442a4ad386721162568c64700892b3e3018acd850e1bf2565c1f1061d2b26332875c958f146c39d487590ee21d2562c4ad0df52b0e25386fe958312b429c856d090a122421883f30df60e541b84abf884e121a55ec4b10df52aee50287c095731c7416c89f8956f1dcc4194ab583ea09941224ab3884e128c558c53909092abe0f88312955b10a427f84e88f971dec3e54aab850e07c40dd4aa98a9a19b402f4aa785860112552c865154721dc3e1820a954307d41338246953f1de44044a9d88962a6e4158853100d2a661058a9790122a5641187c8952721dc4014a9185021c02547ca170f8d2a3638a873c9517220443f4a898b422a1e5258862950b289437b4a8390d2213a540c543091529fe3f8885310d529f60fe800a94f709c437e4a7984ca091a53bc36514bd29d63048343075529ce2fa86fa94e321ac37b4a6f870e1fce3bc87f294db12f437d4a6b86ae11ac1f785a094d32044434888494cf09f437e4a6586ca16fa531c6c70ded148e37284250a460d5c2354a6184ca296252fc427094a121a52ec6650d4d296e25585390ad92966160831294af07d4135824694ab0b0439e4a5386ca180425885bf0d76121a528c6c90ded293e127820b0b4a29363e08a4b910220c2524c3d90089291e368832b0b01291626386fe9487026422e4a41868a115411182bf057a011251fc71308461aca516c3cf145928f621384a709090cc61e283b306621fdc43887e6947716642cb83db0c7e011251cc5990b2e0f6c1a34a33880228ca51bc66700bd28d63178626908322044204a3383ae017a518c831145f22043d74a2d87a21cea515c2ed05d6017a514c5cf0b45289e335875a944b209c43b8864944708ac2d18a218fa6287e4298836943b02142244a1b810a082a50cc11709d1285e3bb882a942b02c41164a1388da1124508c80d0efa2002507c59b0b2a183c0ba4a0d886e10d40054a0b8a1a01123c9c4b3090d1e1e3c9876f80621dbc3c34a098caa168a503c8650ee61f0c4fb4a0591021f32501c86314031df441885a293ff176c2be49fd8efa0d544fdc8310b4127e60fb82ab053927de364820693eb1af44f249f386ca120a4f8c6e50b4127be1dd832493db21544f5c88110c527a61a885a493cf02fc24349e5830216fa4f1c9510b9e254a4f0c99d0b9e267a4efc9df138a27342e389d293bf277c4e085cf1385277e2e485db1395) (ReplayFast.packedGroup 6 0x14840358069190a234c63c89030d8e1b6c2488c89010a321c10ccc630432200407e877d015a31f2644c06b00d2013445880f701fe08e403e80d0990f00cc44780770151321663d8c791205320e4008c818dd202c463fc77d18fb20342364c7b89260a9436386db05be0b0446f88db04b202c4045846d18df31bc1044c7985ea1bfa63bc48d00de01ac261856b11ce13c4636c32b088931a6485870f0dc2130c25c88e711d61084628cc4b148d3106370846d0ea202b405882cd15b6237a61fc2a5040d30de61f8c3712161b842328579091a01bc0358051009a00dc01a84c30972239c47584210656291c412882b0efa1ddc418880718a2111432684f10e7631042b54c3f986e242c483862f0afa20943be8831187e1d9c47f4c37986e130c4734c37986e241c317857d10561ddc403848d00de01ac25c88eb08420cac22284f109ea23cc626c5330ad530fe3098c4d11cd30de61b857d0c5623fc30988e7148e31a261bc48d104a1df463b8c370c2617ec47388fb187e107c210842511d631b44794c7790561ddc40387150af2123401b80350c9a1cec27884c30972239c475832b18eb10842224c29898630a2639c6530b4131c6036806904ea2f22637cb470f81300e21b81188eeb1084037806910fe22143be8775100220446014c29891a30a44734c6d8e36130446988e70f8615e4246804d006e00d4019888f18da194428484610e7e0d2418b831b001213b43608293023131b6037806d0d521a9430a85fb0ca6235c47d801d06aa1684418877d0fda20941c3857d064e18bc2308509120d31ae2468c29985231a625c88ea98cf15f4625cbf7104930fe1aa8c37101a20c42358c4d0b42148438a8bf18ca61d6a3e1c48d010a1f0c46984bb11d61b445f884b5099223bc4738c2988420cac22588070eee20ac2c18c29148d2fc63e188d3097623ac3688085091a240c25784c511de239c21085e106562c9a413cbe106211f0e042848d0f862fc461f88271896240a632c2810df9318e2108448989b00dc01a85790ca201bc0368ba10d4a30dc2fd865317df2cfc47d4827920e1b2c01b80350af21944037806d00d61d943b58bef121623fc2be83130d4a209c12686650ee623ec4328c1e987f034c3e18c4d0e2a00cc4478c3f0e7d27b635989ed183d31365f887c301a63132628c5c50bf6314447d4c619536111a626cc4d11e6317e38b8c5d8a061cfa626c06f00d6014402684cd189a114c251854f0ad53136266890b010a312c48186d70d8a15e4246806f00d601a4028804d006e00cc44788eb014a108c0048c4d069a239c25588ef0a9e14942b584f108922004403877d0eee2034415846b0afa0d4462dc5c50749312e25684b9189623ba4ffc6c513fd30fe22980ab014a07e403982a111c530ce1de84ee98631c644714bf18f8618a431789070c5623fc54680d300de01b4028804f0066223c5f886a50e7a1d1433d86b708a617f42fd85af014a132c2a8807109151f0e61f862f120e30c461f862f120e18a461989030d8a0a940698085091a00cc44788db0156097c22982050f861dcc4328c290dee1b5c4858c558e2a1cea614c62b11fe17146144c3f9866240c36282a501a60214019888f187e236c055825f040a1f1c3bb882b0afa178425b88e6987f1b14152821b043231542be88290eea21e41608c3f120e13c462cc70b0e61315603680690b8a178c0de88d6989b1b14604832b153930ce61984ad11dd30ce069857900de01b4019888f189a3154314862b11fe1aa461985fb08a61cdc05580a50426002403b8c578aee1b0262ac0850972312e62586d111d5314e61888da98a30d54627c65d0b41313604289070d9618bc625c48d098612e447388eb08420cac54e858298931c743ae4c478bc6235a622c5390eb5310e132831298831c5c2a74c3f8af201bc036806b006e00d448386510eca1dac48588ff0ad60c443ac86a4987b18c4196857a9877037461cc7cd11021e6a5f8c06f00da18a43158bf0986f1b84372890b11f630d62fd8a5c986701bc0368051009e1cec35486a50e2a17ec33d4c31856e238a617c2e911c530b638b873a95072a0c3cf4c2b8e320a6a614c06f00da18a43544c278d8a18ac2ed857a8f0f1e1c0254c25816208ba4fdc8810dca27ea611c06d00d6094c5f94add81162b72610c83701621ddc3e9822e983f1b6437b4c1d8dee218c3be8831183719742d14a5d80de01b452e4c198cca1a9260bc2b111c5281e50386f68f0b1e140184c158a4215aa609c5210ea13046045820a981f0b641874c0d8842022c2244c0b8c0a098446b4c098bc2301e195857a980b2a742bd4c0388d6112c1a88327074930064328bff8ee6209c2be4bfd86aa11aa5fdc62f0af92fe64318bf78efa2fd642a86b297cf01b403586f70eca093412c8be697e72f9446f4beb97d621b25f8c6a911fd2fbe2e2806d11ee2e845f6c5db11fd2fae54f844897d31d944854be791be242c5f2c2df06212f8e036806b0e621d94152890b061e2f8616c88e297bf1c2c036806b0c5e0cac2bd8827105220ac3b987750eee219443c88070e62111415286af0dee09341894bdd865615ec5edca9b08892f5e3558bd717b32a3c2be4bd78d56022c12d820a8fef21c43fb4bd5862e0f341a64bd3885213a2563cbd1154e19045634bd18e7e1cf428e8b1c979f)) (q (ReplayFast.packedGroup 6 0x23ac21186c70dae2fe427888eb193a242c10c852f11e6108c3888ca711b614842a88c9f11be094c65788d30dae1b1c623849b11ce32c43b488ff1966182447b86b310aa1df43e088250416110c2c04cb380de01b40348051009e0ea435383650cf532c603780690b8a0ea41b2848111f62df42eb88d6988f1b5c037806d00d61bdc2e2876911fe1aa439c863b062623dc1428c46995f1b5c363849f011632b62248cab97ee200264fc6d70d8e13c4037806d00d6327c65588d3093e022c5f584490b8a20043be887f0ed223fc35486a70e72194c18782cd0ea132ae0358069195302fc13780fc97d71b1c24f808b17d61bda64fc06b00d2093412f8c9e994f086429788f311d63274618890b0dae1b1c036806b19421da447f82c1155e1cf418988d70c7609ec47b88d30bc6127c37b8ca590c6328e3be8855147d3286036806b049a296264fc8d3017e03f2530c06d00d6298264ec219006e00cc297851e99371d944814c99849a308a64bc8f7191a23ea64ac035111e05d2649c81510461f52413c06d00d6209a647c80f10ee215a61bc5c5186d3236372842106aa0cac2358a11088930a62e285cd0dfa235c14582811852234c645c08b11b53226458888f0aea002a10cc551043131e60fa8c0b8ae21b023bcc6a70d52199431d88fb0b9223da10cc8eb11de302c48184910db61b1c10c852109e201b40358037006631e44698c7d191214cc5f9851f0dee322c46d808b046e318c058880911be1de416f87c9061e0a941044c8b8b8a01bc036806b05820c4c18782790eb2235c3538c8c99130144026890b0a9e140c643c765120d31f624886c7084201b4035886310ca1df43b9880d100616ac63188df0116236c132831105a6238a5f9c06d00d6093412c8bf298f3124436d86c7084201bc035806901fa03dc13d8285049a021446d88d718c62004401877d0ee62034432846b14a20d442e285ed18f9302e37f821911de23ac29084f100d601a4019888f049a09f446d8c0b11a603dc13b80850152237c00486e90df623ac36a88ef00de01a402888b1006e223c617834d04161f243bc880918c6123c473860106ea0e8a617c4210c1a17d447388fb091e0d545a4cb4918c5302e13e88db0daa1084249808b18c620043be880d0b562d7613888de94270c9c2c045ab8dd23222239c3510745086605688eb11de108429084f100de01ac0348a1311b61b5410c89030db612442368237101a0214045877d11a6200443180ff088a09341938a510b8a0eac47385ed050a235a10cc8eb09e2148450988db0daa02b410c88ef084201344588037006611cc46980cf0196124c04581fd18c620043be880d08da1b84372890b11f614cc28f87150df61b0437f85ab04721d72239c06b00d200cc4478473016e09dc05480fe88e702b447588ef084201bc0358069009a22c401b888f11be0344374800900e203fc126822f0faa1de440a846d08e6123c1a888e7075218341a683a2942701ac034804d1162284c5ae89031606033c14180fe96bb02b4477842100de01ac034804d11621b1c36d849108da20343be880110c611141938b5d019e03fc126827f18f12d7619388ef09221b6c3638b5d03f2002405b88d3190e302c473832b11ee08840b888d704c230ba605c8ef0db601bc034805111620eac1d185c506ea302c37b4c8780de01a4126826718f31bdc46b85c50bda0eac4734b5d80d601a402688b10196034413480fe942702b4477804d1162021403880d11606240c248823788421b1c36d8a12843323ac47784210a4213c4037806b00d2014402688b1006e00cc44786b709ae147c2a785511916086439e8c79046e02b403e80d116ba002c18f83190746239c2478c8716b209a448180ff0db602145094c8791d6123c210806b00d2236c64380ff049a09cc13b88d7120617b436d8a5108da32165a38862846f1adc39e8c7911d601ac03482370922124c48188d301ee2d646434c798d7e23ac019888f0d8e1b54368890311b623dc37d8b590b1e088c03b80a4846f23ac63c824d00de01ac03488b1111e08dc46980f7010a01dc6438c6300162d6413f8c8f10060c7c18c890311ae1dcc1d1886511ce30be2f686f6846f23ac35f8c790d6e1cf46178c63010a022c46d8223190a323c12686b70e7a14841668759046e203440a877d0ef2218c3ea8c93142a237a649c24d006a223c58182671206235c0bb86f70bd218ec47f4c2f8d7e31e435b8c2f190b0a744714c2f90021df440685210eb208dc3748c2f11bd08de35d88eb084201bc0348037111e11b423580b106a2237c11b85c311f60d5447383a30752163418c834c98f301b403583128433135c01b80330aa2147c02680510a9e23ac477852109e201b4035873918f208644698c850621324636a8c0c990b0a946428c52991f1b6c374890304d6237a646c5e911fd321624986d50116318c54b8c8499170134019808102353226058846c990b09341044c7d8752239a5aec04d116201f406542198d7623ac477842100de01ac034804d116200d4447821911b6321c07b80ff015a01f4068824d001609cc13b831f063205d448183a30b361b6c24888e711ee11b42f0881516ba294210cc8ef00d601a402688b116b2240c36386db0922086407b80ff00fa09a40684219884201ac0348085043131e647588ef0842) (ReplayFast.packedGroup 6 0x1c543ad485190a6214243fc63b00de01b430386a890af109c241423791e608640198037091a08dc4778ba9094612ac257890311d6147c42b84f1094623ac25588e7095e234c67c8219084631ec43f88f714b233bc6144c7d803a066a618c57102e217e42cc4a95889220264048a95041130a6211804f00a2242c33c86d718f601bc036863b0d521cf42e28beb18a52966037806d009e014438a87330cf219ec2f986a890af30c448188e714b208643ad885694b317142f38cbb11fd215e4698423120633e463d821914b21bdc432887710ae242c388821914b233e43594a598dae1d6c485487f891a178419584451006201c43b885310ca20ac60f86f711f61b5c4858715174a1d6a11bc48d11e60864019803709e2109411b89030972131c26188eb0a3e234c4738a5911ee1b4419584451002201c4408853101a20c443f882b1852242c3888525191a23ec6208cb911fe31ae2ee8c689883123436886531882236c0458c6a98531b4438a875b0ca62e9447d86e506aa30a42d04ba58cca23fc2ee8cce94b308dc4818037006612e428f88eb174a1b5452c4ba5846e240c01b80330972147c26388d311d623cc212848d09e22e944858525185e296652c88da988f33a440a4c2f8dc2022c6318c2f1002220440685ab14f6237a5d2c2371206131c4698037006612e428f88eb091a086427887150ebe0b3441388df14b2236c128881094b301b4035827d14b1204605886e90116318c1168a05100108de4798219006600dc11b8525121620445d2851e984718243544bef849a308c65088da97c321dc42b8a3e974b1c54677481191e608dc292890b19f2123410c806f00da12dc28988e7120e34043b588ff102229862e28ba490231b6c37b886b10a620dc5f087610ca619945f7477586aa11ba11bc8f3084a08dc4858711191633e436d848d09e21da43b288ff120e144c4758c47098a234c3ba85c518fa1bda3bac06f00da01ac3548cbb0e72194c18782cd0ea222143ba88690116204446d85ab14c2237a623c8eb0db61bac232848d09e2239c2658c4710ca218c43b888110062034222846b064e0cac1aa88f711f615c431d8c978be61652645c237121633e4246806f00da01ac278824d190e144c4758c7b11a61314473876911fe0c4c39c82c10d52236c12e88d70c1617fc64b4c7b84b2097c46f8a6111b508de479842500de01b401980371a0633ec2e28237120e147c3b584b711fe239c5d2c6a70baa2e9211bc5c5091a0864036806b00d213c4289871514ba1de447588e711fe13142e785e911a623ec46b8bcb0ebe237c63d80b1062608dc13c8c8a9a07093461188db1942340601980370a3e12ec5f988d299f733e436d88f3084a123410c8033006e1bdc4318881101a11ac67d89070a3e1dac25b84bb11fe239c46983550b5623ec46f8cff8cca33f616f876099f7123436d8cf90dee219443b88570a2628fc4754cf98d861b1c483851311d533de372835519eb11ac679c81319e3214c41b85a099df2f843af477980de01b42e2877899db32c41164ceb809a22c411f807a94bb17142ea85e711f6297447f4ce990461f541164cdf884e27ca66bc009022e30ca667c62b0af92f8e056822c965307ec17488558e3a0a6a3e6c4250b551df63be87cd045d209e036806b05be09c4188421999ae241c6678b2911de0864278885512061dac47f84ff11e61c344138be30efa337a673c71d03f60a8a66fc70d084a1b0c36d8bf497c7093436186db00de01b4431887317c618a435485c50dee125431788e70c1223da42ac21910aa2d7625c86fe90ab335c483821909722ca447788550dd22d7242ac2190df62ca4477852109fe23cc42a8b5c969f1dcc41948558e1a10942e2824d050e2c0414488d711b6234c36780b110aa23fc66f88e70c1a23dc31a822f169e318266fc0b1084a125c2368cdd901e1dce3b98a2f90ae1aca42ac5c50c26239c00e86b3032e28bc42a4ccf96520864028804d09fe153a594c219084e14e44858cd7120e337c66e87650ece240c47f84b90df618542fd86130dfe171430388d711f6239c126828911a6333c00e8487032e0d445944ce58ca618a4352487d90fa338e3e5820699c3027c07f4cdd8a72242c66b89071936337410c4cdf8a72242c10c86d70dc6240c46f8cdd894e336e13886fe99b31dec0cd4cd78a26086266ac06d00d62f92669c6550b413346166822a999f01344588037111e032400480710692117a666c1fb0535332e15286290e7931ce1a88c729993021465f4cc78132088a662c1f70535330e05f8abe9983046c1514cbf864e117a630c6d30af91dde41b87770fa608aa5a7cb4f0f99086610c853918c132f625a8b58997701bc03686a6997301bc03685fb0d4d32de314857a9967111464eca4b10013186485821911d613c42a8852f11e6108c3888c9d12061bfc37d8c6111f62c0446d8cb311f623dc36a86df0b8a32dc47f861318a2239a65bc8fb0daa1b7c2e28659196b1acc2d18ab7956e215a659c5c50c1a181c47388ff0cb21b5436f84230512234c045849d0892280650088009963221443487d0995f1ec40cb4ca7910a20d6434883498c31bec2e286ff0c0217ec2fa88e711fe23dc3158c60993f1b441038a8f148d3186195827d0512236c469808b093a31842bf4c9d9216086429788f30e22))) (q (q (ReplayFast.packedGroup 6 0x131407e4d65804a2df20d1c26d1aca26840d18d73933e35c630a86fc9adf183c37e41a384da35944d086fd11d622fc1368ae303f6090c0be8d69134a068c18582b11adb1d9c4d14d6b8c3212c43814d6584da07ec121817d15c622fc4758d65134a35a638e875d0ebe100c0aa805e9acf10944cc4d6584da35826b1c41b0d4d35863b48765133e268c0f882b10615357e32586a89abb1b14364899b1292356e0b88b3896570d042ca464b8c7e2caa324c6490086192a3a0c8eb113a33ec3a04d138dbe344a6acc1810485355e6ab86e30dd226ca6abc9610dc225ba6aac95b0dd225d26a9c6db0dba25826a8c9d10dc226aa6a6c041007e19326a5c4290a121cfc5e98d4789ca07240958a2d008934de058849708dd34d61b783f308021a8a699c51d0a36011267dc5170a32011265dc221043a04d40524aa985ba02ec1224a398e361c7c4c14a2b937e1c744bb48c7947220ae009859888ef1c5469a8d3f08ee20ac5158aa9002e006444588b714ae0b045468bd10c5218ec45f88c50da2231a5efc715174b14e43af4ab78c2a3192554cd4b1a6a1c545548715156e19b46224ac18da234da55bcd351a9611dc560805e94471b9c5114a3f956e28fa5d1c6e70eee1682515cd4b1a6a1c542328543085e1d7c52c8ba30cda017c0a7815309d213bc245850d17bd20ae23b8d4b1a7e34d438a8465040620ac2a1842f0ebe29645d18a2b0cda017c1788153197520ae23b882b174a23145d3c60715892e966a58d350e2a2aa423b882b1a9634fc69a8a2b174e2a3431d897888ef352c69a87150cca33ec58285fb0eba153423b85c1160f0064583482b9056129c6a3482b9a7e20ac3148ba7151920ae6a58d3f1a6a1c544158d4f1a66353400b801905d22e926a7c66d05d61d726a6c6d3118e34ca415c6d31a7e1c546a38ba7091a12d439f84f11055352e38a8d3b8a96289a415c973105625c42e5897a905720ac1958970905715ec4158853100e111422384230116246a463c8c7117a230c45f88b90b9634ea6a4c1e70cda1a9a6a3cd3f174e2a3438a86fb0d1631126a1c00f0026117a636c42318d934fe2588af0958305240a98ac0974f350c69f8539174d3516303859c974f1c5469a866b0cda0a94232875f17020bd417186ff0dfa017c5d384a70c0e22f445c88b5117e23141278c9e9a8718545624d41885e13a269fc715188934f636a86d3133534ee3738d369a73109c253845c9a6f0cac51f857b142e216a69ac8e30e2a11945d482b10e7d34ce02f8a2b0a9a1d7a698cd230af534be6918c609a5b054c2454cbb9976122a695c4e909d60c8c1de4d29825613b2693c8c7114a002a692cb11032d348e54782069a430d5468fc5cb1a35347618b83bc9a3716845a2857a9a33003c09a8b1c991f1acc647846a9a2f12e437d4a6f803a0d545374d15801e004c2304c9b9a06241c1088903046e086447d8c9b12161c6c3b5875b0cca23fa64dcd03120e084464d4d138cb2168a438c7fb0f2321c43c8804a9a0f111454d858099eb02b42374cb985d2092a644c6e519e90846681823709fe084263bc6cb0d9e23dc46d8c6b8c0e299a61bc5c70af530be2e88a2f86aa200e3728cd28423241c5d4821111f61b9410c806f00d613c447584210d9a15b424684c70986234c4738355185e23dc51788ff0ba2200c66948b1854a1cc2401c42111f61b9402788b1106620dc43b88531006204c224846f011602b405888db11be295c13586fd0c1e061a517c8fb0dca10841aa8c2f11ee01bc03686070d4e194c37e8a2f10ee203c419846f0b4202c42ec88df04ea235a517c70b0d9a28ba617c6cd00de01b419585cb088a20044018807110221dc42988310fde20ac2d083871a12194c00e88ff11ae18543534ba583f6092a402c869100908461088cb8941b2a6c2bd481183f61b02108c03700a2086411b82110d761ad46448cd711c508465d48d03120e08442fa88f70d9630da108cd03120e08dc10c8035006e1bf4408864f141a1c6c3ad82110d961b3447b88eb08a21652108c2370e362ea410c8035111e22c401b84b911d610842618ba511ee16542cb834704220c540ba819f0b7d2e9626188e7174a2a6c63b482990d220a2506c037006a340c32788ff120e013c02886790b762ea423282371162014427f84c311d6239c1b786cd062a165463588f690231bf4483848d175208dc037806d09e22e843538665121613fc26388eb11a62834366824d0e9a09c413e88df1022236a506c6cd084230bc13e88da8423084450686c099d72a8c4194bdf863a0ef23cfc8690f3d2ea65ef890304322ea2643c5cd0b012f7e4778bdf1216340c6434cdf894a337a619c1fb05a60a6a3ebc7e50fad2f9e5448c1e97bf08dc28189070d8608dc38d8d0711fe10bc10c806f00d6014401b84f109fe23ac2b6875f0eb6123425584af0ca6199447388d311f61b642ea8bdf17ce23dc4358853106e16841a8848b186633ac36085731a193446158829a9a1f01fc08c4d0d911e22c40054a7d911e22c453e4d0b83ea1b02684c635180d341e681876b120d341614283089a07140c11b4d01815a08ba619c00900f230ca67dc66514b133e650f881299d31c4c4f54cbb86e200241908bf584021b024f5cbf513d61bda11bc23719730864650c06f00d615b2645c01d032d30a61a8846a94b3) (ReplayFast.packedGroup 6 0x216642e86b28f2f2164359479590b61aca025c79700951e3e3ca804a80631e3c018478b8f1600c2620c421188136b6373822a8e831c643a04a4f8dce293a520c01314810b4632c82d0993f179464f4d2f8da634ba683c6d11a0d2f762e58bdc976b001c5da4bb3800e2eca535c6e514d52036035880c9a6b006c69a4ce785d2339a684c5d11a112fae12f8bea99af10dc66b4c8d8da232325ddc01b1775021e36780869a6f1ba469b4b198dbe2c62604c6d118112e860368ba09b571c6439f4aa984de2aa2572c1f715c931862e68c60987b1b4461e4aeb8e322baa0efc06503bd0576031815c83bb01940ee440980ce10226d4c715144d102e033840a946b1c2c51a4da784fa2ce26adc2791ab52cc600d8b30976f004c5db4c718c0631c25d6c013175901ee00b807a86eb006c1ba436f80360dba1b9c01b06e50dc600d83708697004c1a5402b802a00aa20ec06f0839028e00780a2814f003c05340a5801e0292054c00f015107ce03681f2804f00540134029802a00a2519c01b1465032600b80c88197005c06540cf802e033a066c0170199062e00c818a830b00640c240d1802e03421a3c013068d02ae00780aa831300640c4418d803206320c3c019030d0d36009834c8693004c1a4434f80260d3a0bdc01102f505de008817682f300440bc4175802205d268ec3cd1a3928ae51c8a2a97ab004c5ea4d9f8c1e1c026c9c4990b55357601280fc96e710341d147418562203418941a3834622fc47582d505ae017c3a08d5d03e22dcc2ff84130d4d219e0b5856e8fa315ac2b2816b09951d060d182d312be0b644d286e3117e23ac16a82d700be0b344ce8d5d03e2364c1268287050a0bf413c82f51342245c4a4876513461c64209874110d21f44433822d0162265c29b856b0ada14642468d9f14a11d063b289a30cba1b8c475889d110a1d0458e85190ad61c3c60947418eca268c3a086a9035e072a6c9cd5d03e2068c16c89a511d622746b88d9313421d944d1871905622c7439e4d9f91d622742e285c91abe192c4cd4d93855e35e60b483129ae30a1c6b84d7588060fd43534d5f8d420fdc3544d5d83460b644d288eb113a267c3b487671342268c1438719056228dc37f873f19f6157c689c1c3062528de38c8d7493c3171c68941a393c207c40f5899f146e068c4d04a3791d622743b4876b134a268c38e8d928347068c2e28acc93c327840d185c511d6227456689a1146e26142f3899f1abe26943b28d5d134528de0d185c5159a26844f088bf11d635e44d287690eca28dc4cf4d7993c222fc475871d189219bc3388da69abf199462449e183461714475889d133a367c4c28da91af226844f0841b1abe1aa418782af0c9535e60d185c51af136a64ce8d9f130a068c2e2899b0b9226846bcc2871af1369e3af853f00bd369602d86789b3f068c2ea85cb1342266c429c2871add211642988449b130d9425583a09aff009407f4d6182de06f23e2c8690f89210e43b88428707049c18641a391d622741c189a103461da43b2899f134607c46aec7191afd2bde2128996957710642b5480d8e7a2bdc39f41a38346257c1c189a10dba35844c289a50e3a2e944cb8495157609341428279122e25245288863110220346cf4abb870626844d2871d174a265c0d1895f0dba23ac44e8d5d1b12268c3b5899f03e20c2c18882a5055605ac4a4891704a602c455d4d898e3a0ac418581eb1b11367e6cf842513323686299875e9b3f16ac290875e810f021c15382088f1b00c4410878c9ae71094235484b8ac61aa241bc6a107ae1a9a1c1c383159920c60a583108707227447582871b3e268c0d1895f1ae6265c6b089850c1e180c30a899b133a267c6d08355113a23ac6cf89a30d9618d4374871d0eba1d7c3298d1b0b4220c441b888110a6212c40983830d12076c188853302d6266448b84251a6d0e0e2908355070632242998d669b471ba40588251045e324c2384d73850e35cc143889d11d6367c4d18d7d1b431d9c4d24d9f8e320ac439e873f06160c340e183dd026601126cdc4b50dfd361632b899e946f268c158830f0836358c0b18bab146d35fe1588d9b0e7935860d1895f1ac2093414389a1050a09e44a48d85133e07c430b89171afe2694475889d08361aa46cd8d9d8eca268a6cdc2b1163a36660b4830e9b0b068c4af8d61049a0a1c4d08285122e09e44a48d7f0ed226926bfc6c90dba35fc24c80b11b0935ee4358853106e36326b4c99d0cba26926b0c1a312be35ec3748d69122e02c46b08d5b129209443088d79134212646ae8d859b0a1bda6c9c2b11b1333ec39f4d7989861c126bac2b10e7935866ba81e51af2268445f88eb1ac2269438e875d0ebe14fc6c44d798c321bf26bacd7b1ad2068c4af891706160aac4a482511a7a0a940588d929ad3365c0f28d751b32268445f88eb1ad235e26ccc6190e0713243814d9782d60c426cac02501e9364e3748aba9b231f3c1174abb840e2aec11747898f1200c26c7c0b1122d363637385a28fc31adc242465b95fa1214219811a85a3196c02587e105a1362e31a857c9b13100c02f4d8787ae0e8a6c2c77d10c5360e19b85949af735ec4d08d7f1af136061ae848298570ac46154d7f932e35f638e8ba49af735ac4cb4d799ac226926afc41b02d2357a6bbc163022a05626bac02502d6)) (q (ReplayFast.packedGroup 6 0xc3a77cc42309a93bde03880a29deb07bc3524a75883629d2760c52f1d813bce2488e349de3176c49b4eef95e60362776c08b01b53bae06e8ee98f4a205a773c30d039a3b960e081f29c3b05ac1378e1c9dc732ac2254ee182d615a276fc51308c615bc2b483f507a61bec1cd841c9dbb10844984edb9a72117c2888ed987220c541a44ed7885213fc22e4ed58bbe333a769c5190e7d3b462b4856f07ea1072767ca97089538f62618e3c9d9b14ec29b8e309d97128c2138bbf1d8a121406280a2975301ac0378ba90ad52b463228ad09d8f05ac137830c99433b1c6504ec9801e004c44e851308c53b1e035806f043215ba762c5131d87109c22e4ca982d612bc6544ec18a0610bc6a34eb58a263ad25cbc717172d3afe281852f0ad13af601887fe9d77101c2b74eb98c5615ea75bcaa70e7d3ad639f8eb38d6e1172740c5711d013ac627984449d5f022c22549f3895627ca756c5f50b2d3aae18b83cd06913aa61aa83849d4f1e043c44ea59d2e0e12751c42308893a8604284609d3f109c2528458985310846144e9d8b2e166c30683469d370d0c22f4e999662117a74bcb470fd93a5621287729d27108423548cb8992232a748c4b113e53a3e1fc83bc9d133a242724e8d8be615c431d85969d1700741c34e8982a213b2743c1830b853a1605680da9d0704a403980a29d0317dc5844b65817e2d947084e7f91b60014003885c9cfb050c09f80dc9ce712a47394e7b8c0e29ea73cc1ef062139de0f786a89ceb19744e64e73817e091455f824903fa116418a80189ce30d0c2ce4e6f817e03ea736c7c90f46036a735c34308b139a619e84589ccf2d3c4f04e6587da11aa6a5c7170a121cec39f84291a96351a731c4f11cc30a9439f4e5f8e2e1cfc39e8647141539762fe8b089cb71f1c50b8e1e9cb30c9c2cc4e578042065a72ac4211365394e412857c9ca312d46fc4e4f942e15f2726c1fd10c1392e05f8e4989660d942434e4786da38c2722c06100ca066a5c9c7171725390e2588df49c83195c4e14e3f8656111a71ec60d0df538ee38b850f172938e60458e37913e22446cdc2891b3538d6210846c9c67052c1874e31800e001400c4e2f803a0e2a715c5710be6165a6a5c2c5154e28b41ed84ed1c5611826a3c7170e7e1cec6a384e89a531c5c284873f0e7607242148d151a9634a43228045025604d427684611c5b0fec68e4d298e2e142439f873b039210a468a8d4b1a5204d40228a2d09da38ae0398dc09a53072421485091a2a1c5c22e8461097a0f6c1a48045062e34a2714c1c502e9110622085809c4f036c3d2883a9c4b1fc43d04e23951e082a710c5f51735387e2f28a469c3b02fc07c4e1b894e1bea70cc8f90f0d385e2f6898a99932be457f85811992082a70ac08508bd384e21384a91c2302fc2424e0f880e1a92706c4a908b1382e2cc8595038e05d2704c0bf0489381e20383849c0b0a243824e0388020dba700c5710bea16ea6ffc42b067a0c926fec5710b2937ee2608df984ee1bfa6fbc4c11be537d630086fa91e723cc0038005103537ce14486fe9be3269437089969bdf272437089a89bdb28b419283db07b21cea6f5c32d088937a66f4825704ba250a6f4c92904a624aa6f3c71112ed37962a5854d000d378e1fa83ff075137866e78321090d377e05082bf043d377605884709bb7376c49582611221376e12c825712193766317896498fb098463e4dd79392178c4a04dd58c9601141a2859a9ba717f42dd4dd187fe0fec1924dcf8036005c2434dcd82aa033a6e5c4970b5537261ff837498371b7c60d4dc780b60ffc06484869b7f36fc6e2c62f1391370e32a86269b83054408c4dbf8af627223e1c7c311ed36f6317857a9b7718b431789c2905700444154db993a225bc6dbc6e70b4936d6008800f044136ce38489829b6305540654daf866a0e8a697c5750b7534262ef85e91389335e0bb8224805701a40154c8d9152240c0224bdd800208025dac91b0162258a5d9c45f026e11625ccc0c504892b960fc8ae49633010408c4aef8022003c1124aeb803600642e1446988d208ba572c099119f088410f81c502ed23361a484589197180438048c98c1a1c02462c5cd1a5d230e3688bdc918315d45da48bf8aea2eca45ec6cd1a1122ee38f8cd69173123c64648b78e2e2e62459c5c7163122be36f8aee8017229c00548ab913e22ca450c89d115d220644b888090ef22ac43b4869915221a2430c8ad10c1217e44d885e90bb225442e485b9122216a423c8a3108d208e449882290432264410481b9142206a45ac71915c9222e1698aea80bf223c02f47e3911a1f8a00ac00d002900ae006802a804f00340134029801a00a2010c0610041007e030801e80470184011405f9116017a003c00700bd0016002805e8017232400548b39182002a457c8bf0015220645c800a90ef233400548699196002a430c8cf0015217e45e800a90bb22dc005485b9166002a423c8c50015208e45a800a904322ec005481b9186002a3f1c8af0015015602a800a80a7014c005401b8036002a00cc0190015005600a800a80af015c0054017802e002a018c7e300611efe3f187be80972084025478390421e0a3c7c8470f1d1e2e423878a8f0321843c0479790d21e5a40cc87710351f9644088188f4b1f943d2481590462052359c85f0d65) (ReplayFast.packedGroup 6 0x171436a8465193e38dc045849d1eda1cbc711857e993f066c7ae889d1b8e228c1958c6f046a171436a80030002327c00586351a61371e1bb8f7b046a17d40cd86bf0006336c6cd8dc7090a120c03d805b06e1371e35f80030002371c29d837100f6121a795c6b90d7e14e47954f7b895a066a7b6c6d506562a642234e6f801e00347374f618ece002a11ac19b000600047b0824d0e0212d411a885a9ec3066c55e86bd1056228c0cd8f5d113a226c1958f610f8e1f2450b8a9f1eda3dec4498f831f0f12b43804f8383363d7444e86b90d7e000c000828b04ea216c24e844709e213d440d852f09d212b479384849ef71af441588a303363d7444e889b06561b545ce85809edb066c7ae8f6d11393d860cd8f5d113a3d847b6c08b112212d47024f6183363d7444e88c58daa082a0cdc0030002227c0cd88771eda3dec44e84210d9a3d9c42e8f8310b6124c0458f87114623144538f610df6130c44d832b1f132a642254f618116000c00085fb0c261854693889b10463d841054f878002000c7b3885d1ef622747c1885b0116227c24984211eda1af400980110b3218342fa860f1136349c411801d06aa20840fd8897016234dc774cee901b53d861aa801d0b8a022c24984210f8e1f043e487f1168e2a7c3d1838917fa11245c884070a4213c40ad856a918b00040018f6710ba3dec44e8f8310b6066c43b86cd1eda227c4628f611e8e0cac42f8f7189861bea7b0c8c50002000c0cd88770c6a3d9c42e8f7b113a3e0c42d808b0d9a3db47b888a5159e1bec41184c30bbe226c105832b1ec13e1650b857e918b0004001819b10ee18d47b3885d1ef622747c1885b0116227c24986cd1eda231441081fb112e02c47b888a50c061804411889b003a39b6736820a9ee3227c0008003033621dc7b3885d104207ec44b86e9054a18d47b6888d0ece3ce445688931ee20b64143853f0a7a0c2c0f2805e918b000c0008f470656217c30c8601104623146934f838512131c000800f001a03fc07d81611eca03427bdc6bf0972350a7b6cf6918df09346378a45112131be0008003046b09447b6419b913e1ae435f80030002066c68a873b0e7e227431482a5084208d437e86ff0b8a123426384c310b6226c637888103ea217436a808b1ef6096c4498d6f11463dfe1958c049ef7022c36a85c5000600047a3820906561f1c4518a1f0bea181c6938a2f001531be35c873f044e0802343c6d50842124c0458c6f0b5508d613886b90336080439f419b913e000c00085130a06227440d819b0d0e228c11a885f09861bec6fa86131a4e002c7bd8013001a000c2a98dc907453dee36884210dca3dec45687111ccd08d6289889d113e000400185031036066c34388a30da2093421084f10d72123c1958445100228145a38f7f0df6131c2a8885b046a1494456875f059a08cc44b8f818dd2285211ac6b90006000411a85ab0dc2220445682330ebd3dfe0cd85c509e2227c289889d0842123c00080030a06206c3438f7f11451a1e126889d08421ae435e80130006000400885990c1a17d430385c51136349c005848f06aa195464485210a4a22b43af82cd04662e8c44b419b913e144c44e84210002000c281881b09e21af401e80110dfa1bfc24684c70986154442d889b0336228c74e85f50e72349c57786e510ba1c4c36a8cab1819066e37f848d0dfa066c2928f7b1159066e21086d10656111440387f10f6a285c4008b470b8a000c00088b90b56229444086030bf607d4411800b10ba0074717825b0afe1a1c0cd4235891a000c00085ab17fa11ac44088a506a208d27bfc32b1a0d3df63eb822e9b470d546d142358d7a08d437c85be9ef71ae47bccf730ebd3dde1aa8ba29eeb016c33b4f7385b222627b8c6b91edf0b643af4f6d9eca22027b5c6190e01327e00180010c2a184c4118c9f11353da644a8f6783ee22627b2c1fb11313d8e1fd84ec9ec32a3c2bf4f5f83ee2082100c00105820ac41004f5d8d7e129c6a14f5b858e1cfc3a286b9038e08725fec6e517f93b0e2518ec29eb3027c10f4f57808200fc3284f558dca11bc67c85a49ea71b941aa85d9003a169459bcb3707113d4630983aa9d2f0d5424b801d1a6e3a5c1c44f4f863e0fcc1ba4f4d858e0b240224a498e7a1cec16382c914912d6e39e873b0b2e04e45ad4f4b906616927a4cd290a121cfc39d82b905760f6c0224eaf8842124c7574f478842124c045880908953d1620d83a89e870c541ba4f41883615ba79fc8330b453cf609682a09e773a0c1514f398b8e31844128a4b140a168c117822b02860b4279bc1710b2d3cd657c884c9e671b4c6258cce9dbf144c39d873f03923b7c02283d7060615ba76fc131026a3b7a197c3c5065d3cc6368832b08463cbe625857a9e5b09ac1214f2b9776120a794c27b16713c9e0a680c89e4b060413a81b88b1f163c2c883de9e470cfc74f4f21800e005a78fc16b01fd3c7609c82ca94eb182453a8343001a118c2ce85150c953c6e1a3859c9e3310945fb4f17801e004c2314b7588262dd278ac48707fe2cc2789c4a1092e26ba788c4b919b53c3e1058a8f190d3c361a28c969e17019c030838b11c93c2628985170a0608dc44e8aa69e0f18a42be4f058a4a26a2781cbf71e031f041054eff883215ba77ecaa7001a003c44b889102d609bc07f4efb83de)))) (q (q (q (ReplayFast.packedGroup 6 0x1647ba423d8b92168a119c8971ef219b4170867103a207547c98233047a107c009800f000600043af8f9f114234466a1855108c108f611e80030002349c373800b0076004c007800d007a004468886bb1e12193c2c28fb3036e217441185d31f521b5472d88a09e1308f400180011a4e1b9c0058013002216742e28fa91f5621dc39e8fb30e76217436a8f089a23000c0008d27047a002c329803b002600f40088f9b0dce066c0098003000200447d986c10b3221742e28d111152214c4118faf1f52168c36a883b11421f5c2138df7045e227c058885a9a23171437386c91f5108ce7bc866d0ce2000c7c985771f6e08cc11ec19b0006000438588771a222082119c8a300060004693800b112e3ee4450823d115208cc25c86cb1d9221da7dcc5c70dce1b447d44fb78336107c3604f9f8006000421184211f3d3ed62518d429a230b646884fb38336003c0088fb18582088a7d7c19b049a093c7d6cdb511293eae2e286e70336003c008870b0ed622a47d486cf112a09f41104f9b8c9e166a7bcc05f08063de47c9c71d11313d96155829a9057128c241423d8d8a08ce2e382018dce3ea20cdcf65000600040cd8869047a002c7c9889d0d8e1da44568f9b10561ae444b82010dba1cfc281881b08461c4c1198fab05c20b8c02f866f1f52349a7d5c2330d723e6c0018001033621a411e800b04021cfc3b488ad0ebe14f429f855500be07441874233800600040cd8869047a002c3b488ad0d7208cc3ae4fa98caa32d27d3c1d103e53e96001800109e2140c40d8fa3884611227d0c6c718c52f76259848495df108c5f542339f362f74100823315dd3e7e455854310353e763b5800a9f37000c000819b10d208f47c1cf8300153e660bf81e503b13e5e35c82d91b413e560be82db04913e4e0018001047a002c0cd88690d7e004c00784610a263e0e3b588769057000c000823d0016066c43486bd0b8a176c4154f6d8e1a1dca7b3ca0504553bf63898e949b27300437b423d847a3bf445682330cda19ac02f82e31ed908ce35c800300021d6c3ae852102ae0b341198bdd05c2225c13d805f10b6152c6c9889e9dfb000c000819b10d23bcc35f8efd1a2a227438780030002066c43486d7047a1ae4437873b0e7e2174314863b0402228c1368823183b178c60e4efd8e1e000c000819b10d21b5c77e823d049a004c006801109e21d9443b85130a06227440d86c708463d9c314863b11462fdc412886318121bdc42f85c50b92178c20d83a5114a224c0f881b70b72358a7b3c0030002066c43486b90d7a004c008859b0e7a228c107820110ba09bc136885b1046178c5f54efd800600040cd88690d7e004c007800d091a117c44e849b093e124442f88911156106c1d1816b01ee20c6240856c905720ac451423d800600040cd8869106222b411e8ef38eca21da11ec003000208f44508013001e1afc72dc51308c1281e158889890633d9c35c8f6d1de63e0c009800f0d7e0004001823d114211846a186b90cd615443ad423d9ece1ae411e88ad140e2f743ae875f0cda19ac347883100bd2f7616c82df17b9281e11e88ad1dfa396c5034efd800600040cd88690d721b7436c8881114a398e16f8ac89cb72a3410082df1ed9281e77e823d115a398c00080031ece21740cd8869007600e4503825d04a6224c44081f103f60b7c165830a940f396c0018001033621a43648a069dfb08f4456800100061ae4152882105b2353c3ae875f061a19ac0a5805e847b396c0018001033621a47b3885d0d921ae4447803d0dae1d9443b823d104609747c9873d0e760a9410084f10a06081c113881b15fe108c4328beb14a2123477e4f93800600040cd88690dae18a43878c1d0c76228a60ec25d0d9215f4412882f142e2fdc3e5886b041610fc528423d800600040cd88690dae396c7b3885d0d92003400881f11f1a185c2ff81b31136349c24d823d18393e4650f8c1a847b000c000819b10d2094c12f8881112208f46cb4f8f9822216a7c6c00d002238e272dc0030002066c43486bd001a00442e2882b1146178c72d4f8b88360eaa7c1c05f1a9e0bbc5ee4f7b8a7a36a27b6c6b90eba1d7c7b4c66d0cd63d7629f805e9de70bb41788bdc9cc7000c000819b10d21ae44478013001e0034246849b093e124442f88911156106c07f8ba50a720e8c0b08a330eb5396e4498e3983e206f271bc89d09ea206a6e3c66d0cd6017a6c9c0030002066c43486dd0d7e004c00780b104b208b43ea88151b263bcc21288a1103613fc230419b83363da2675c4ad1601327e2dd85bf0cd2061211ace5b0415066e0cd8ac5033611940018001046a228c3078823193e181c00585f51a4e3d7432a85c5113a38dc7b2808b0daa225c3738ceb0b45327e12d8e36846b066c11a824d0e5f12b437f42358e5e226c0cd8f5d113a119471b849d01160cac2e28001000608d443b8c9f148d34c600180010bf618546938c871045327e36a86b9105a20bc54f87cb0412398c2234c6f85161bfa397c001000608d443b819b0d7212c430686190c021bfc45188231a4e1cbc4178c610c521cf413882008e5f09340cd8f5d113a1b542328c9e846b066c7ae889d0daa11940018001046a1714637872f10be183430988a3001618d42be882f193f1f2c71c820a8e5f066c7ae889d1b8e228c1958c6f046a) (ReplayFast.packedGroup 6 0x3e2c42d8f11113a022c7118003000236d442e82331e22227401e88a306561b4c2e28d311d72002a7f6cff104853fae7d688649fd314942364fe188261a7a7dac23303360ba438e8c4904861d7c0ea8f5c9f5b2be45234fa5815a0b341224f258cba32226dac19b1b6938de119800d002238863018f24914b08cc0cd86d90dae229445682df1ab134461fe83bc91330b7c5d2488f84de02fc57147df85a6226201ec01300060004008803d10d2388443b876b114e3f840018001007a21a471088770ed6229c7f588231f5a1f7c1198765115a0b7c44786c3002600446938fe9183e166c2cc886510d618a4345860910ea1ed43ae876111361c2c7f686b70e36344471b87309c43000c000803d10d2004c008889f114e18ec2cd86b5140e1cf244fc233033600043b488ad0e2a2e0416f8f5d0a7e14e43ae81d50486092c13780ca807b08cc138800300023fdc710803d1f7a217437e8d6f0dfe171430688231136000c000800b1a4e123432a800300023e2c7da84ad10b61b54045889f04b600741aa84211006322441988390a422a4c3d187f31f4a2d0e06f838902b62d0a01ec00300023fdc0058e210466066c43b803d0ece183c456827119b6291416f84ad048609140c3805901953fde73d82329feb33e42374ff383a6061a710c013002238827f8c1d5030d3ef6119819b001e00441358220807b00ec009803d00223ef27f7c26f02d60c227f6c2a50466000c0008ec71916216a7f4c6b50466066c3ae875f1b8e19b40aa8d43830e092a53ac86b143e3fa2447c88f001e000c0008011091a350c44f84950922217c53a88a09a8712341198d43113a127c4488e6f84de39ba7d6c19b049a09747d64feb846609b43058f8c9fd31b642d14fe785be1d727f2c08b10b53f8e504800a9fc317cc5cd4fdf87c6102a7eecf5d0ec130560ad8c149fb70adc1114fd990ca3f5e38587729ebb14f47ae4fd5892616aa7e9c42309ea11227e8c2eb053514ae2f08a4686a714ac1a9846a9f9f2b541034fc7828e03427d7c6030e013e4e38a873e95332a642244e3f8e262162404c08b0926202460648978c263f1a44ac49d1c7d0aa639e8719104108ce44b80030002004411988ad0dc6226415488a91b4e217444a887705623ebc7da8c5f1f161b5440d885b0e22108c79fc08b1e05320e21186d5092630342928c8297b32f641054b9d81161b5411a48958002000c0088899055222a46d3885d112e08cc456889511421b3c38486e30026003c001800109723edc22f8ed710b6107c213881b0df6227c2928f931136125c66e85aa912b0aa44548233115a22542468f3f113e124c5ce4f3f8006000479f885f1f263f1c7b04f93800600043098f609e7f123424e8b9d9f6e224244ac0010006004444c82a91152369c42e86cf046622b43848723112e1b8c44a88a31f26216c128808b1c7a226c7e78521173a183c2fa8823003a30e405680b1115612b401c8003007a12142448bc506e20fcc2b24c3981b630e41174b9d9c7a1b8c0098003000200445cd8ac51a4e227c4298421104619743b98b9d1e7d3f3e71e889b0026000c00080111fa22e6c5628fce9fa3000c00086071ec13f3e44f8da31a4d3f361fc848a9f270aa47c588a8912b0004001801111320aa44548da710ba1b3c11988ad112e225441787cb1f26208c127820b01163e2c4484f93800600041438ef398ba3d8244ac0010006004444c82a91152369c42e86cf046622b444a889105123bcc44d832b1c3e224c62e800b0c6a17742bd4f8b898e3eda779c289000600042648f611d6b184c3824895912e0004001801111320aa44548da710ba08cc4568895114a3ad44118e1f10be1804009800d0ece229c2618f8a9d6b000c00082870c063e347b048958ece229c44a8893050e317630a8f8c912b022c12886cf0dc6173410587c70f82287c50285a30e9608aa446c1850b850aa611988ad0002000c15488951f663bca418c6510d490aa644c8897046622b4001800118ba0aa477946618cc21e423efc013002217142eb8f928553000c00088230552228c15887190006000439e863b07931da400542a9800600043b288770562094c3718001000621dc2f186c90ed2229c1e48a5110ca2be457f8bff04160aa44fb43c9801e123475a889d093e22440b588308553048444682a90fbe1e341e4858098bb08cc456876518b93f2e21087729f8f004c006841b09560eaa7dec64f0b391106220877298bb225c1298899046622b43718003000221dc38c82b11f7a216c7e28c5d1f8d3f263648f029f8f227404586c90006000440d871108463c0a7e2c5130e7d3f0e21484609f832bfc60847dd85521e2c3ee4aef8006000462f873f103613c42898aef11393ef61428fbc9f7f0b540c64fbd91320ac4007800d000205ac78f830d01ea12bc16b80d09063004c007800d000600042468491093603dc455885f083620c41d14ec98002000c45084bb1d91350e2138d429f771dcc7dcc7cf04553ede1448f1e9f6b000c00088a109723b2278fc00f001a3c7a7d7c00f001a09341288253112222a47b9c4c71e3d08ce7b982329f57088417a8222846708cc7d54d118026003c6884fab989222627d4c28914893e7e35b875a9f272e6c452423384663e4c7cdc2e31ef314fc3af4f338bbe3cca7bac6b71f693c26171875e9cb7)) (q (ReplayFast.packedGroup 6 0xa844104141843e088c140817680730004423801b002a0c9c195885f08360e8c1d280390c2e208a01cc847095622ac25b88a1098621a436d86c7098a216c24682610bc61bdc4328af9142612ac45584c310d21b6c24684c510b6098425b88a10d8e211c2f186f710ca2be42c08001095622ac26188690db61234262885b04c212dc45086c7108e178c37b886d0f46218c5a3886b143e2194549803910ba108400d80151a1a1f8c196889d18c6050427888a50016227c6938a6b0f0e047c27b84fb103621dc38b8b1d0e7522963b4876b10c221dc451c71510dd227600086db04c21b1c2f186f710c62d1c4358a1f10ca2be400d8015113a349c44f800b0ed21dac43088770e2a0b04783873c913f106c2fe83a4913b108453585a30ca6022419684210fc61e1c0578ffd08da206c290852d10c214ae38d875a828302bc236814101b100f62368c1501b100e624684c510b6130c43484ab115612dc450803d1046022c12f86db0d8e00e40008019003617142f185d7108e349c119c5710b7d00f600084c510b612dc450808b098621a412f84ab1156108400d8015091a00f41198847113a14ac20a83410749227636384f1153114ae00086c700360054295800b08360e941938f889137002c295c0011a1a1da43b5886110ee1c5475b4233898a216c25b88a10116130c434825f0d8e2a940008579007a130c43484c510b6097c25588ab0db612dc00d8015091a29442ed800b08360e941a683db00bf07c4354403d898a216c25b88a10116130c434825f095622ac36d86c7091a171401ccaa50ded003e16f800d84da0922001c0b101b100060008003046600e4007889b10d2227c453800d04da3fc2006c001000600e429588ad113621a47d9885d001e227c453841b007a228c0068d270b921b1402f86e108ca39bc411825d183e21ac4318a1f168e22947fc83511b9216842b287490a26140c235889d0846206a452c001000600e444d88691f66217401e88a3001a349c2e48e6f0d8a097460f886515fe003c25b84c51f1e227244dc00f0cfe08ca009c6131ee10036007889b00be14ac45686e1001e00e4009800d0006000444f88a7083617f47d983ab10ba12dc262889d10b6108412f808b0e1e3f2244dc8a91123130c6fa452b8466003c29588a90cff130c66d452b80721c54119889f114e2e0416f852a801f003c01c8ec90002000c00788a1112219fc43448919e2208ca33fc0030002216c01e88a300723ecc42e805f11361b6c2f0867f0d6e281c577467f80720004001800f1142144c68a400f913600f44518003000219fc43485e100be1b6c19584210da200e47378233001e093437b88651526112c7d9826f1fca2172295cf690eb9003e00180010cfe21a401e88a30bc2017c36d832b08421b4401c8e6f1f662174007885b04be022c528801196be112a007c001000600e47d9885d0cfe21a444f88a7007a228c2f0805f0db639bc007800d02d603d4008882304ba14ac5128a50802308cc006801103e206cc12083108a5700f44518003000219fc29588688cff08cc33f8891112f131c6fc467f8002000c7de885d007a228c195805f08421b44737808b089619fc80088228cff201c50b8801149608cc01e88a306561b4402f8003000238dc13a8d270dfa0d5437285cb0c2a15ec2d0867f00151f7e210819b8116400201cc001000621dc02f8e6f007a228c1198039115a1d943b388a9114e3c441388ef31f1622746da882310b6108442e808b2002217c01dc4c31d6900e61198003000200ec00587df115209c46da8038807708cc16f80010006208438e8d4f1eba1d7a01cc23305be017c232819b007600e400082451f6a0b2c1868ec7028e032a02fc003000222ac00080030466017c00587df1152224e2568cda8fbf000c000876b113e21da02fc2330fbe000c0008233112e224c1368d31001a00440f881b302fa3174434805f10ee1d944568dc71fb9017e00180010466225c449826d03e20c440ad819b048a02b40068011036605f4698805f0a6e317443488a51f1a1714654885b1cde3ecc765885d113a097c528808b1ddd34c6119819b05ba33fe0638244912f000c000800d046632a442d8e6f007a228c0c7889710d21b142f1826119fe22b436b8d310dee128c2558865113a226c57c8e1e99ff08cc29c82df19fe350c6e387609a63000c000800d046632a442d8261007a228c2f186c51cde003c3b286d710ee1bdc7d98ec510ca21747e0889c99ff08cc29c8cfe912f000c000800d046632a442d84ad112e09c4675870510ba096c6984f178c2a1c12737c233000600042468f1711223c7c73788aa9e3f000c0008f7510d2124478f88a09eeb3c5c448848d1f6d3c5e24682331e2e227424f8cdb11513c5e1198f171e2222a278bc00100063c5c43b823309321d9445588ad1eea226278fc233000600047888869093222441378f1e9e2f12342898f16a013219457c8c08a00f053406550058d1a15aa801c5ff16294006369832b153a387a76ac6d31da93ffe1b8848a9ffb02bc2938e349ff300f4009800d1ff13fee2e6835506563a2a7fcc3a3074e106c30e4d438466066c02c80c71a853fde063824a9fe3185c7c64ef3800600047794c2b85a630aa7f4c1cd06213c7e25d8f1e9c4710947f44d31807a228c00080031b6a2174369889b0466) (ReplayFast.packedGroup 6 0x23ec63b890b0d6a20644818ca11752318c46984bb098a23ac47385d519de2ea41aa842119421234037806d009e013402885210a663224479865309ea1a9c35288b90b0a23da5d4c8ef0a722ea2631cca1091a1b6436186b500da01ac027804d00a2318c47384b711d6108468688df05be0c443af826504da14cc73f88d711e6175c27a8bea9a1b328435a8d0d19dd28563b987cf1429343625b88eb08421234027804d00a2148429985ab11e63db44074c6397e61b6435a85d506aa1bdc4358863143e2d1c2d086530eb61d7429082df1bba237a40cc8fb18ee242c35e86bb00de01ac027804d00a208446508c150ad612e425684c3098e1234479852111d623bc47388d30e1a13d42128bfd0d9a22e440788f7152620642b98607181a318c77c8d0d0dfa236c042810104d637340414c778e4601bc03587090eca1d9c48188ff18ee0844650856b0972123425684c30a4223ac47788e708421b8480688fb06aa323a806c5710bf62e82805c6c1085a34327fec6c904153fe638787729fe703fc07e807101a13fc636285809fcb027c22e4f4387523d0c1d54fdd85a63f0409482989f83099410f4fbd83e21a827dbc2b719893ed6315862688d31ba42344fb39836260a7c7c2471fe609127c6c137176e3e2e00480a49eeb088410e81351ee93e260fb821d1eff0acc15a80449eeb07240224f6983fe2202548c60315213d8e1408283004d3d7e157810f027532462498c909b4b075c6d282f29ebb125c67b4c078c56301a7adc427094e11627a7c437086a22027a6c3dd027201127a4c4e509ce1c7c0a2812702313ce6333853708093c8678f87190a32316c58e82b90e793c7e38c873f0e760aec58e4ef38846126c777c77310ca294276fc73f0e8a1adc35c84610b26088a766c41b096e1592765c5ff02fe16f2764c715161a3b1c75b854d1e113b1e38a8ec18ce20b843ae4eb791be001400388809ce713fc7614db188523d8c5e9407d80fa36c2737c8d3000e001442d4e618dd21b4c6474e5f87563d3c1d34e4780ee029a71bc135014531764a3895318ba252a718c655191137e61ce8bb697db1b442118f7e9493088403b8c4c8ef31de45f64001800229226f0c0011e9137560008f4c9b9f00047664dc780023c82568c00115a136d60008ec096b700045ad4d4b80023b7a6a3c0011a8d350e0008e5e9a6700047394b9380022e4a698c0011c8d34560008e3099f700046a54cd58002375202ac00100a9014e0008052802f000400b40578002015a00cc001003132ee0008dce8037000400d4aeb80022baa64cc0011bc12036000880c8e8300043a04c8d800234ca325c0010c95316e0008cfa972f00045cb4c4d800232ea5e8c00117a12ee60008bb8963b000458e4ac780022b1a5dec00117792a9e0008aa6916f000445b4a0b8002282a51dc0011475283e0008a0e808b00040224c1580de01ac6264219887200dc01a8033191a2a64028804d009e23cc21282190a42326424686db0d92119403780690996234c0458c150b56237c62d83a5064e112c54988650dee17a446b826d19a9316e0458c990e2a1b6c36485c50dee219457f8e61041130560378069101e2054549886d08961bdc1938c5a95330144026804f11e6109410c852119321c5424686db0d920d44235880f102a2bfc43686f714ba239c25b84c511d6234c39f808b054a0832452c139025a0a7a44dc24f1e71084e54c84b70a261ae439f86bf0a26229444d8aef08c22a6409a82130976028a577c3db06912a66000889b0a26229435c86bf1a1a11641ed834915de2c7454c873e9137226c60a4c5d8ba2195467b489b913612e44344c15800222946868ad115df144c35c86bf08ba04d439f489b8a262294322863b11352a660e486bf0c9a353419f845908c212fc10980a2914b144c44ec6b90e750aa609581188073000401c82c100aa2274452827903e6070c15448a58002227401c82c100aa34344528a990d721cf40e183dd03e60114326813702e2089254cc0011a1a08740df8cfa914b000444e80390582015439f8f5b0d721c540f9821d10c206ac56683c910d1227600082c100a6006400b8055114a227439f86b914f2281a44ec0010032005c44e8a9903ea091a54cc001058222741898d0d1532229401c805300aa281c39e8ad107ba19340e3822502d6144c052489d80020b04452805300aa09f41328869140e227254cc001114a0b04029805514260c4c13e826510d2281c437889d8e7a227443082d91041281e38a8a0694270b0417e8133025e1cfc456c6b9043d2296160830b061e09f443480390792218438a886f0aaa1d7a01cc0010582014c02a8d0d116e2294456881b04fa09ec132886910b62a643218745142613c418781cb0ac2144c0b986a91142211c2e28423093e00e46834a99800222941328279115a0b0402980551a1a2a643a2873f163a18ec35c87150e3205dc1798223154b04bc1874a998002343467d4a6b8bc627aa509ca8d0e7a281e38c82f2915b00044528d0d116e014c17d88210e3222d443788a9825a046a452c0011a1a0b040298019002e015445281f103de0aa40008b1d0c7605dc66b821d026e1ae439f48a580020b043a0830b062622944068b1d0d72229e097821e914b2a3439e86b9048e0bca44ecf5f0002343444e8b1d079122763998739025a))) (q (q (ReplayFast.packedGroup 6 0x19945b844418882082a2bfc62f0afd233657c857a9163118c22e842b069121d61178af5032d20c66fb8b010145200e004842d1199137e00480a287d3336c6cd80c8846f12f46fa420581963e3a037c1f51e5901b638c881080d710bc40840698d962fea028c17b0379013e18e8370809b10cc3604037884a14945fe403586aa27c2019c035006e23ac034890700de01ac027804d00a2328424684b90976128c25b890311a623bc47386c30eca1b6c3b5890b11fe2fcc10286f710c62d1c60a856b11e614842128032806b00dc47584ff046d00ce036806b006a00cc2d5846d17fa237c05688fb05be2c6c3328c4905960c3a102c06f00da298201bc069120e081401b890b0eca328426389028663137c1514211830e092201bc20500d2241c65084c7120600dc3b588fe806f01a4037806d006a00dc108833111f619942f98830866308441028ca1098a239c2638903175201a448383550b8a1b6c2108f4b0d9a3f5a108cba9040a328426389030db61314473842100d2241c366806f00da1a9c329866511f60d542ea85a11fae20ca102c8d300d2241c10889030eca242c5f9876b11fe081436d84391942119426584930d9a0cc42e286090dee23dc432862f17fd0cc64698069120e0844481876512162fcc3b588ff08723284102846509960ddc36d842109261b34037806d00d6358c35486530c522e843858579100615ac2788237099a1c6c41388df016221d46c88a931086111431383e9066121d638585ab101e238c43a88b1181d209e16f875e900701a4483821112061dac47f8765121601b421c8ca1040a11942658d630e1601bc35486290842234c24986cd00d6013c02680510a4214cc80a875911e60c3c152873110f221cc5a687e50b563be447188df0202339a108cca1040a234c034890700de01ac10884c30ad6239c290882712161d9c47f880300da01bc35484210926013c0268051188239ec42986fd11be235c126827d016216ac00e8e7f102e022c46dc7a501b5209e290842109261b3480a89e5104e237c2d5880f10262a4c50f8445181a0cac46d88f714ba23ec2fa8a6694bb0d5453385c50c0e183c47f88d71d2e1a0c2d349e58dd2209c46f487f8bea1bf2401c5c5040a1b8446984930986181c30a85fb11ce23dc46b88fb1ff61fb61aa8b510fd91f0e0568ada8ef31c7c6624585886a1b02296c0af0a5a11b21f7c26d1ab10c661f78e64843310dc08b871f09d10816477820518c6240a102c069120e2ea45f4419f814a088a034cd0300de01ac0348ca10ad612342908c170c52067c481820512161b5c10c824d18f6234c25784c5097623bc47388eb08421da447f863b11ee1f0c19585e101ea15fc0568c7f104908660cf8903040a242c36b8c170c523284246831911ee086436288ef094612ac47588e70bc2402437b4319833e240c102890b182e18ec3b488fe843301bc0358d030ad60814028804d08ca153c38b8c18840b340c38a873f1752067c4818c170c5232841028bef11ee1de436286db091a364a102cba9009a013c0288d03182a23cc212819f12061b6c38a806f00d615ac2908ca1091a161401b83bf040a12ec25b88d311ce31ec52e82c11cfe2a645288dff10c62d1c2d588df14fa402a107c5f913c9081660b863b11fe067c4818ba91a063054037806b0ad6328424688eb040a13144738bef14ba1b1c15286db009e013402886f710ca2bfc16089f71cfd0816475821918a5067e60b862900de01ac681856b0a42328424684ad0972130c26388ef11d6239c4698421033e1c5439f820511f62ff44098a1f041e23dc2e58cee841f0d5443f88ff0ba2200a102c2a50e2a161461a88ff040a0c6447b85f5041e1bf218ccc35006a00dc2bc864c840b23ac477842111ce18a4027804d00a239fc36a808b040a23dc19585dd180908164758051009e013473f86d511de16142fa86fd049a08142cc83271e8d08162fa88eb00a2013c0268e7f011623bc21085930632081463887c11902237a18cc5851c15083e10b820f0b32231c18c86c0833f328425c88eb095a23bc21084c711a6130c4738c1700de01ac681856b0a420134028854f18be067c620c8f706561b44485862900de01b401a80370c9a31a438785830b8a20943538a8b168e31020cfc7171216239c4778585009e014443f88ff0cf2195c8148d0d11f638042de836f0dfa10d418a86c10b32083c0cf8c94a05317142fa8f5d11f5409e2f9867a982f340c60b8744a04b08840388c4ca0470c841b8502186420dd280fc24b034e091280ec1170541406e6558fd2a033175c2d1501781e602aa80ac04f009a014427a853311e5404e24a8cf6a023108467b500f854a0812806c31b0699301e36885dd180d373608b84ec981f01b40358c0e91371b9c44d4cef891a12e42618ba911d6239c37284210da20d546774d0d8ba23d72677c32b08d615ec64dcaf9101d31de29288f298c712b465045858b0a241c35a8d031833305c39f458580de01b401a80370e4631dc48585850ae2194463189030ed6306447f4c638b0a167c2b88c9b11ee31dc4858723009e0134028900d159e328425c84c31752305424688eb11ce2e3447984210656206627a8d068b0b31dc48588fb0b0a23fc3b58903104e328425c8fa909862ea446f848d11d6234c47380b108420d542e88f548b0b) (ReplayFast.packedGroup 6 0x16fa878c027074543be2898c54a1db0be43ac856aa1d7109c216842b115543a6150814f0235439e15782ad008943962fb8b76a1c71d0c870c2bb0572011286fc73f0e760aec56850dd875e1e1a86dc2b9191943663e089f6a1af0b4c12150d58d961b3c4a750d3849a08846f450d1883612ac24383a90172009a867d0cf126e175c4e050cf8b92178c49c4f4d938e178c49f403380663d327b1c0331ec53e260198f889e4300cc7904f1f80663c7a000c033000137860198de09bab00cc6ea4dcf8066373a6e3c0331b8d2b460198ad09e5700cc7954db5806636d25adc03316b5352e0198d4a9a8f00cc6a34d438066350a694c0331a512e4e0198b929a6300cc6984cfb806633ea66ac03319a900160198004800f00cc0034de5806637923a0c0330e8132360198c8c8c9700cc3254c5b8066316a5cbc033172d34660198d18918300cc4604bd180662f425dcc03317712c760198b1c958f00cc5634bbd80662ef25ddc03317752a9e0198aa6916f00cc45b4a0b8066282a520c033148128ee0198a3a804f00cc0134029806600a2519c03314650116019804491530a8414d814f115143362fe866721970d8c2e050c980663454002800700361702863c66511a616ec1b18b06a18b17242bd50c38066142c2838044a183109c254845ea17f10ac2168016a17b027c09881331eb21afc22e4775892a1dd285dc7150e2e26fa85cc1c502f542de160821f00e2032c01c8483064a11541a78041014942d6095811aa16709cc70450b18ae621a2857c0331baa1cf4856c1c7044542ae019800710d142a63ae8ddd04953dd601981711e6e16641ed8f74a14f1b9c5259078a14b15a42b683d50839428e510822ca143120c244909f886603227bfc0331efd42760e481c70449426e04d827b19ad42660198601074a0e842648026a12f120c24584b30191425601980071045424e0198dd50c762caa732c033048e16fc73285bca1231c744bd48ef87fa10bc27788ef09ca423e0969012a11b422c242842708660292845c071019134966928c868fb7093c37385cd0da61604412882f149628143e585a30b4a08ac117820704160fb40a181210f221f6a844c6bd0b7e34bc843c1d503093a96752846e956312b455850858066144428a8044a10707f452b826b00e2233a840d08113ba1c344df50818e121c444de507f806600140038820a0fb00cc1a18e6b0b2a16645d983dd038e011283dc2870dfd41e62ec85a49e2f0a1c78b507786aa125c3728c2f08e333e42384a658c0a299283ac0c5049541ce0ff885ca0e300240655013829a404a79cc36d08263ce2837c76512ad41b62f985bca0d7043c150506986c2120a833c48d093e126425089491296251c29b836110ad37fe30b8dfea0cb09644a150638dba08aa830c16b0ad9417e2118772a0bb185c354505b85c60b8473f505983de0c4a82bc1570ad52d7e5af86f6a0ab00cc350869f03de106462d8aa70e89030e0618052a0a702d40295051883a1592827c11300a541363b38952a09705f45e15049895a120a68fc32b1a3d411e0c185bca08b1dcc4418750a0870ffc583504192a6195c4ac503f86aa197468d503d830609c4121503b81623d5281bc32b091e10845fe9037101d40e6195848f0dc210841aa85cb206e203c4198bfd0e92168281bcaf9152615ec3948444a06b18bc68d4eb58066184c20d84c31d6a15941448287004e3d441d48315175934861958d20a0670bf42b650318842123c461502f85b22512816c97d12f224b44bd88e11136256a815c4ef09ca04b408c5029817232ea80ac97d0c6a25e2809c0790231402e019875f1cca1d6a804c5cb0b8e263a803c033000a371a7fdc9530caa25427e9c5a10b9a171c49d4fb7817202a407f4fa19f5a1fba7cac3cf07793d4e05e84849e8f1c4c796cb4f19a53c9e0be82429e1b075c33b4ef3940a36b201ec4210162022c24982511f021f3c3ea8a930f46205422484f100793b2e0198007000a21da762c3a707520f4c1a64e6582a628ca711c025037937fe01281ba9bbb075468a4d8b818e121268ac0331a29226e31a889a8403174c1004d4f84a23e02627c6df189d2e660fe8b988ceb00cc09480448ce719cc02e867499931b4c6644d338daa3bca686c6d30b01340e2ea901299df195468648cd8da22332404c6d51011339e24b8f528d0f0944343452d8dc214b2608c6d518210d4e370835299a318f47864ccf884e34ca63ec5ed18f932863748ddc99331aec64c4c958cd23b2a640c4911f4131fe3668fd298f71b847114c718da6082a634c71d1a9d318e38c8fb698a709b47ca4c4189463b12027c3f9009d30d603c8f2698330c9c1d04c1785d225ea60ac033000a001c6934b7796ee2baa607c079200d2bae0198005000e2baa583c033160d30363d2880a97f70ac46d54bf3831a06ea5f7c26505be090a5f4c5d718352ea613586fc97431fcc1c24b71884e1b0257ac7190e792b6668e84e4953307ec1748242950307d405f8269048d29f605f826f042129860ba859a94bb1f5c668875c93e31b5400e8ad9182127960fa90251f1d242e04582510411241e04f827f0441240e38e86c088d311a42d548ff9efa20ea47dc5f50e0123de127822e91df10bc54048eb84aa322a473c2d90eb9238e2e386cb1b15237e3698d25199d235e16f8bc291a7)) (q (ReplayFast.packedGroup 6 0x1abc3558327066e112c4ca880b003a236a036c18f0dae013436c89d11c1617cc4eb876b00d942de19e84a308bd36be3558daf15f22bfc2be82070e5601b603689dc9b5f1e743d88197032600740ed89951b5e269404580d902b60c426d7ccdf094a0fd46d74fa18dae1b6c4d988a7018a1b644e89139018e42dc4eb91531f42170a87cc6ab1cd942de36b86db1366229c06286d913a244e43b589dd0dae01b60368982982f18ac5eb48a78dae229c0fd8982914f1b5c45386d913a21b6c4d9886106d6122c85b8c1696271aac193833d162542de36d86d713660b7416d8537000d2c4e4e48b13032d3e861b5886094f3073c35248a781061b5c36c89d10db626cc4539075029e0b6c45ac005229614dc14848a78dae1b6c4d986d913a229e488f81111305013636c86d70db622d44d989d1009a229c7d0815722960b948904fa189023e82453c8b50dae1b6436d89b3114e013485b815521f214dc80350f993a207d472ec1831cb942de36b86d9116a274436d89b3114e01347d0c1f5182f092c53cc1831b9d229e36b88b50db626cc0268157114e14dc58348a78dae22d4026852b0db2274436d89b303ea170c2ba8861018a29e2295c1570806075c23fc005000e2182148c0c50866122a026c04d0dae1b6445a89d10db626cc29581f5114e0a444a082670302451c0a980c52272299473285f915ae0db42e1886107fa10c485b42918dae22d436d89b30db22744026829108fe0db456b447f8ae2229c0fa85b70916054c0628239048239942e181d7200e0ff4160821d0b220c944304291831e1b5c45a86db13661b644e8804d03ea1bac14885b70916120c0a980c50472090423f91391cca12ac3114291916a1b5c4e486db13661b644e8804d114e1bbc376852b124e305c4d2851305212b5e16e8ad685231b6c45a86d70a56249c37686ef13661b644e8804d114e272460b89a521d60d941b58fa115de1d1487c829113053e861b584610132218260bc6d70db2274436d89b306ca265400e835106563e841c34ad7960e07d413282db200e091a453c9dd0ed60b7416d89d722962b5c23fc0c50482454c89c85c2809b1b5c36c88b513a21b6c4d981f5114e013456b80c522721b04062847e95af122c2dbc43308ff10c4430404d83ea0dac23f824b0b6e0134430447f83ea031423f91390d81229e36b852b116a1b644e886db13662b5c60b86b703ea45442458483018a454c4eb876b13ba099445351538cce19a4803515183ea16e472e4ad78dae22d429586db13661b644e881f515ae3976132824295af1adc4938c17223e060c35a8d31018a120c11d914d128209840fa8ad713ae1dac4ee88a785822de425188a701492b5e241848d0b7617140568941124e39742f98995119e007404280db15ae1e8260bc0c7156922d660b88b5018e2c6a6f2c54d018e01642dc8de5091610cc02948b5982e0bc436d915113622dfc0a888b512e9454660b82f10db61b644d58ab502aa453c3b589aca29f19943b0514d83ea099c6ac514b86d60db4002801aa293001c00288aaa28f07d4133910ca26f1d6c7cf86b509160db45754c17982e2c6a88fc1831a62122a85ac66b1bb9305e88f8c17226e1c7406281f5228e150c15190b51651451e38e875ea26f1b6489b897aa287450c3b04c178db244dc60b5145826e02928a1c66d0cd6371a7efc3871fbe0e2a8a0c36700ad44fe3b589ce9e4f07d41338f26a26f447c0629123226e44f689c85c306d6005a89dc045068a116289cc575002d44de891911f018a09040c18dc70a961d8289acc4d014a44ce01f8176a26316f40c18b76a25f1c744ba512d9a3a118288fd11f0db61b644d581f504ca449429e9006a25706fc0f951298c0a170288fc6db0db226ac891911f12e9449e1f9836e998312ec842845c8a5714ac36d8cc1017e25d2892c18305de090a891c66f0ce2401a295d1250a56448c660826903ea1b6c123824503060bc400c8b0706d225d46f2cde50862122a892c52b0db21b6c4d58a81224a10c400c51258db21b6c4d5912304d207d470482f105de30542a580bf150214ac2458367003114ae8918cc104d207d436c86db016e0244123824505e22c1c89289ab1f1e10cc2a580830916100429581a1044144968918cc10db602dc0fa8269048e091417782f1160e44944ba452b81ea049c295811ca24b10cc698854b0915448e66091218dae260a660c26903ea1b6436b86db198226cc4e88e09150202fc0c182e71a62448c43084312241448e540826903ea382417381831a6202fc2199121895e121a660c26903ea0ba438e8a99048a382405d80b71356060c68a866f223e151c59482b51981447e174871d0ec54476142816b01f1446e2e482530ded446621086e1191d445e0e681f28e671ccc88b830f02660a7c14d814503fe140c08d511787ba1ccc0e188a500894456143830b061a07ac099804494c717b453151138bfe017a453c6b915d20994453511185c61d72681c65d1a05443e04d821ea21b0604123510b898a07d454080bf1c122aa45b18b06a2130afc15e8044a20f02740225105886a10dc693510396ae2d64264861ea203129c42b4f938a263e4a87fc6d90dba259a87ec71312ed43ce5e890f321f143ee25e8af0a1f31cf439d851b1ba943de13e8b5ca1eb1cfc39d90f38c823752701c5bd1c06) (ReplayFast.packedGroup 6 0xe741c88482a363013437289cca35f26544a089dd139226cc4e8896f06aa15fc8538824a35b20a441a9197235743542c05197935227044c58355189d35468cb8d51136546a636186c5138d469e13d8f58a34b19744e051a38afe27128d0cdbb13ae272c4e189ad2332354432e86cb1a351f6e4e38905139e24fc4b687db12ad467e4848941139227444ac889b12dd46764d689d713964664792519b932627544d889cf19de24928ccc9cb06aa263a6a8c6df1aa1465e3728d50a32b27544ee876913b1464e36586cd133546468c886e90dce26aa8c8c9610dca259a8c7c04d12d61ba44d7518d87a60d1a8c5d0eb1cd546261268253048e3ada835cf7f20d5461e0a6807901a146163158f2ea307273c27a89b6a303010402182ca964b1824592517f83fe0a8a8bec4910a5e26ca50cc437143145ee0b8827904493b4e4218832977b3b4c5de5179809a097c2ea86f6a0471aec2b88487090a0ffc81151778a7614dc23f517587a60f642b7517383ca45c616d8310a2df07c42ff81baa2db0b1c321873c9fb707dc7ed4c058da23012896c6c5183d11a640787cf08d11b762148db11a3a13b236bc5090852350c39d8ad1025604d46d8912d09d9013602686dd0dad45ae63a84450846269a887c0452212443a87fc3d922112dee20d8b7a9d932cc42414e59804a131407f4e0f896e39626a9c483091210c421980168daf383c4b48d530dae25bc87f8ec922d31dac4b651678d7a08828b2d0eb09523f9289bc16d044944be29c8760a253027c86051118ae217e42de50e586ca44a2707c6d70dba01344b78d5321fe199470786b5161a1d7488882e11d6d383e36e804d1aa61b5c4b790ff0cca383c8a78b8505c63adc1b68b610b8617fc0c24e0f8dba01346a986d712de15342a58eb718d2256a6f2c1d303091b662a686d88eaf038484546db8aea220236cc54b1a29013636d804d0db21d5c6f28e0e9ef315c48724e598ae217dc83e4e0f9c1e19bc338914905e23de2707c75d0eb60bbc178853d229137963ab86db225e01323abc6d9009a383c35a86b70d721d5c45a82ef05e21d5489b82411cb122d63b088b50496379488f47578d6a15342a587570ea62bac401c54d0a9645940c188030d7a2a8c2e148038306200a8b2c1fd000a060c83a4e0f8a72383a8b1c0190495383e586875f05d20bbc178907e8db31b6436d89ab1c1e01328b0c0bf095e1f842448ba50eb60bc4519515f98aa1cfc1628ad0a2bb02fc8adc26f0491456638a91578cda1d72834c4a520d1454617782f1000d44f622f8bb3014543e6302835f13e943463028b12a19714f452c50918e2a1b0272cc5b710060bbc3aa914b0b85383e848889897b339642254b138cde432a55fc0bb04912a8e1b5801a916b031c89148038b6e092c83a912322791bbe24f849b122916de1788ff6809b1b5c36d89b30b6e0132107c571041d14ae57f8c1080db0dac2e1404d8dae1b644e886db13660134036852b0dde2a8c06281fd1006236c055803f025e04d455f81f3061e0b7445a4abf83fa060c16d90749547029c05480bf1c9612bc0b58041026e121454ec56f0a6e1072377c52b00da1bbc36b86d913a21b6c4d9804d153a029c0548e4b04de05ac6548135062607c40154a9d810a1abc00480c503fa200c055803f11b62a741b285fd21a12a764ca89a512b225040ba9001139215c42f988c691170b4c14e480383fa0314725826f1952443401546f185ba0b6c8a546ed830209b42ff8a9c8a571b5c36c89d10db626cc29580bf1c962afc1378ca906d600ac726910c8a571b6c36b89b3094601b436c89d1009a14ac376818104da200c378800906d6028c24185bf008204bc09b85370bfe10742b746f19c9a1bc2401c6bd0aea1bc612380c510c11bb602686db0dae26cc36c89d100da14ac25180850de21bb44ac888b0d6a15d42b8886117b22774289873b08b20f6c401488b8dae249c02686db13661b644e8806d0a5626544a0801d0946021437886ef0dda25643558b13111617cc4e4820b21f233243e380ad0f621fbc50b848718fa15f41a885af03b618a47078388911725042958995124e3a0c251808512b22d848a885bf06a2222c4ee8aa31c162f6635589c91b8a2f62551c01d010a1aac193838715461fba445c88b130545460c18d151b9e362a589c6d7124e013436d89b30db22744036852b132a250400e84a3010a1bc437786ed0dd6275c3b589dd0a261164193915122ae060c5898dcf10c2031424251578b7e16f41a8836d06d60e1c33c8e4d0fea0b6c8aac7a51d0a092a8a8c6230b1a0d1485bcaa70e8914ae1b28a7719be031c0628537200e44e471b80a303060b6c53285bf0b8600fc097830f0bfa3e9a036c6d70db2274436d89b300da25040c0852b188227743b589d7094617fc0f88bcb1c3a00a45328fa194ee36be0629138953b39941f7452b8dae1b644e8806d12821b6c4d989a50a56393443080c511b709b488648a79e42260a295c6d70db227440c086ef009a256436d89b30aea0dac53285c30b7e26542fc85ff1392275c453848b0a560032453c32b0d5e1aac05f892701162a74603406d8de21bbc376804d0dae256436c89d10db626cc0c788a7015a02fc06380c52272249c0138fa1048208ec0c18d151a6221846d789c9216e269404588db00d944863b589d691b7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d242e1924f87ee15aa924c3c90b0e492c92451fd89ca34741e6831707e247f41a3524da212088a925c435086e2082924c71b0a6601fa920c1cb008948ee4ca848f136538c64ca89d7136627441aa84211c6148e636386c3134548de0fa9025048d48864cb895f130a267448b91e7133d138e4ee86df139d01fe36084e909ca01fc31143c989c610a48f183c90e3e1b7408b828f021e1d0c31184e505aa0b6491092338972488e418845ca44314c4910847ea3ef19743a848b18a661392311cd1d062e015a1e4cc2d09c6478c21491f711620f241798da500ba074c911852f2466448425c845d238a1b7435a85c30dfe0a1c8d0839b0c3d0f268f182db0c463c4429883c8a3df07d411050d5a1aa48da57dcafb1c5d188e16d91e308523c448d691ef073a12ec3118eab09ca139c35c922711b6186a8f7d1e3179e46be68e83f10ac946b625192349d5301c47c74e738ed225f25e7c4292472139a458d1f72406138c8f182cd064e171473982f300ba075c0e981cf24461a9491885210a5e0e6c1e9855b1aae48ec7548615116202146fb8b01235e32c48d690d5110a1d448d291ab105e1f2c5e7865d12a13aa627191e323ee39cc179805d03ae074c91181cf246214bc352839b2476355c2ad84070a42480c16683270b8a1884754831323de47949209245248f27144ec8991135e273481fc62f207d49163b28980a48347946ab89db24864902754cd57049a09e414291e5248232c43b291a31322248c7898ea8996325b44ab89b1139e249432e8d4f19621d42921c96f04a62562920c9b3132a276c8fa84951d5148ee214922f0dba48e68e2845c9ce747dc27191e305b63c4490884e31e220b6c8fb91e308520c9c2e28ecd1d56139427386b9238a3b5c739848d0976481491c862103e209b491d856b0d4a0be4329821f23ca48fc920895713b2273c49289930b462a1c8bc52418eca25fa91fc9c913ba26cc4ca8dc513a248f61aa8d1aa4770f4c2098007069148e627292390ad63d2417f80050cce1a9291cc6b50d22104c5755237938e1b4c4ab5235890a215c8039141818a4502919c391245548c62ab86a4a45f1ad42fe922ea3c7016c8f1522389c610a402e805903ae074c68e84e509ce1ad48e2845d073a488c25c84a30c3648be2e1922b862a0dba913c0790195488e271842900b2471422e839d091a1ad40e781d303ae47dc19385c50972128c3529205080e0f4c2b1834900120c5408c85c3025618841898aaf049a479475491f51302468e3b291a29d5320b450b87f310d61bdc4c889af1d52273290fc65d139d47de29984e30e361b740a791c5085213941e68317069215de1ce845c89c7138c8e58576a3af108464451cb8e3e1cea2bbd1f709c62f548e582d92446487c9138577242e475a446c6031119475e8c983270b8a0d341a580430c0218640bb91cf1b4e475c3ed85310ece0014005457785b2488c9138bd52396485c1a586010aee48ac916c437244948ae0fd92298e3e1b02913c71f17aa28642728435244b21dc7b08860a43f138c8fb92230e3e2f548e58613069610d490f8006a4470b645ea91cb243b484490e52219d961d94855521d8e3e2f5450c84e523f710d443b91fb10c10f2623f8007000a0f2485551f785aa138a58cc9d723ea26cc4e88995104a292c61744e3a3ee138c58c521383ea2de258ccbd52396484c179921d1632486490fc53109c948768f88bd509da1afc21a84370696005c00c839d2342091a271c71709c5484e5ea921b1632484a90dc54709ca486621a843700ad484e29984e689c747c4909814f23e60e7427185649633001c0028b190699484e38d91f717aa139c0ab82f3242648641ce8cdaa43347dc5ea84e702ae0d2c90bc531000d48561aa9118a4271c6c0ab92118a62001c002847f1d9647ee3b28868a3ef47ec39d91f6a41f1b4436389c4a41b1c3c4c15205809a48144ed5209809a273436f89daa3ef47ec8fb9208a417108479951c580e64712904cbd523fe13942999207a3922602902c6e1135d480e3858980a3ff10d421b8054a3f7074c0eb805923e247ac19386b50e361c5c2e191fb23ee0b6c8ff85210a5e40dc1ce92018dfe468617e856ea06f464c2e2861f050e1bfc26391e923421d9c4e489a5132a274481b89b2a3ff47c45ea84e723e647f61ce85649d73271c75c89d4a3f71c5c38d9195a3ee44868ca912113b647e63b389d2a3ef075c0e791f10d4947d66df89dca3e70d2c1a78009163147c61cd83d3069d47be0e781d722120f4c35251ed82ee088a8f5c391062a0d2a8e7d1cf12de1b9c4e851e99326273c4d889d5124a479c4b64da39396263c4b489211b4626b2890c7652241479e0589076a3cb479436186cf12a947964ec86c912ad478e0ab814f1a3a139a8f0c8291fe1477e0b48044a3b336ec8ec89c6a3bb0134371896aa3b714bc6ab51d98c5627528ebc9dd13a2275c6df8825149628228e8c70b23a1475636186cd1341474e6d991d18e1e27728e7c6df0dc6259a8e6c20112dd45f68be89a4a327464c4e386d11345472e0ab814f09cf139c35b84eaa393260c8e3c76712f947160948118a38735444d989d1162e26528e0c951129630bc4a351bf81f603f409780a8a36301348d889aea37b267c21089aca37710bc24151b9a21246de132821ca36b25d42108972a367) (ReplayFast.packedGroup 6 0x3aac1a484e700820f4c809824b048a069c31085b30b62060c00c840502260012958ceab06920f6427252af80fe4ab638d8da0a55714245d652a98cda4a9e0f486a4a54b001408c52918a664a342b24eb989ca15dc02d8d1c840b079c352407f840a1c7c03f8435062e0c6c75c82d5000e14c494852a39396263c49d89ad12d246f474b8920a543195c32e89ca851f0a3c4ac529f8a62101294dc83324c90a3e4e8899513ae25bc4d9894106aa19545d1407f851e01fc1ec929b0b0e164427f8e9ca53701fc946c3d909fe0d32924c1f702f10a3e102807f24920a3c1c8ca0b05730ae46a1428f8722081438f84351d720c6c18b828f251a4482949c1cf03954a3621a871f253e4a42147d2490b22081438f8391086a3ae418a831700fe0f642828045251a10d438f84ef051e072c34e9292a49301fc102929b040a492416c9120a53f0bac2a38006a53b2594129894ea49301fc27f9249040a01fc94dca0b05721c7c39e5249840a0e4418b831b086a1c7c9249291a52213ba94ccb4518354a566ed92970eca268c94a89b0a52f26944d99295a4de485a949c1cb14f21a4c2028006a5230a549145249840a0e4418b831523e24a440ab85312492001a948c2eb05da001c2a3866b08094a3e156927383de072a1c8c07f09fe0e4275cc1571d7147e60fb91f8872301fc5d68bb70c120e44939528982a6401a943c28d06250e4616c820485eb087411281f901490816102859100fe0f6416683910a42055c94383372512483494786070bea183c015852f1aa214c428285550a0615440038045039e072c88482db05ea260c4be8ff30ece32c2947d289250e0e4403f85032242055c946c5310aa629e4003528b8a0a0112944c53307214a1e03f84ff072201fc10285910b0e0f645db8e9d0c1214cc9395283934610844d851fb83f232ea1c8c07f0722002421a831723f613bc38d87172506481a942c223043a09a40525283872210d418b807f001247ec27787170e360814303925aa5031d944d989591282269412e9216a4ff1d944c1527d85f215b293dc1370272088a8edc05b23b547be13391eea4f3031400b527792ea49d60588912a38347044a951bb932626c44e78c2f13a937e6884917a872301fc27f82050b22161c03f83d90b8a2edc6fc8e9d07220e6c2fb8609237649ce2819120a4e31b243638948a37307d48dc526f893e124448c51bb8a0646ea90bc6c716be31d28ddc3d91d3a14148dd9217086e418405252178e363ae48e284ef1a3a0ff43ad51bba37613c416f9216a4db25d42488972a42f46c4166856d05fa05ac17c822524d2485c93089a3136225b44ab803d124949863b5899f124246f45f58952a42f26844d7896b12aa00f4491520184d247ba102c07f09fe08128f5d109043d29e60eb8a78a3b701741795195a352271436589d89d73016c0a78d1d09dd081603f850304092d4e4d089c5135e1084683420580fe0f641a78bad23e22f541939201040a055c90b85212406464c16685c52492184c3008983232a471c4ea8eb916a6273a8cac2db23b5081603f83d917aa47ac8f88bad069e0e749009195040a184c300867324c1081621a800923f613bc241920122421ae400485fd0c2e498433d805b05e615b483082fd04094986202800724bb05242b6519580fe0f641a7839d23e246542b682fd0dfd49260eb81cf0d4a44828cacbd500fe2eb48ca9201801247ec21a871b0a6613ba8fdc12d029e04628fccf7f0445467e8cf89d68aef10a427284e91d5647142bb51e38d921b144a743c993b647e44ec407f80fe1c7c39d83c900fe1c7c2c391e308521b7414a86c0a3c70f242c8807f2402478c8fd86070c1a0f346e682d9244a10d400385310c4547ee1e4859100fe48048f182d924221c7c50c91fb0c471c7c50c862309c9480638f805d039e47fc68e8dcd09da0154147810f067649026e6c71f086e3732035c71f00d501fe61691e30792492403f8343068a49843038f1105e6017420e84b924013eae1aa8cd2998f44240fc8cc695133bd40224a6f86aa2a248bc42919322273449e89af12461974537407fa4920f242c885870b8a0a4493086070bea183c306920300fe3eac934852f24cd3eae29091e305e6017468e91ff04fa4974884833b1602015424681f91f560244297922123d238c43b391bd2339499660d89ce80ff478c179805d166234748ff807f09ce1ae48e28fab24ca49aa5d1c24f174549ae934920324cd49a693489a30daa255a934c6cf0d9a2522933d1b512b625ec496820112f949962458483096a30d2931c97f24bf1d9492f5261a492496a92fc9a31362273c4c984211a05497610e82250d724714276525b93064946922897ea44f21ac50f8fb39f6625ea8a0c04d23ba276a148c2db23c60f24148860d079a496c2fa860f030e09c4306858709ce450466d84c7244e091c35f86b900fd45062179251095a4502148c2db23c60a4492dc53120fd492e33c8aea8523492c16d924923c60f2414891210c121f441e98413000e0d1a92cc5f32241495e24a84911309495691d89a485230f2416d92490522495489043cd879a0c5c1a35141890a45048dd52558792478c2c3807f0d720b6c304860b24a2104c2b582ff02d20bf43528f8f07fa494e80984e6a4a3401c598848a8523478c2c3914b0522122c31190070482)) (q (ReplayFast.packedGroup 6 0x44a871c1130e3e0d048718609086e3e0a958c1f723fd3f1e0fb82ab234d3ca61a291f89b4310a422e931901321c7c7e38eab25623a246d08f289f8f07dc38f833f1f8d4c660fb871f068a3f1a982c6f9098e31327c1cf8310d14c0e089807f25d31c7c96dc1f71ec94af608a853509cd46be4af86cd12d93ca602a9210833f07dc1558f29033d3f1e7bf829a822703bc95e81129b7b4c0c06543858d720e12089c113255e36f42fd92069c63060c1214dbd822638c425c80ef255e0c9c2e286ff04fa43544c08fc71b7938c607792af02260d2c3099206998f0e7458040ef81de1c5c36b80ef0e2e044c3068bb70e7515062d189aa89c338c44d240ef81de13fc0778429022618342fa8cc7097211749748f11235e13842a0809319751506741854109cd46be21484b908ba18342fa86071bee3a0c96d91af09cd4b065cc92c09b47263c4d689531242125c6d152e988524b1c36e8d1d00b64712270c04f09c24402663c0ef068a164466388208a8315142a0908b06e2121a5e7c41d00b60fd45e751ff8b0e1b02077c1130c1a16442c3807f1d3a2edc1e68041008603bc35b86b923fe460498292e924d717d4307860724d5466e37f8565051214848cd53058c1e181c1388243222e0c2a974c4ad0a5e494a8ffc0ef0d720f4c30683cd176e183c2fa86070b2209f411091ff19d64c0497d91c525d1494e9298484a5d3139c96dc52124c547fe13e92e913c903be1e98043008218341e68bb70b0e0e1407792daa33747a48cd919d8ece46f28cdd19b24421d9c4c789ad091e4672077c60d079a0e1430786070b2209f411092c7086e02945ac80ef062247fc0f95301898e2c02974c27d04422b6c0728b00a5b71b0493483850c0e17d4901860f085e10dc933930125d24b6a980c6f925814ba696092ed04ee01f2816d02d1289498e4b8897b12fa25d448991e712b5343e111821d050602921c2c6bf09da3a246874113870a140c1c28113255e448427f8609176d49866638868a44f120c1a88c4e8efb1df440051fd8e361d7a869d26115b90e1661683849d7710bc29784e4870b47f408985c526024c1430485f30c160e1475d930b12fe491460fd20913b627444a0899512de26cc97e8257092a0d5460f4ebb870a044c982860b0be6182498091fd0b22171493191d5079a0d1c02092090a5e139c8e290131a1e2bf4246897f21a6489c37b4c1fa5d2307a73cc421169d0e1608993050be6182c304930100fe0e14985852f068e01041e6842f09ce404c687848b04960dc45f3c05d030d0e168fe8113260a01fc9318345085217cc904860b0c1216442c383270b8a46e45f3899113b60e142468f1308ba248c04e826f02d639e466a4385939a26bc4c88355189e20e43f98291070a12ec0b58eba97cf479490489830eca273c4d8893f1326255c32e849504ba0d545f353178d3a0c4295cd2b91e2612644c3531589763f92931c113260a18241a383d323fa17cc4c187d10a42498a989cd15200e0922988c65d12f54c3e242930d87fe0dc2985c52f09462f3c68e83f910ad4c26110830104454bd61368b9925e94c0602d8d1d26014c1e43591c3943e470a982d1fd22414c0e0aa814d09cd4c0629a93009cab39544d252fb8a6a4bec2735301a09e139a97fc55b061d4bf64ed86c313b94bee0a2856aa5f3027466052f783c2072a97ac01700320032979c1f504ce0872978c1c105954bbe4d585ab123d4bb635f9162a3fb4bb48fe526fa4de26bc4d08493124549be93789970932245a976c54900b61c6c68e84e5086e014a8fec07f23fa10a438d853325ca1392975c9fb10c50e0e0958382a5d321ac50f9078a5cf25745fe8966a3fb1c6c03f853323fa10dc3b191ff25ce13ac1fe907ea5cf04640208127068e0e741cd8566a3fb14cc38d91fc954b04d455251d5a3aa48e44ec52e59a3a4b442a38760a5c71b144cd4113a57a044a970c27904414b7e129825f12213d860028ecb1ec211fa56ec9b11346255c56e8924916307f40294113822622c435b8429086e2eb41a6834b23e22f54020839d25b64b762999120a5b713ac2b3814502314b6603c80169163044c4589120a5af05b410e52d580e2005a946c76712d13ae62108f2e91634a34458871b0a663ae2969c6710eb94b461fe8d1c91631c6c5d68bd511614b3e4e486c513b54b364e286d312a94b2e0b18f40a593121c0388cbaa58f139495f84eca58b47141114113a55e044c35b8429175a1cec92d52c380a60462960c01704893ece4198fb2a57f05448e2411382264af69558c2c82274abc19385c5022627f62fe898313fa4aee4e289d9139a4a9e94c857e93fb49144c14113a55e044c29792050a6214d419385c506920f4c95385ff040a07c4352865313021d948d18991139a26bc4fe8824994f329c3a852b99232125448a4205a40a465491f847f0ca60812953c5350c424844917c669254d47d69029195132a276c4d991f5128225bc24a8a1704ae29c26e3c6b9245e00146e38d15049548be3348183245d3f1e4128a4b1f652b9635c901e8227044c958928d2569069e07f8ae51f8e03ea089d28d255e01fc19385c5256a3aac1a4834b02260f4c0d3848d0976494495bd141232a276c4b791f5124e285c12c8a70a56b0e741cd85649b7b36f44bc52b3831207620d3c4e70ace05145e741138d72) (ReplayFast.packedGroup 6 0x4824278807f064e17140f790e71e920c2c0358fef049a49bc19c82910eca40de4d1921713613d260f790e7061e0c2c0b5828c9b7b104c94f4d3d8cd61d82663c355214e218a626d0e7053530b600d80170911135e0f790e70395044e10283d9022610ec26b8bcf8bea18041a744d780fe4ab426b44718dca11c226bc20507b2044c21d8ba100fe2f3c1a7834d0c32135a5e7c113040a0f6421d8ba100fe161c2c8860f1d3a135e2a88505264a011433984d69743181c309834e90bb439c14f4471967e0d5423844d99a7a2524368894e89af078466d92b2822708142818112835f07d49424113a5ba14bc299820507b21414022855502264c9429a843b0636002426c84d709e201fc19385c503c606bc98e8311221209345fa826f24a20ce20d7c20507b2044c99285530a0a01140f186a50cd214d40d7443b89fe08121c8d20f25c6268219cd205252e276a089c20502260ce41c892aa86730f6427f834d068e182496e420580fe21740048435062e0c541028c2d0876313419c84e50d721c1c31184e71e9215ac824839b07a610748f8805b00ba16442fa860f1742061c93492670496090c13b8dbc8673313418b84350c4600247a48335067212e45e78566989b0c5c21a862309ce181c3098c4d23e647c497d4c4d862e10d40048f49097215a221dc07f255a10ea418c28324c510ee919843b10ba081403f8831264a148418b8435001214bc6269037073a18646638cdb241540de02c8327069e47cc02084ed070a466c301931f206d466e021861f02ee40f48cd920b9aae480c4c1920b12f9466e9828b00989b14bc418932500ba148418b8435001217142c883370bea183c19d84e1083a313427686b9265649ac982919aa65709c466d8f8f098e36f26e0c27d043931366e08c4d024e1be42b74831a64a017419a8339083a12e4418856ea64f100c33c53258a6214d400352f7a5ee05e430f8333247d48ce42e8317086a1c7c276810f1d1210ec102807f255a14c4297800724660a1c0f283110ab241ea919d23325ee464c18d83270b8a4c9c72a9324a65305ac4935327a5b648cc8e8831b1022355c97b919323b20c9c2e2932724171d9c4d1893f1362271c9058956a64f46f479789c2a64b27746df8a1723a220446ab8794a5ef164419d923fa1ce4bdc0225233801248ca911c1e9061d484635c8244989b0e0c6e0443b985a217418b853500fe081495685fb0a5e185430986070a4210d400485c52422488c8f9834f09da010c35c817708761be42638559189a460498e443b869e0c9c21d9174a44710d400484b908ba20c42b7869d244510ee8e88d5102d610ea418c435001211740978830887710ec4c15223954a20c2908c85d062e14d429880070a5e01fc10292ad0bf6184c3038435064e171438f84ed021e48442ac92232326156c8e88d510a4207a40b586a50ca610ec91f5215a07e261c24e8918a07f123c24989148877464c90a92c50b0220944168bf7153e40fc210843b087e261c44a8918a58b262c4cd849d123948568c992150b0220945258bf7207e108460d89aaa42b262c4cd89a9242a2702911c0092445484618b84350e3e13b429a831b0d820a4c98e420590ba081418b843509ca1c6c38b862324b547d635c8267043d371e0f8826d06112e8615492c493fb18bc4bc420590ba0c5c21a80092422081438b84ed1d120aa43a24205a422148442e83270b8a4b74992871b0a5e4c9c4fe852125ba1c6c29793270a6a14c403f83270b8a08142ff8dc724a247d2102d195240a1714310932913b627744ca89b313a236fc1028355092a20b42038ba0a65349147c153278b8a0cdc19e85f31306497e92f89cd132226844d7865d23ad4c9696e921110ba0c5c21a800900fe13b47448dc10552049c98e5323810a4932990c9a1084226ba98fc6b920954c76298830f03d2001a908c71f0e7648428ebc355091e475a908c85d062e1c7c21a84ed021e3a2403f92dd0a6648440f481af245e0f4c2ad90e7061d06be98f91950a6614bc902921125ba07a429083270b8a06bc8f886a50ca64c74199923f24be3e0a98ed2dd0e3e01fc022834f21ce4c7430b9302835f4c7c299921125ba07a403f83350672188402290e7263a06bc185531f8a66164419d8045263b484487392f6a6374bdc981d24905354af615692f6a07f268c4cb8985207e2672957c42117f9491e1fa84030d493e0e8ca924690bb044c7c1862300fe4ab4089871f255e1cec7168dcd26060c9c42e44e1a4aa138242ec5c510ba21dc43087670d9e002c30386130bf614bc423885f1aa2349c81f88aaa55f3e0c089871f0c4638b46e68e8900aa14cc39d9210a45b093c00e80b110e948761ff84030b853e0e089871f0e7610a47c192af243a0d2c309922ca43b044c38f873b1f0610a48e5860d0c0e4c0c2e2921c993b49a48dd8c9d15b947364eb91cd12814a464e5876713a148762149269086e10bc20f885f10ee4414455800b06aa1b943858f2ca39717d4300834a9f07044c38f873b02263e0c8e58429086e0154029921ca39710a41a5839d23e24a428c4c05500ae014c92550e393aa195c4ee4f83886e438c2f991cb1f05438e21b842f08521afc20f9303022617148d890e3079a472c8f292bd10d2228442e801910be005c02a887700ae22ac247918926333f6437b51cba396))) (q (q (ReplayFast.packedGroup 6 0xe1a205c15d01bd0ce62508495093624944d889a30a5e13fc19c43c784ba0984487406b80d6496a1c3c38707120f1c20550ab925a095c4ad50378b1a03ba80ed0e7111501ae0359120983f0ab414d406b80d6182c304863f0c7a192c34c8697021e439c80e888b183e36c60fb82a0911707ec4454c1fa1ce043c81b815705aa307c21490c309da36c400383bc983f14842e2852f24be307a80ec10f203a2e84274842f0fa140de185830f02ca0a3280ed0c317a50816102921a944f151c513500d93260d544d84fff8cd61a92035c06b0a061cea7f4c1ff203901ae03591209f9b10d47bbc4e909ca043c1dc80449ed3334c4ea4f499836272a687cba1073f15ac1cf856897eb09ec8874bd5800a42aa5e7c007000a452424a885e974707ec7b44ba18a024a2a5c1c4af20c12d4e027848a89af001c8038ffe80d71824305807f0b8a01ac29084d713b614c4297853508fe307c17281e903f62d4c20f8e5509fe116423084bb0ab20c3c1558f3a96a727444ca89b3092a2ff48e18812965b0b4c8ad44d780d614848e88609241201fc2e284d7165a2d4c4e68991135e197459f8a1f110e1d4492f82cd09fe14c429a82ab085227e422c81170ab2488c8554b538a42497c3b284ff0a6214d4155842908b23b2c2ac8b4385aa488a596c4d700d614848e886090c16482403f85c523ca497c2148b2d139a24f44c889d912aa26bc32e8b3f10662bfc42184ff08b2118425d80851d06248c276825b04120eb43958626965b1714904852124be01fc5968765139e24fc4c989571362197412e835525d62942596c429091a21c627f84588f77123c67b44d78a5e01aa1f2c1ff16590a563c887bb03bd01ae03584290c12182c33e920900fe171427f8aad1432139422c8461091a12ec25180851d060a5426b890913a225044ca89b325fa249c1aa8261003a1bdc435886d0fe2287c3d18389070e168406d83e5078e02bc438840a89af0214304860b241217143b289cf127e264c4d889250cba0d54130801d167e20e43d187f316850a56858859b02e619d41dc8868840b0eec02b419f8776001a035c6090c1617141028a1900d61f4420c84131a56043c022819f052901ae1028a190c1210bc75d833909d2013c245811900d630d221dc76524c9067e0b9819e873b093c4f84339895e3b82102c6090c1617142808505008a081414a817309ad0a5614a82cd05a6307c92f8749067241bc4aa433986721d946f489cf132625b47bb89b08673273449e8991135e25ac1aa8ba2840b14042828045085e081218bc41320650a568738ccd1e91081610281f702e649340cf8117117601c47e684ee840b10bc2808505008a1824305820509062bf402784ef022e046403586c1052a3d22102c5010a0a01140f790e71d3a157c25782d3250d04662b980168227313c4e6407f81de01fc10283d909fe2f3a03fc11300fe47f408c4291886a001c08a84ee82330814281843b023208141ec80ef069e17f48904119a4b203be102850300fe4ab4089843b040a0f64077834f069a10d408c91b30c322e841ce829119b62c049054291887608141ec80ef069e046430c8ba1069a10d48f88bd51db2044c03f871f09de141408a8673080a001c96d92f68233046438d871f24b5046621d80ef040a0f641a6843500120d3c1ce91f117aa044c2778505023201fc10283d9087603bc1a6843502260a445d291b10a0a01145ea84ef23260d3c1ce91f109e20c9c2e28115062e18748ec90e7034641840f5830b24de093413c8339138a27644d7870b1d710ce65af90d2862f34f45c18006852308141ec843b01de0d3421a81130a0a2f542778009069e0e748f88291023304640a2856c85234484148820507b210ec07781130a0a0114904834f073a47c4278807f064e171430b90e720c207bc937830b049a0ce418b8265252a4aea5a2cc1b168a468a18bd20916a64a0481b4291840a0f6421d80ef201a2f541a68113069e0e748f88ed900d6122421a84ef20c230d2077c2050a062fd4307820507b210ec5d0829101de0c5421a80090b22044c03f9049062e1c1c35c85051fd2498c8848d0ea4c7183c93492669fd309c466d82430abe3fa40c35233828e429218bc20507b2044c21d829101de10d418b833717ea2e84004807f09de04b408c804500b6051485286f9061a070418851f38d9a25ca5fac2050a062fd27f7caa926252fd65fa871b0522496a74ec5050abe3bec0224bf582262fd403f875e97eb448414880ef062e10d40898009040a10ec18a85910b0e01fc2e2920909de04b408c814500b2016c1ec804523aa0c9c33d8e9d03de0c440e5824d2212260c4bf8bf504de49bc37b886515261d9456e4e9d87b204b402290130912157477a4291822601fc38f875f0521136e38f86bf09b60a8a64ec04d139a1b9c4b5429185221c7c2c885870876044c10283d9064e3fbc307860d1d3a0f340048435062a2044277812d022a466c281812d001202a4339802b0b8a4744824918724d248fc0038405080e15742b080f7254632743b392911caa47328cdcf7f03ee343a64ec9a3193a40fc4d84fef840a140c14891208573158418742918e3e044c03f86070ebe1c7c21d8113040a0f6430483cd068e10d4277812d008a4ac415c843b040a0f6438f8609079a044c1a3843509de04b42c380450c16) (ReplayFast.packedGroup 6 0x26bc5a2899106aa044c9288832968b273430b893d0c5e25fc2e282ab16a12cce21d822913b201ac4e292090b8a2ccc4bf89cd0cba271431789910e121c7c15690e7168a2e8420c89a10fa20cac75d91a3075a3502601c2ad21ce2e8455d4b3393b2273430b926b127a26843178b3312fd1de61db877907bd2cce15282ad0556343c4aa816b18c2248c417808b04b62cca21dc06b0452273490485c50876300c290852f0a6214d44d78bd503d232843108991260a248c789865d08e202b40588c5312d5328629a853117aa07a429789af09fe185c20d84b70ade05ac4bf89cd124624f42e2871f194236841858ccd0519300e21d84ff04522764384806b138a273490485c524d618844c881f1260a18bc32e8b450e3e3fac4d78f83167e0c9c4198fc3108628d41d684e7238a4bdc7414b45932213fc21489cd09ca4ccc1d689af0c4e3b4c59f443b84522764384806b232a27144e692090b8a18bc32e843b0a4214bc298853524be2f5430b841b03d225fc4d0852f135e10842988521139a1714959830f02d649bc64483511eee0c9c797443b8452273403589c513b226842e2843b13220cac5a2443b80d608a44e29195241210ec4bf44eb89ca300c27547798d16101221dc617127a106c4e689d90c5e268438485c50e3e10ec1cf856502d612ac49189af1942108466289551896318221dc617127a276431789a1139a17142788ba103de10ec4d78d1902d6248c650877912aa324454dca9b18c1328616682d312d609546504d1986260c3c5bd824d059a0b4c491896b1943306c05890a288772e842828617127a106c4e685c5095615b4830816308762d464aa8a19a532318221dc617004e1c7c0fb843b183e071c7f482fd265510ee38f807f1dea0e8c519829a845310ec11483398e2e14245e8873b163a346409586dd1f8508a621d876500d648242e29195139e271c5a8862113260ce450c85210a5e14c429a89b11d960d548e8921f167e11c44fd8a1f015a218c4438c530dee1d44114896c943328643b29209087601ac8ca89c716a2264c19c85c5243e32844c04feb89fe4ccc25187e10ad2051c8354ca1932613fc4e7871f21ce0aac999841912ae26c42b58b3f02d6287c492886b22f128663b29209087601ac8ca89c716a2264c19c862103e2273c2e29305124a2864290852f0a6214d44d88ecb06aa32847f5830a9943093413686f712da218c5a38ca094331d940359209087646544e38b510c42487c50c8980a0d713fc21484a32616116250cd1d103e24c1449289930672273c27f84290b8a1c7c99984e513620eb459f8833143e210c43586270dee45e4314824d12ae0c2c3fe8a1920d52d464e784ff0b8a185c935841b096e24fc297856f136205ac492826109321bdc432886315f22d4407783511eed10ee45b843a9eef15640b590f0887710ec290806b07221d9490485c5139e271c4d1852f0a6214d44d88ecb092210840f491d1243e497c644861708360d4449f915b1eee260421084910556255c12e8eeea2b71d947f5c2d513013dde2e2830f061615640b5824d004e1bdc95883a29a83189c4208824887722dc21d4d2b8c860b0c3a2443b8eca10ec4c04a19883201fc1ef86a514f20edc33d443b8eca10ec38f8a192672185c7f58d2b08321f442178f7710ed34ae38f8045021e350469583f109cd3fae3b293390c2e264c19c81f108761c7c03589c7139e0e442e282ad260a474490f8feb0c521a5c97587d1104a3aec420915a9fd707c449289a325c6255c7f59178a6731d9403589c7139e268c21d839124121714310893f08360e7c2b2816b091a12ac49289b104c244b4432842123a21dca21dc50308761d9429885350a022e842aa81ef1d964cde4c09245a1ce0b54187443b8a0610ea7dfd26708832be457f8440887749143b2843b0a0601ac31084f10722273c4e38993134614045d081f10672439c1959305005224945aa8957265e11cc1698fbe96ab45e40458b5510c911ce13c816d036510ee281861700d61d941c885c5127e273c4e389a308e61234262892504c210ec543912c88e7106c4e78617127e17148308027124a098424f912d10ca21ac57c8a1f01de11cc627533588521162999c4ff1d763aac27f842909461162998c06700c223b41aa8388a65b07b4996532f83e209e4884830aa65b09e415e830aa657029411247fd856605b40fb821c803f1dfc3fe801f1fbd4b8e15992e2a63b015c1de4d41974215942b58167024e35042655305850a4bf60b58312a5ef058c55752eb939e264c4d1832b218941ae0fb906b00894b8e0b681caa577093c47f52b385aa0b5c5ea52b1944a03ba84ac00521294aae02281691a1d32de28083de90e310a425b887081df17141938cb701dd368621484b709fe116419a8da08c730cb431c857aa5471c5c28190f4a53f49444325297a4a2499a94ac16b16f54a2e1588744a50f02148075285883612ac2b252819f8612fc741526b89fe3b32933c8331835494657c806880d701ac9288a38a4c702b406e525180d61c5c38f9250a4b703141ae801a8ddf1bbc48b84a11309496656b8244a4371064022520b92e2126c4b9406b972e01aa8fec17314161d0a8e1c05b0a6a34aa8adc3ad0c4d434e05b8016a187026c112439989160e6424250b19292094c4af47ffa0c2249a1c3c7710ffe)) (q (ReplayFast.packedGroup 6 0x184c2e288cd085e41241a88973130225c44bc832b239e18bc2bf8d1b104a19745258db8919b3ddc4665035865646aa466d1cf11993f2e00480c8919b261c4d8899713523afc46641238246112a57ec4ad085e2bf4241804f211d3dde2328d512406464c4c1931112e22cfc4198fcb12e53afe32e89b2944f46944e4481f80b6010428083b709d50e6638d875b0d1601fc40f81450e361d6c3368653144e0e643af86070c2617148c98f771d7e0bc48a88c1522920014372885f108e22841aa832b20693dde30391930ca6480c30985c523523ddc4bd51a9a322194c4c389b1132e26a4466c5410c5e0cac46688329eef46448da8795143e2cfc4b84d47837e07141874b5f8922267a4f6c49116be3202154c4290a12351a0a2c14500d627b4154445b8e361d6c22d875e96a71914286873a93db01ac5a9814580d61c6c4f6814513da01ac9838f770c4240dc40f49ed80d625fc98393291eee0e642e2897b23aa480c4ba804d12e646d4855849113d93dde7bb93070c16185c03584290e3613fc2728eab103d23be38d88ef0ec1207e27f84290e362e1440f86910cd6456a7bbc97f260e182c8d4861700d60e640269203130246d46258f768247048c01853298e36209a985c41922114c1e4bf92eb92fa1dac4c0513fa27e272a974c24f12a9116e22d8f0ca11f139484784eea5c702c412a822ea58f2a4c64852b785c20b8c5ea52a582e6166a7d5c97b12fa25c47d58974a3df05c48f742a98e36140c9528e5b258e10dc62f875f05524adc78652c78a06351a95bc3fd09cd4ace32a8d8ca56304ac02252a58a063e7c6a35281a5024cd292fc03f02e92f4e20083fd064a015a477c4ff17a5116e38d840111dd0e7e35e85890439051627f8aad256a0e7c0a2845aa03f4c4c05d81f5203d47ee0a4815301f947ae13c91eaa38b07ac18445778aee428a22dc42909fe2ab425b91c508b5468e4d189b11922255a8adc4e90ad6049e0a28127254943fe1e784ee9d7f1c6c75f4bd397a63f0c0a791c4a1472f4c8e28fc2a0d70b8c83f4ccd8ca61d8240fc81f19993fae4d1849113613f9647c933111c93efe2108fd68a87001c42344d785d21d7a1ccc5430732135a5aac04d17ed2c5e4c98b1713612d4e2818b5287331c6c2178b550732289c3af866d25113e0e4bd897512e246d45fe4b5394b21a2c62a44d78e3610bc2a18b55144e1d7c3368b5309ad3afe5138ebe9eef25e44b889730c5e30227a4c2ef0eb93afe3ad875f0cda0bc47654b538a861c6c0a9814f09de0e645a94e338a6614146d0c1690ad536061428310999b10a438d84e9238a11825aac71b0a861d6a40fc2e30a921d8230ec007000a2282089c0b9002d01ae2e2920900d6044c30e861b103e1c5c6c089db259e27242818b5510de249c6da895904be26cc24c8a5110ca2be457f80ef10e233344d24d81903e01ac089861b0c3a48246c0897f1b27140c5fd4d818e2e17143b48b550a06248443789531b0233ee5fd8cfa9b03097c4cf849f14a221ac50f8f489a83142421487170e7e1cec15b8dd507b60f449638fc293c320cc4f04d199d061b72687c2a50e8933360458c70998b251412f89129943068c4b94b55850a0094281816b098a2df41cf8ebf0a6214d47f99173200d2d4613c82c10a1a282c0b681eb08e646e40c681d306150bd613c82c10a12282c287816d05e9207e089912089fb12cc89484fd066a47ea27ed1290cea43fc8d340318062207c27e4b4584a608b2542c12f0262087a538cd8123f529be28084150ac922de6b6899e845326b43b389b08227044c1148b45130508a60898983116e044c11485310a6a11fc0f38617132a276c29789b3092a01ac96792090b8a0b5498386f7049a0c44185816b0556249c12f8958916f044c4c18113128201ac31089dd0452272496789db13a248242e2852f0a6214d44d9847f05aa371445b84b709fe36847a0895902d609746308927142e126453848b7928227244e885c522fa22dc4ac825d150a318245bc5310a6a11fc16a92e88fff1d141898165163908a645b81130452260a33ac4bf1fc908a608989dd00d6272496789db13a248242e2871f0ffe3714114842917a649ac2728621132a4ccc75581f11366125433a895916a2439c601841907a205ac35289270ca629ba5a8c67512b226544d9849513a24c144938c0122f119d608a82ab04f20c2c7e187fd05aa19d41db847e8453044c4ee806b1b8a27244e892cf13b648242e289a504522564650861703e2265424d8c09142e21ac37b9179049a490c49382d31b2d08a608989a513ba01ac3ff8dc51392276c2e282ab0452185c0f88279260a26545a8830a8453044c4d2806b13924b3c4ed92090b8a18844a0839f083605ac114892704c2364a3ffc11313ba01ac4e492cf13b627442788501174213fc87381ef134a37143ff89591942185c9828995124e1bbc1958b549943272496789db13a248242e286211282106c630825d04522a123ffc11313ba01ac2808ba11b8a13fc4d281ef21ce27244ed85c50ffe185c9969305132a2d4616986ef06564ada3ffc06b0226272496789db241218844a0841b04521ffc126826126520c4a3ffc5c51b2508a6246849f0ffd044e114811312fe2d162818f1e9667055c719443b8e1e093c7df411380d608a44e289cd0b8a276421d8b330a5e) (ReplayFast.packedGroup 6 0x3f728b6d16d18b643d25e0cbbd17822a9a99fc6e504554cf61288c109cf3172c73c4cb1a32232c2220c6d308813f260268fc882471b94091443b8dce10ea01ec6e9007934ce0268d32988f1ba4623501f84fe407a91ec6e5247915068c88540a4a710bc9294adda4d22b724f8c25b13e134962e68d24983b013460e4d4b8972352a275c1fd09d54a06284928093db01344f64b27964e381214ac06505294cee16a829a9d3b140474e52178922485a91ac427246946b621391aca237001c7b048038ce2200a60bc6e722351ce62ef8c168e671ce43994d1f8da2347a857c043215d40e63669038a13700fc84d4e978bb23a5a690c6d11a414ce616a92da8c731b2c31c42918e3e0a4299ac49d0335298e24d8a62a2f312848bc510b84d2442a83cc6e720f1431e2fe90c68eeb01343ba4de18e2e37825f5c04d17d529c635f8a7089fb109c27e4b45809a2d12957c48f255d4cce38e84d688e707ac23942058e360812996c6431de941a62139068a2e709b48b9512d8b9244b28b2c46522c938762578e1ca2c314e48b050c58d8a4312995c25d1ff93f760fa8fdca6531c545dd4d31830634c2528c04d14a11bde02686f69d1314bc744531f8a124cd297dc2db263d3fa638f8fe8a427099490952b98dd64ae236bc7170dad45de29c917687670f141d94f8d88ae3e32668c57119a141ce3a391d288fb07dc839407d88fa01f2019c1c90065388e1428e22a5df006400b8246a5774bbc4b352a387a219326c8c39f1b212d4e38b8b530c762d6a6c7cd8f132d36460778ac51b2148b65108c1aa407480c2ec85d11275480e4c785d3125d465e0b89103837a06e40f2818c9b2303bc5338d9098330d4460c50f187b216526c8c0ef14f649a46c88980a13b196421085d1024536464ba80ef232238148da894512b6244c7eb82510162364281bc1bf0d51402e14586fc9d1310bc256848520921c6c8054e05898e38123efc9ab207e26ac4a88939123e1f7c4c64e3b83e206f485c817b0626071c4254ae183e206ec0c681d503a61a9c2b183108fa72b843e94db3838a01126a1c07302520292669c32b05e932ae1ee83d50d512fc62ec893696b307243264b5192a225244a7894b2062251a5a7d22d1395282e315894e89d703147c7445b8e2e350c5a98dd481df03bc1cfc7170a061cec62f85030e2e38ec5538a2d07ae4bec2754399863a006a17accab088903c61408717172621bc17a8b5114162d64078909c828b4a8c38b8b9304fa38ec160886f1416440c03ac1c7213a01d410e40ef81de25ea03ac075014903be0a280ef206e18dc1cc814501de18341cf845b2652464438d875b0ca617147d4919712e12cfe127825b12211a5e34b892f024624ca2bbd007000a46fa1cfc39f0aee10bc0a280ef0c1e0e642e28b3f209212b41a88485015a473c4be894519a624b495d895a967f15dc44981448aef051407790370c6e15dc4c048b3898e05ac14490a500b63fca2bbc399073e03bc93481450c1a25f46d98d510b8a25cc4ba842112e20d547964123969e2cfa077c39901de116c90140ef93020e641cf814501de1864995902c81df051409180ef0e3615da077c14502460e7c86a839921e227544e3899313ba26c41aa88b310662be407786368aef10a427f86370aee3aac74441238732480c22d839f26560e640918981028a18648164123a4061c6c1cf90d507321714266932d120a27544e389a3132626c45f88122a65b25e4995919124061c6c1cf90d5073217144be863512ea25cc4b8832b17e248f2995d329240534863728d20a62f08a43b388b7131e466468f530786563cba916c9ad133e270c818898e96332c644e452038732481a8f9c90513aa271c4c989b12346048a8d4c1d30319468e4ea865913b938ce8d189249a2707840ec439f828a0e7c68990370c6d344e0a2839f0732192440fc07f0c6f10a427f84b908b10e7e8d4871b028a18dc81b8399255a1d6c7868e5b07ee0ff440f8e3304fa2c04884804509d60e7c0b9855f1a26166a8d4d1a919d6051259bcb370b4146a68d48980a35707d47c751a9828a18dc30683990b8a260c4b892031aa246a48f9897506aa46d479651a9a54226b44cf91bd131e2cfc3668b4ea32f25d48da895b12260d546798d36a2a3033c04150f187324722847d00b09053df696a88ce9eef0cac4ca46379eee2602091c4210dca0cac2478b3f247a20cc31b81229eef0e64324807f2392051438d92ad0eb6396c7868a33103e0fdc1fe8f7705021bfc8848e33008a13ac0f5855f06253dde30f9103098643c258cd193134a26541958b188a8700142a14edd81623df20d3c09f050613040d34c479a6e02c412a8c469cf324c44af8949245a245a593c6130c2a00ac144816b098e03f42b68ff302a64c5a57ec48f092e245a51cc16b098e03f47f9815306192336195821f010a2c9a34bcedd12650e660a28399085213fc25c856508b21a5c03f439992f6051430383990c26171426688cd1cf212b42178afd20922c0c1a88a3912e626047bb8979206a25c27bbc6df104a292c98885a09cf3464c6a889731cf226c44ee89051326271c210848f06aa487c1958d1b0b4218c441981239526048c63a4e7992e235444b9919324063ddc4e489a91cf2465a7bbc97312ea0cac2bf882514960d546278982919b051430391930732)))) (q (q (q (ReplayFast.packedGroup 6 0x24ba3bcc0430a02405a1b9c4131dea01fc5d08fcd0ad60dcc0b4877900892c9e5938535163146760fd8271112e4dc4571519b9a2638ec7908e0514f6391c9a080cd1aee441420986a70d3e07bc5d08651202f3f341db919a9c8f14c429a91049c77185471d900b0051344e73d86071c0a00a45708e470832405c3508d1303de05d280bc41921ce18fc325869b174205a40878aa50275344e3038d451a26165a723c71f0d4e1a7c0f7863d0c962e848738169021e04ec2b7830d2386029c8458e47202d2b861438ae11e2d2fc65f889c0a3370dcc6de51638842048a84ec9b11346271c4c98957127e427449251059cde42542a1914926a6187473f909d88424cd281fc05b0cf5155e2ab86fa9f13071c0bd4f7f97423f32693c61d09c211fa689c31b068d13868a49353182a4da484a41198dd60464839894501e2481a08cc1190a6214d427085550a02140c5d0911b10c3078492244e1823214c429a8a0f0a4235442668bfb09c2446c8c988b7274e0b548f988610e1208a42108d1325da33747ea4d139c0a0a240b584c71fe6187c0d8831089c32fec08c85310a6a283c290871f1ec63dfc99c8f6309c2349c6894f7f8a6a14c42909325000a45249a98c151d6e39bc8f3800a9ec73814144816b098e3fcc307802a9a4f1d9c6d14b19851205ac7b14a39851228e2507ccdb05a609c42ac831126ce0734989486193a226cc72a923b132a275c4e48bfd193622f2270c9d1132a275c2e884e08d2f05ac2638568823313346c98119232622dc8f98b1923a2354443092030d2d218608c84cd1b26464c45b91f3163247446a882870dfa171434bc229084247648c9869713824c1c4c6469784524a848ec9193262e262c84e89c289b731bc30f428f850e183c0f5816f1c0a062601481bc8233364c38f8853005606242808119059a0b4c459828f04fa3dfa147d2031a260a3c8ce8696823306245d085050a02214c0158d930e3e4d0426d919b0232344c4598697233a39520c4c853240600ac6c9821903120b5c16982d51166283c10c871f09ca067c91241898432214c90186731b26474438f91631f1213940c483ad0ae621dc0058d2710c219543168c1b1da73b4c3134f89843200ac4599203141d1a5e8e892691a261a5c8e689d08d2f354494686971356267449c8951131a247c81f8b3f1e9f022c0588c39803a30e234bd2a124061a5c10089ad0246263a689d2691f11283e21a841f220a3d3c450885f1156216c1aa848f2075062610c871f0d8213a42728623031207dc08a810f141e011498e8d13033d283e02183d1141d3e268e889cf13ba275490f8f88a2c7086438f916302314bb63b38920a33705cc8cd4f899362268c4c984211f11458e10c843525d904660fd88110ae604648b152ed802e4bb2804c599038e165258cc9d1163240244e451f3939e271c80491f2a74f47f44b751f3a3e6273a826c959209a255a9d2c5cd0875405e38f81ff022e020c1508135202d4e8e8e7894112de27246dc824f088220ca3c3c8f50f0d4e861ee864ea73f006c00b848aa73b238c4e4537b92ae25b499e89249c1302fc13b937b1c114e6e0f3939982fa06ea9c9c9cf2726271a9cbc5d918351f6e4d189c713260cac3ed5029890612141ae9028a72b031c80353938b96291a9c5c62f129d4e0e2178483090a4e0c1b0938aa70310bc2418485009e4e029c8c43f04114e3e3078281232d4e3652b8b0715b53dae13a8f6aa407480c4e589390bd626329c5cc351f2b13bc7ca84e8a4c7498c2455389874e0c6c762538782de16729c2c13501554e0e2178483090a0c749c0cc3509dd4dfe2178483009e13929bec1fb017e09dc7c7537b960e091a9bcc5cb11994dde16c87338e662fea9bac27115314dce2e69296a6e3303c1514b4988422d227f4c177038a3fa2595c63d16554dbe020803f0c9d4db601f817314753dfe0fb8f7f043e4dae6a18db0a6d319742ec90109f1317440914cb983ee3dfc7c4821f02e6026c0224ba39a2a001c8038eb7174632e29b3c1fb04854d9618981cf061947f6946896c916f22dc4d24f63898e3fca7a1c6130986106c3828f631e85232626188c8828b18ec38b8597212647f2078cb9701e205129b1c83320f14d86121935f83fa032a9a7c1d50eb9471e1438f6a835306a40ba507392f64d3c29985310a6a14844ba8973130641cc2818b971726317c4bc93110c522a9c69083d726c225c2839c9730daa25d483993631302080c9af91c6a6c725c41aa848f22314d86261856f06061bfa9afd3570c264d6a9aec9b30ece26b29adc4c308363c5c9acc0271e854d5e702816b0512131c264861500563fcc07f80fd016e401c05481e905b62a9271dc2871c763c5a5b4c61308362da29aacc91124d455e49385ab12dd3eae170915699f333e47d55353800a001c42f53518c2a402a264c61309921bea9a7cd9112fd4d360f5816f1c45242e36a890aa69713140b08568a6930d040224b23882e2c8a9a3c08d089139e63728e7899631c3c658443b8daa10ea9a2c5d5006900f636a803ca03f3c9c80f523d8b9648f24f6c6c713d9485e026921690070bbc4014c178d8a305a399c733146d424e3049092a1370afc84d53438b9600d27e6c71f1f994d0638f83e4a567174c9594a63809a298a757c6d51d5d45e63649178a0eb07f483a4fdd856a) (ReplayFast.packedGroup 6 0x15c4055852f0df6130c2638d7114ce223472340cf94de0a3c2b886bd0d7602ac290871f0a5e14c45078acf116618040158b19019e1b6c08b8fe90106369c34546db8ae215d436d800b1156228442f884710b610847ea8ba19936301a45dca2d1b9922ce537828f0aea02ac29785311ee20dbc4598b071c661702459c8bb1166432245dd32711674d0402a4293a2fe014a147ca6f01560a4c2fd83e5051e223633481e9175620dc37cc55b24890a4e0558535015629bc149873305a60b54925932707fe22341f2429394de3a7453780ab0a5e1c7c68982930bea1804301802b245207ec58c8ba1213a1d9c198ce5519590a4e055871f14de0f9473082930d7e0cc2149ca6f01560f94730924b26820864593801b063a0a4c18785590df50a4e38f90e70a0213b414986c087cb0ffc20185ba869f275c4e485dd13290a3e29a9325000a372210cc1d1039a16f20f1c9a513ae27246038994815729bc0f186bb0aea15c405585fb0df612b426184c71ae2299c10c88bb00aa014c88242198e3e015c33387df07c902ae6c98a6f03c615c42ba86bd0d762b3c05588bb244902ae38f8a6f00b60e6402b811707ca08647f482d30a0a2eb46d3834f005622cc055915083c729bc0f1828f0bf6199c20986f90d4d2e864a989ef933e46f41fcc9c3124224ec99a898e87330db4824434f881e3642147ca6f03c601746c9871f24320a3c2fa864900fe27bc8c4811707ca13bc16983fd07f10a3e90c805d0e3e29bc54d8ae109ca13bc2808ba1022e015c1b483250b760fdc1cc834f051e20440c243999c0a130c1d491c7004d0a464d293551365078e53782910bf639e445d8dc907323dfc28090e703de078c00382d7171235da0f1c5fb03c62eac2ae86fa852329bc74e8d9314de0a442fa86490c061c7c68988bb02f246247bf8043257a0ab49258115203a22ec8c486030bea1c7c68981791b26192427784e9063a2e845f89293053d0a466c9871f14de39e46268d131176006c1cc8315063a14045d0829100b239848048649257a439c88a81789ebf195c4c74e419c82272245dc71f022e22ec10c45b98b721a8a7a1ced512653ad614488ca87f30fe444648bba1fe22ea74ec435086e462273cc435086e3722730cb27160e28cc2de4e3383ae19e26e4c019003616fa1ccc71f09ca13a408a8399164d36461b1909893df0da44f74d1383ee1b0265bc007273d32b64d2899512b225044939335139131362df85bb03aa19e2601c35f21112fc633c888c964f16fc6ee85ba95c30ff41fc85ba953716f420085be94df029c2998d9113f31c6c7b7484b87e615b2384c3551cc10466873830c81e3009414591be814f029c29784ad1b221c7c6cd8cdb27064e02053c6eb0232029c8398d91128a14c40788f43240d029e08c80a70992184c9ad85311c7a3ad2053c1190986471c38f80a703ee369c155827d267244ac189821f02d6212a053cd930232130c66d91c7014e0b5c16a89f9223614c420785650ada13c40b591d90e1241324fcc2d505ae130c5cb88c913f214c49928f6093f30b5416b9033081e446a2c2c4c3238e38149ac40a7964e29bc29a81190986471c3998531223619248ec8cdb209a1bec37f807f05121c2401384f10b0a07fc92480a7244a27e491f81691ebd1616298871f15363724810858495372b841d14a6f8232130c53790e7238e1ccc9a08b270c92476466d904d0e3e1bec37f92ab05121c2406684f11aee1594207931b22351c2645b92691aa22a6c8cf92ed0e124d74249808b084232b254dc9cf138e24fc54d8e32964f38f408c4ae1882a313251cc2b3054127e620a83b907bd1f6e0c382428d174e14150437388423f5208cc6eb02320dcc8398d91128a1484635897512f625cc4c1897112f2123c2e5931120210dce08c871f06e607dc155827d043e1a2c16987db1097350c15047db9c0a28e430a802a8d170aac4fc830d02d6350a1b9c1191e423544934837305ae0b4c16a868b1c7600ac3ed8b271cf22e2c65b468b8c0e3d8c0148ae10d16104c29887df0df2357c31f864b174205a4802468b8d1618723efc4130a621a9c0f782ff174215aa345ce6f22924d4c73f8eb7212a02c4249808b04a230e21b9c1191e4249a41b9805d00b24d5c3458e3b213a300c73c884b0ca647445c587df1d392e2e5c58bf11315212e08c83730d1638ec02e805926ae3c846018e79213a49a442585c5196f474474e8d130fbf3f3465b87df253240d265bc9a9084232da74ec9d1136626544ac83552745344e8d2865d0fbd32de4d481231381300e1388ae32682032a425c1e9106e1a9c92285630df51a2e0f48607164249140b4864b10961bea1b9c1190e3e0dcc6898e3b00564674593903f220a104c1fe8c030d161a4c03f8cb721ce0c3c0b4804526064a3a601c11906e6344c38f8e3b233a00ac5938e47207e44141fe8c0305361afc2728e9d0df53f367e689469807300c18186fc9a27181c33d84130a621be45908d5f21ce1de66cc864a8df307bc5d0856b060e1bf21b9c1191e4249a438f8d131c7600ac8cd85c5233a47445938e47268203346bb910508260dcc31486990ef2439c18586f900ae15940cf84f11b7a2d441a88e79202e4e8a73cc997133a261473c899aa02f35447e69017135227045139162a02f1f7c32e8d1e9f9b26344ae898b0876)) (q (ReplayFast.packedGroup 6 0x48ee96a8333221201140f5926a816b131414280250c0a4a0405a900706c648ec1d483a7013e024496a83f7066e4e2458a8b0901a102d63028285004a131405a815302be014c6bf835f01360ea41d383d3251b44248e28044a50305fc0f281ba881b0d8c20683a4a4eb4e744e8526ba4c606ec18482410319498e02e805903ca06ec5838308a4770a140128d7f07520e9c0b283d3226f442489b8044a45302e41ae8016a44b08a44d9521980120342903c2e1062147ce35c86b5231335640c08e64a2fb272472a89a50a6648ec60250bd8e760f5c2b74fd587ee100c2b64fb981420a0c26090bd01fd3dde5f889b29d1319544e84dd5884626fa6cac73b1b03145c6ea4cb7890a02f465b4d418156260a689c1c7008933ee05191410a42448438b8cfb13b625ac4e9870f0cae14bc2988535172e140c2a489af17aa27144378391134210844aa87731e66203c441893d1faa1d440f28923059a05ac6c04cfb8146448438b852122822e5c29785030a9221bc1c88cfb13ae25a44e191bd135a267c4a9870f0922094c7e48bf70ee602140458863101e248437b846d02d6178c2f080ad1276263c1428d9499f7028c8908b970a920e4438b850310de1da44e4917d2486256431585db0e37300452845a986a216a209fc13f045515262818cfa8a6726947bb89c881df46244d040a38e3603bc299875b014629bc6898e471d121a2c2a48bbb1a823774002911b0d761afc2df8acf1f521804882827d10bd1f7e0e181c9061d0e7e2fc8f36851f3f5c7dc40ef81de0a3c4bf40ef851e14cc8f98d1301de0e7c33587df0ec10e7e147839f0e464baa6a0c5330e36001c6a051f38e3647cc14789f99f3641fa1cfc39f051e26021cfc53313f20e7a8f9c71b0a660b843af51e7974a075c3ad51c382be36028d2c66d1e91419683289aca057180c6324f95863a0dba6a0c0051f2a40ac0028d41077928563748a14a33b2054237519b8c7e1a8a835c5710be616ea5eec0bd17b932de0028cb69fb301347ec4da992d2094c4a9461d933e2dfc6d482f10c3940460b8827f0439282650489509de31d7c58582d920d53b4e0c091109a1334244e98ed3138534266848ef11279402680489d3138617844c75009a02240244c8518993220cac4e251638012458a836c57120d940462ed9010a2ff25c46038978a2c70d7484b515b947645460b78044a26b2884959511b8bea15c45934ba3974641fa88ac30b0622439c88481c902620b2a87fc5df00d142b64bd85d512e1428e839898d213317844e050898bc624b2832c6e912d13a763028e9ca02f48ac7054a2fa02e26342f389ca81e7265c4cf8985145e2672051c0a301e614cc93540ed861e03b41854b1383022c4a7e1c18303b13e5e33285fd0b813d96139802527353b4e2f1893a9a3b271c643893e90e300cc85646d7936224944ab896d04be30922a3d2df20ca243a079c0a30a8e10a438d80f325ba13fc25b84e50aca103c68e887081e71b5c07947639cb6053c3b14d5d850a35726a0c04107724b0a481c57112052d662d089ce81e714246a0873b0e7e03cc5ac4aad86be0c92477c9530bb6253a154c0270749067e2ba8054824f18140da40f388520cfc1e8928109d9028e0cf871b0a66028c27f84a326fd028e29982a9033e151c214871b09fe13941d680f3014626444e689d9135e3b4c4e940f38e3610a427f84e5155a2e1409380ef01e5049e27f8ee10e3610a42728aad05b23e5c9728fc31eca3a0a051c5330552067c05192ea81e723bc33592d1024e456c85184190d2a04241718045061e0af407948ef8e3610a427f84e511de1d843ef8d1c9dc312ec77050178b9e17544c740a38e3610a427f84e5155a0b6408b8f970ec24b941fe867708b211840e884bb05360aac0514ed38e1619543168ed3185d0dfe1a8837f24c535860f58d6083db07b40b681bc81e70ce4214871b09d21d84335812721463f0c22c81091d0603cc80b50738b9217544c5503f86aa17542d2503583da06f40e386a2a03b09fc7ba438b94fe0e2a80bc30d25e20c42808c5e7131540262ee89c49f3b27542ed89c69c6f15d402942058b1a01fa0cfc5330e3638dc27f871b085214cc27284e90a8e08147ce871b1a261d7c0a78005033d3e7629982a8840b1c6c723419f833e08147ce4fcd8ae20cf47e686c09fd31dac7654fcd83fe3722682c15f1a093e765ea8f9d1d953dfe4e2862f13b13d8e2f085e3125d3d860bf91109d3b05fc2e04a3983ee28e273cc31d1a5d391e338875a9c6f19943ad4de18c061bf26e6c5ad048d369e00280070015364e4ba927512b52b66049845e8e0301fc380454788521c6c56c85470eb60ff427f84e498df13046374ad988521c6c27f86370a662b626c8cde1263d35de21485091a821cfc6f08e3708c112f625e91c69a271c6c2a38b0a99372fc44924a6d8c1a29b2051caa50145308616f827104212fc61aa86e517e11b6e2fd86da97e341e412a8c208a931c6c2a48f08941f0dbc59348b3918e382c0ba8043068d22ae4b8897d0bd624b2446cae1063a2c9a42fd135119d216e4b991b512e24c1c4bc40198036006402a86790b811b6e33290c88d1702ac147c2d92559033e17592d281571c7c53780ab051e15d4067811502ae0a4a073c5710d760d942589389090e1c040738026819f29bc06785fb051e) (ReplayFast.packedGroup 6 0x1c1cd800b17aa2f3c3b4847e82cf02740b380f6979f12345ea8005000e0e6c0058bcf0d6e452424888a10932326473753bb9f26144c0e48c549933001c002876b10ee3e4c289816b217a2a9a5e7c005000e0e6c0058bd5091a1da43b5847f10ee32ec8a48491093222847378f930a2605ac553917508b121a6289845c87372f542468007000a0e6c450849127750e6e4348bd5091a001c002801b002a0e6c9df8c99179d4efe20d83a2873712340038005073639bc24c93bb993245221cdd3bb07354ef657c8c86a77712340038005002a401c22b816b01ed0e6e24693bb179e0e6c43353bb891a001c0028c9890d32f544348007000a2f3c2468c99985a4edc8bb4869891a001c002801b277503c62468007000a006c00a85c510d230540788bd50baa173c9de40f190d230542e2848d000e001400d8015200e326400585c70ba2174c2a1935310460e9c1d48f6b06864e3c45080f11cde124c8a485571859326664c9353091a001c002801b0b8a4eee00a8f44993321a460a8007000a1764411848d1e2d21a62e2848d000e001464c86fb10d132660028d15200e001c00d848d0b8a32648a48015179e4eec24883a7001622842ed83430a85326664c85bea77b369c7a29352a777001c002801b002a2f3c20d85fd07514ee625b85131cd54ede00280070ed21d946d388771e422082521c0ab1301032e22f83d91a7101f60aa80cb00fa290a9dac4ab06ca12229d9c9570ed6254a9d8c1390a3d0a7e1e983d90ad50a6614f86b905314ebe0fa8f74a75b12040aa8b2695f72bec60352d183ea01ec55192d0a75715c47009087a10e16fa913ca1f244d4ea6356825f04114e8e107836b030217e42b890751b912c7e1608b1ea73f10041d4539da1d611729ccc3b10cbe189a9c2c4c3238d4e0e2f19381a53e1bda3fec2790ff94dfe47880a312114da65fd87fd18b53dbe38e8f6ea6cf0f6c5534205840a18da9adc4b91dad4d665cc885ea6af108c4c0868b137943262fd86fc9c6f38dc0cf805721914d56467807110bd327e2ba8315193d4d4687a86b90e8a190c58e80a102813cf60fb87191e3e0adc39e8f3d16394d062928e929cab39540518d66a64b06142e04d679ace48ec4cb4dd99bb225b298fd277046137166e289dca63b26d431789bc976b2ed44d3531b98fe112c98bc9930656271a989c9b5133224d49868988a6230cac602530d865617946024d67a476359a983c5fb14cd4c0e489897112ea24b48da8c46843308645d552f1a0d6199c88d52ed8bf62b1215ac2b505314b9629d84ad09094b7660680dea5af3c54598805b2115235e0be88d6a5a305542415275884e121c241815524e94a36946908aa587109c65d5293894e47c49498f14a57b4b5c02252ad8da6082278ac4a7084e3c5451e5293894e109c93a928d80b605545989100a4eb422c064845d0012146c1a451f1884e117c89e8071001228f49868486973f249c1288227040615e43d9882912820a348f88af1132a2e7c6454ad9898210b456c51f19daa275a8f0c9c906ee14cc8f889db0bc247828f8c80513921b4c4d283770a6647c493a8829148e2e7c4a0928d084635066a089bea51b112c0459351124d49d64eb8829134a301c4e451f1934a127449383771b3649528b1c08b093a112a881c96f239e08ba84bc173008929960c08a64a03f18ec5924e238c02183493a40d5904a20bc502877b0f9608bc0cb80d50415359612985e11a652fce04288ce871f1b446284347871e0d1c1b784551d850ef657083bc96e706ec0dc81eb02f516e62b88b15041e0b74519441786be0cdc1d24395804a0a1494081f122de388c68a815f072a07141894395804a005c0f8828522de388c1ca815f008a470c1898153026a03d21cac0410086105c0bd83410c9616e41d2431b8d7a1afc19241af83560c4a0c6c0910071005e2628016816b0a140128bf2802f35940d780b9017e02f400b835d0862425c26280b5035e2dcc18d80b9002e0d7416080bd017e00940c6900703ca4c120c6c05d07ea06341d184730666011218dc395220606bc30880b90c2e192418d801687e3152c241431b898a2dcc0d780bf09fa02d4881861900d61844012835d08620c6c1f883a306664424022816d08e64a4c0c64b73850a026c0b28d7e87e347c419283cb07e20efa18dc1af08620d7405e80bf098a009435e831b22c60e8c1fa8b0708e610545fa4395835e02e42628025072a005c1ae83a3082a13141428b731afe059489b4b73850a026c070928c872b06bc05c8285072a03840b291370666005a33ac47300890e5626282851afe026c946833325a906be1428395017649ac04d80e1035e103c20a900705b64a320d7c025050a13148818395016e07d433a926b013603840d786190c2e448483082df0a7a407a0d7c2c1035e4b540b681ab008a0c241998ad706b62dca947c35b074549ae262828524d542fe3b5899e8ceb131404f90bf08be47ac1ec8674872b13141428025072a05ac7f9406b814601aa1cad103098a0a14012815f02aa35fc04d928f072a4182955c2c106194a3e0a9928d25aa0ccc20a83a2a477108c21089a6a2071314142923b02be35fc05a80bb004a054c881821b061948ee2628285247649ae0b58d7ea47702d42628285004a024404d80e125aa48ec1d3835b06ba401c06881e52731))) (q (q (ReplayFast.packedGroup 6 0x206e3f185ff182a001c002860b108e00645ea86c50c2e4d4c1aa85c503e212f423f80a311e610948038d15001e3adc02680f104a6294443288630ee62d1c3868d37104221dc73782b126091f8e0f884bd08fe028c4798425200e34540078eb700322f540038005003600540dd81b704f20a1473f8e6f01621f8c9a98577182a19942e047e388360e9435485931f1115de3ba8c8522f113860f886171ac512f600c93b717a9029e21285251a0500660788007000a029c00584bd2292006460a857708fe1d9c32c887709c24e149a985d1006a20e440a803710361a062a48a6e89c3001c002857708fe006425e914901e2425434088811e22336c4508a6f098631dc2704681800a001c053800b003230542e9857708fe1d9c43b80391cfe12f48a486e5002a089c60d824f163220ec76e8e6e8aef15dc3408e7e8aef1f8c00c8c15000a001c053800b18ca15dc2e9909491371c545e046818fc61bec05188f30032305426186809047028c38988f28fc712f48a48019182a1b940028007014e002c8038d150b8a15dc73f8aab1d6e208c9a986190c1a4254423824f0da61f8c43b87150d0a2be457f8c611996081a342c7b11066064c34285a28fc7001c002884700323054053800b0fc6226a411cd15200e2aac75b85c50aee39fc25e9149014623cc2128019182a0014003801506aa208c7658b19184239bc25c8d371142203c27a92c69047006460a84bd22920d542e280a311e610940028007014e002c07887150cee19543ad852119111a0625c8c368aef401c9c68eb7097a452405188f3084a006460a86e5000a001c053800b01e22c047d490f7098639bc450935301621a041aa909508de3a5c409868319e1006625e9149003211fc5d186e91046180c30090950aee39fc87b8cba90472e8c00c847f000e00145338e7f0aee2b3c4114ba380322e8c23f4019800e001400d911b014e002c3a38767185a006443b860324961aec35e8ea5110209c49774ea5a12a001c0028847007239fc053800b1daa20bc3e586d3097a0054113824f1632082c8828085097221a261bc007000a228436a9353097a452421280a700161b942e883551e8d1a0625e9149200e4e3475b80b10dd2001400380a7001603c400a8c6520564e3c2e28c15108e0d54368832b1a6e3a94407881315f2287c61b868100693e463d1881501ba11b40ad85212149308637d84bd22923054610860d0c1e336c7d49353212a3e4475b4c21897a452460a86e516021bec2e28e7f000a001c053800b002a401c42386d320fe4e1484a8c211d6e2c641278e6f01aa3b5283fc007000a211c60a8b010df612f48a480a311e6109473f80a7002a401c68a93530c3e0d545be8287001e39bc5ae8eb71a6e2284407832b15263aba7aac8ff0b4532ee05188f30b8a4d4c00380051142029c005801b2236211c3158ac099331c4c2ee8f30985b180400c4bcf9ede20822bbc4bd22921ba400380050036446c42380a70016028c47984250aed12f625684bc955709c436dc2df049112f600380050036401c2448539000e001465d842f11e61adc20f80a7001611fc3888ceb19b61bfc73f8eb7050e1b8c84a876710ee2f04799884688fb181c68b42178b2a167435a86fd042e1cf2053c47d014e2b148a440a7800e001400d8015014e10ec9a940a7814e11f45e78eb70db6305468a8007000a0054555909517e23814737447d800e001400a8bcf1d6e029c36d8c15014623cc07885c50c264d4c23e914906aa10947aa80b1163239ba23ec0a70db6305400380050c0e211c3099353179e3adc37380a311e603c423b84bd1d9622848c9870d084613d466940a79a2a001c0028015155642545e78eb7185a39fc13e90c91932184c3039353014e452465e84bd20fe11f442f40a7982a171423f86e301e2001c00283550b4a20e440a80371036029c6fb8f9197e239ba6d3c0371a4f3e444094c999a2a001c0028015155630b45338e7e955718545554c2d88fe03c40038005003641fc61680ab11e632646d391490a4a46fc2a192f11a4d46fe0038005179e080c00a8579163244126d3cc9926a6001c0028c2d114241fc05588f3084642541018015200e2e9c42393351cde0a2425a91be9933001c002801b002a10ea616d095179e3adc0038005097a37dc8a48e6f21f64d4c25c8b0517e230525e7d007000e00141388ae3104112f625392c28877130c21d40f1873603c425e8e6f1bf612f47378005000e12341cd80f12586005458c44bd897a369c0028007091a0e6c07892c32292006c00a849708764d4a2bbc7131e6512f6078839b097a4d4c0028007091a4b0c8a484971bee39ba25ec577073603c42468007000a29b425e8df5108e425460a8bcf1d960e6c2468007000a1f8c58082711d6e226c73f4bcf8aee19f41cd80f1179e1c546a54bcf891a03c41cd8d910cfa15dc00380050df6401c00d8a5f0a9e144c95a84590d6e352a2bbc39b091a1bfa078c39b091a001c0028015114203c48a484931cde2f3c9808576979f0014003839b114203c48a48493179d294e221820a8877184c7a240f18736001c24680050dfe1bec61680f1200e34548bb8c9926a6294c3068619182a211c84a8b0104e239fc21d8eb6993312341cd86ff093a2f3e1448e6e87371234003800517aa0e6c0058bcf185a1da48bb4bcf800a) (ReplayFast.packedGroup 6 0x2a8c2434435886e0c9621a8052842b055c69640578ae23dd202ac27900ae06241ed83d107ae0f74618821500aa190445182c11eb2014c2ba842b155a0c9422c802906d22a8c10985b1250200140b19057061916c6246835104f20b0410e8f590b8a180c0d586c126d2317c383830b059a260c2d889af0ed226b22d8cd570b6226ec442c769137116c6212852508d62d3440a888510da1d4472083bf0a93195c4e943bf8ed21b144b4892104b21bda02ac05703120f6c1ee821500a90c6e2ff81f10369085604c842d08c1015602a805703120f6c61883d104f2014c2ba842b155a3f8c04f821b005219242ff8e3884272b5c8a6405580ae06241ed8c3104f2087c04c805304260852029c05300a9085613c80571eb206241ed8c3107a215d42158aad064a00a41b49281000a4bdc324418984f2377c88492bc80af09e435e81f900ae372418d8189067a0f6c7ab9137013e08545b341898636015c0fc86bd1b921afc13c8c310c9207c41df83d107ba2ab4230809f042a06221dfc31b00ae30c432481f11eae07e435e8dc90d7e09e48849137008a027c0f68029155a3fa4446431b80ae07e435e8dc90d721afc13c8ac70a9230c46a6831b0c9a44dc0e3809f077d0c6e1ee831a877f19340f581bd036a00a40bf835f155a16ec570867901460efa2a4c279067a0f6c6a6864d226e071c04f8b6680af1ae413c85ff0c0a17e402b83db0a92353489b809f1f1a21ba2a4c5f9042717fc32440578bf217fc10983dd0636192202ac05700aa001218dc6b910dd084e2fc86050bfe07e40fa81f704f244243248d4d0c9a084c89b81eb013e00a423985b30b620c6c6e890070a920efa803d1db0615374635f86bd01460efc6e88a589fd30c4c0a4911496cf0f6c19a804500522d9a7f1c279043e47ac0198fd987b611827cbd0e705ae0c3a7b6c16b098a35727a9c9a51282249c4ac8f4784b630427a2c24f1739334e3688cd29e4b19a433380049dbb15ac2b4841b09953ade29289bc9d4b2a9c1864e9786c6374a3dcc7b90ded39fe48c8933130e265c99a89a89cdf271c2ef893e81d303a401447cd89321f326c0c6b71ea5345625b8e6a8eaf128c55985390ad2051c3ab4d038d6e215c665c485197702e45514c9387ca4eb200ac4c5004a005263bc6b706e22cc4004913c98db02c47c08c9318f52c4e0568ab285df0bbc1788b1300092e6e13f80250c2205c480e9197173607e419b8dc891633b4c9d18181041e28cc0a9824706d622c2616c27b25552b9e1428ae6982b1094091401b8036299a5eac6d30a2621a422c8085064e3c3a3ddc4230a4a1eea58cc719146e2b4428c82bb0e7d2bae790895a93ef149479248f384fa1c12454c73b0b2a0f645ad48a185e2001243bc3db08b1211e368937890370cac48a4543838e05da0a0c2b70e321cfc0a085430146142628480aa82830adc38c873d0e7e0f7423f81f7028201146d88073215d050601f81370281150e15b87190e7e07dc45444bd83ee0adc38c90e918c511fe15b87190e7a1cfc568812d1b6103c6701831f0b7d006e38a8b011782130c30f40198a72479a003c2c70e7900160788543000e00140058877097a226c23f400b800e001400d800b00321dac5ea40f1897a11fc00280070036002c40d888100322f5407886c50c561f8e60086f6803712f423f80a311e6001c002801b0072305468a87131102003c84a801917aa03c47cb866526a62bac83585ed0d6a211c36286f710ca2a4c57f87e310ee27dc73f90f521e613c463688a093ef17b469989f711420a945e847e380322f5400790951a2a12f423f8007000a006c01c8c151f2e4d4c2f6888101e2199483588470d8a4e023eec5e300d104867fe89f702421f721c3c01d070d00e6003800500322f5400790950bae1f8c0788c2d10ee00e473f825d0dee21ac50f8b19183611fa61bc4b71e8930b600c8bd516321d9423f4b19801e425400c8bd50bae03c48038007000a028c4798b19108e1b1444086f710ca30b4212842322922acc4504881801e425400c8bd5200e001c68a8005110130b6003800500322f5458c88470d8a013405188f3185a3db47654c2d8e2a2bfc57c8007000a2c64423801917aa003c84a8c2d1cfe09746308ccb13ed30b600380050071308662a8d810e792f3e0268822974701344358a1f20312c66007909500322f542eb804d01e2401c0038d15000a1f8c44086f7163221ac50f8ba310ee20847f14ba381e2028c479801917aa003c84a85d70fc6001468a8007200e220437b8b19156645242128fd89103093412b86db11012c6600380051142226c76580a311e6108c007909500322f542eb87e301e23f6437b42338bf208ca555c86510471c4c3b948218e2a2b1a007c007000a003c8a484bd104100468bc808b0021208623f9177179d1f8e00c8bd5000e001436186c910ee00e473f40158836185c1d4400f80322f5402680f1000e00148038d15097a11fc051800f11e63adc212801500161f8c73f86c904a6208c777881b80322f540038005003634542e285db0b9e150c1198c148fc70014003800b00322f5401c8fe8802b12f423f80a311e610948038d15001e3adc00c8bd501e2001c002801503e21f8c30b85ff0c164d4c60a884706aa206c73f82790366208473782591a6e3214896482184f205ac982821b01e9)) (q (ReplayFast.packedGroup 6 0x25d40a086ad14ce17142fa860d206a20c437f848d12f625c48a9c35513ed20c653390350a4a18342fa8141000219f41358830a06b116c6a2c14112ed000617886cd0d8e1b5400089d312a627540a0897c8003000417886d12326136436389c507ab05044bc400185e21b34363800113b249a41ea827d11910f5617886cd132649a436389d9260e273c30391eb235e2d5c4928029271e24fc5f88ac51361000600082f10daa1b1c4aa90350c0e18ec39d873d154e0b0c1ec83d51a8a017c0ba50358daa1c644a2400185e21b1c000871918d625fa10bd145001201c498792c8800318ec81a86070002085a64bc571192d40d617886c708fd39360fc805288ff11fc4bf4bbd977a0b1c1648ad11c992ef638a8bbc9c9b316c62a4095812a014a1c6c38d23190bc617886eb072249c491c847f12e535b62b885fb0c7629ec5338d7120aa2b144488669161f06148df47c39e4225ca30ec53d161d0bc64d082f10c3a17d453390348c3b479c4d042f1934218744cf87c3134a35b4178827d1c9a130c37f4e4d8f862694537899919d6265c292861d133e2674356898519de4c0448b47c3933a454c498861d133e174c35686ab1f52245c7269269232609f45808ceb119212349408997130a20e45f88355102a46bc23782df0f85393638a801b17821362178ce4d09b108e638a8ba5095a14e417886ff14b208e45198488a503130c25680f2a497181c37d461d8c3a1bec30391e68c3b12b430e44eb89d607d442f461d898626148a98931133a265c30e895f17e2131c48b461d94de2664246899722a624c44ce84c3130a1764356835513ee269430e91eba4d2464c3038ba88c3b19f438a8f7b234a001429f861ca2a7454c8f3d19309b205044b9515398ca40d69348e4d963225ca632c60f18c934161868313039e07ca587c53f000907fe0ff805286df0dbc8938b0e96e70ffc0aa800481830304029431ba33a21620dccb73063639341368127830217fc6ac910d02a639948a991390b82031405b8127224e00a481a817b0371049e0c085ff0b82433400281e72736049c1cb8f890d452dce18d8e4d030217fc1339147229a054c73291532272170405b916f04260d8c014431b830217fc2ba831b04ce07d4732914c863717fc0c085750b7a3c942df835f06352afe1398abe863706042ff81f104da2dcc16e831b005242e468251bf9536405c2df51b39632260a8bec1a51815452625b84ab1ca934961938d24a27b055c002513b84da2b8a891c09d0272117278fd0e10a363c7a882c4c10506027c07d49f593ea44327fac4652322270c4c589c1123a25941aa8c2f01623fd287ac9d7139218ac8be50e9828225c2872c1031df142be411880ea12b353439e4b0d961a425417682eb00094256586875f25a615362a680049c7f246c4888e3f123d41fe4dc8969139638fe3738e3e957b186455e505791862ec280ec4b90ffe11747348097812e014a80cca3d2366117c038913ca00f07dc61a82a09dd3124c7748e349fd307d41358f8f00b2054c7f1c18700dd00e617182e100713b161af8e5d866a0e8271cc921093226b2719c57506d6374624185371b93121c9d68482950b4ae44d78923092e26423ffd0852275026604c80528b63165c2ca8173068a0112216c0a10a2a11720d6c42d0856014a064d26f01920696218843300a50686490849f133d0326377926f0ffe1234243848302aa14dc29c81a1000a44e406485b116ce3a1c2fe8e331cb9068637781a10c0a009c24687ff24de120c2438155001201c40d28a851a5a06b48908d9585821d120d6cbad0aa60e8a0d0c48d0ffe49bc3778483090e05540048071034a2a140fc8d2d16ce3b1435a80271b9206b40d0821f21ca448c6ca91209b9300243ff926f0dde1234241848702aa34b4762802700e207e49704da5893e25ca6c3cc5b0add069669685fd1e4a2d9c76285c1004e06940d091669a5b15c42fb8b66950b0024937848d0ffe121c24181550dde2a140138d2d0bee150c6d283db1b0d369603881f9249934b65b385711d892d9e1f28b26950b07e413c80a50c92015e2fc80568b634b442d84a498d7e29223ffd26f06ca1bbe3778923134212744c8447382aa3fca1dfc2d70535063616b8004814b02940c682c104f207c458e8aaf02661ffa0d5caa30b860854583418d84f202940c682c1077e06ac0fa8181228e453490992f301c206bc73243bf8582228c1ee8225026e45ec6a64225808a07ac98241ab814a0b0413c82250bf235340d586b903ee21bc1ee9137008a07ac189830b01d6057c8ed8b0708e506ae1128279014a0b0410e81ab2609063635e8575031a2de2112c0a5044a071c0b8864d07ba0efc35a886e844b0b0413c8225043a026c35c886f07ba01140f581bd01d60c4a1dfc2c104f2071c0b88a850c9a0f745fd40a58582015413c8629014a07e45bc821d012a01c40e38b1d008a236c1ee88a310de2fec35a83bf150b2a145b3830b03ca0674618c5bd153619e25b3c14923b63982542c313061a06746d285bc814b0b0413c80a522f622b443783dd226e04cc5578d4c814b0b0402a80a5228a04bc5428aaf0bf23532542c2c104f221bc35a86b9115a3dd40528d4d150a2aba1dfcacf02e20e442e2860512fe0efc4e48b4d8ed2270a1dfc6ef18020efc37b8aad924e09644b745b18d7e) (ReplayFast.packedGroup 6 0x26720d4c22b08ee43cc35c81a904fa0b045bc8453160111de115814116fe25ca115cb7f09d60ce40cd86130bf618542e2822b17a200044c28999126226744af891712921b9c12d801d032e21d43d88d8f15fe1dcc23b87111ea508ae5bf84eb0672066c30985fb0352458c4a8899d252608ac748882113a1458e5bf897312b6066c30a892d0336184c8b18970a31b2fc44a55163833617ec30981a925263fb64898bf112e92dfe2758339033617ec2e284390002205c34c91cf16fd3c7e51385a29af3243419591629a8b1dcc93347c393821f0c4c646999a8a09c40cd8f1f163a1cd434c8d789e3f336c1388e51095a351435c88170672066c2fd86150e8a2a9c20c8f1f206a15ac3ed82dd210e153a78fc30505f23fb43524e518abe41626a2c2710336351439e873b1bf7145c5534d458c821a645538b53901a0c4a575c00501760b7410847c392a224e499a891e89d70ce46fd8d671b361f0c21184eb0336184c19c8dfb0c2a06a46a28b5289d7066c2fd83391bf606a430a8d671ca23c7c575826b09d53c7e19c8dfb1ace394478f819b0c2647540d491bf0c2a46342e2825b0f86291c5478c108f8737ec3e151e7936e108c4ce51d59312108c4c251bf936a108c4cd518d926a108c4984f1f922e108c48d4dfb83523c7c66d8dfb24260b042294dfb8672208478f8cdb094e37ec5e886af0336184c2fd86150b8a46344c38933135624644a5801d1d7e096c5a585a2a327120c243927502aa422c22f4f1f8672066c30985fb0c2a06a45638df71e3e3ecc8c9894b04fa2c0416088ad08a7114c9a851939bee066c30985fb0352129c58092929f6710948c989889e3f37dc41083390336184c2fd81a904064a4c7bd8f1f12c210944b14f1f8672066c30985fb0c2a171478f8987126626ac48c824f003a2d2c60d4f1f884a262449a8f1f12353dee4d98425137d08ae0cd85fb102e473c11586d3067217145bfcf211f66297687e8772902f1c547d58b7f05c63dec002422b8672066c30985fb0c2a17140d4894f126e25944c589c1049e1b9c11589c908ee1c5441089a91ace266c2478355255e322440b865314b908ae0d4819b0bf627043738615126e093c8df822b059a1ccc4bc51bf8352066c2e285fb245a27028d7cf2112f1469683c892c8673066c2fd833914dd46764a1892b12be244499a895c96a72d4c4b15193926a246c4b18f1f97e226da5e8c7191e3e2f420cdc6fb0972066a8c6c42512ed066e37d84c70df612b40cd4b53936a262449a894d12363d144cc4aeb929a108c4a4419b80262d4c38b87150352359c575819b159a32b20cdcacd15d62d4c38b8d670026000438381a91cfe066c3708917123a243448a91598bca31420cdc1a900262d4c38b8d6715d61bec2468719033539fe73f894a833725144b98979125a066c4b84aeb96a6004c37e871904d64c1c55b8aeb122625d4496897117e225ea8a2c05b00b219ea450cf7b16fe469445050c38aea2232828c92d0bca25c2041c08300a52d4e5a98b1d20a22e525bfd1590c3a2dfa828cb530c8606a45dc4fdb88460bd27e7c2e3061d3c164bd8971118625ca6eacdd513493a464d58525136d35b678289b496a71cec39e81390df6145c02281c10aba1aa20d4c6070c762d4c0d486b50dfa0c0439e41a996a6181c31d8597037e31ac0d486fc96a718ec30386a90d4235b4334866d1d222d4c5e38b5b0e0e1c6463586fd0df6093456284b90aba35440008d670e8a0a947e789449d2318ec3038e910d5135b631d86070d5235b4748c6b50df6157439d4d6d8c76181c6af86a10d522f1c5ad87151ada19ea6e4c1d5039a1a82473c4b10c020d9474884031b9112f638e88e6825307dc15b87191fb60a84039812909792ac655885391f3e16bc2444ea9a14a01040999050965718245954ad787ba071c32586508263430c05b8ddb03ea093409889410eca1da449f893b0582087456b81ef18b6365431d817695af07d41608b7918860c2c509816315ae2c742098d9507aa1a948a28f251d5104c68618ddb016e093416f807d12761dac49f82c110360c2a03ec1f505be090c03e861d229e061a03ec2df163607d40f48b85206a0c2c29c855b0ab204c42aa92a900fa192c2a19024a2e3469452150c3816e09340b590c312821d943b4893f12764164363863b1b29430e05b824d2185450e0e18c5aa187430c16c892ca18705ac18682ab1259426e0f492068203040414c50958c5e24da82cd05918b502de6f480b705a624b282cc2c320b1421e3a282f7248d02de1268de91252097c48680b7128205ac3b2893f061a0ac4496503583d245c205bc16b05be0c4440d893f0ed624ec0f48a430d722aa41228005016e14f48a14a43904e3e6c521481b85be1c545c08f9b0eba14f40e880048d8f05ac13d82c1155e0c4c84d81ef163a316c6ca44d982d613142b7447f9036245a1eac5130e890e4684385ba85e309fc861400180020bc436391d50daa255423f839085930b2484a400180020bc436884d907aa464a521c53d0009000617886d5000249a458c8944800338f40008a669063028c521400199d60bc441886cd13264c04492849d0c1e24fc2fa89cf000219f435686ab13622fc41aa91af04d607d47c780ad08de204c50f91ba906309f439788308fab1f54058919c906305045de89830282)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22826fac09d0a2a0d0c2314dcd937226f43b389be9b234dec4d14d779f522482694c08b093a31fa68cc4f51905338e0b48ed0995f021405680fa8423031c1084c85a3224aec973846d17fa02c448a4bd3a306267255ec313157a0c325cccb9900a504360868052812b025410f4b6382d613142b341cd89562d8a0cecc850ded01c66579109057a090c58d8305039a445c30e8a43229a06743b0829f0d6a1adc72d8ddd17a601c41104caf84860c2c0e6821d033a44aa649c3dd061a0c2c09981c300892cbe02685e30d8a27aa586c2c1014a1cf256dc71511460f7439e4ad989a61e5c40e4abd839e44aa551c425009a2fe20fcc355084a07e2141c71d12f907e6373882326c5069e50d845e81a3027c14184c100563ee46709105028e2a8c65e80d1034e07e41a28f591b660882551d10505061304670814715b244a40684709884a1c2254dc24f0b9a332254ccc670d661cac6714a91813e233a52fc71d15320ba43af8c4913cf14fc29e8ddc91f73e1440343f985b20c321e8c4c10dfd0d2e38e8b0c817302e489c423986d64eaa0d5c1d9000901be02689d313ae1b7c37086e3139626b44b4806f018b069413b84b51c22279c1b6817b02ae031435e8e0882f72e6455140c5896a279c1b68e1102ae382451981fd035501be4eb86e312d21b844d686df139601344e9806f018a06940bd85710bea08e4173897c8473398454d83e50482447a062c9d70dc625a437089ad009a274c2568b0280df275c37089ad009a274c256806f018a275c37189690dc226b436f89cb009a274c11c81a502f6120c24385710bea324a11cca91165e09ac0fa85f526b101be4eb86e312d21b7c4e5804d13a60f4411c8b2f0b6601ba11cc9210696275c36f89cb009a274c0bd85f511f505ee02689d313ae1b844d6823912a603144cf86e312d21b7c4e586af02f60fe247dc6e312d21b844d686df139615c49d18e0a87a3275c37089ad009a12b44e9434b93ae1b7c4e586e1135a0dac06286e312d208e402689d3064e0d2c8e5857127460f4423d8adb11650f46062899f0472263c24e89d70dc625a436f89cb009a274c35786ab11f62cbc126895301163b3c60840c593ae1b844d686df139601344e983d12202297c0628aa287a3275c36f89cb14be03141e8804d13a61b844d68427094e1b8c4b48abd243a0db4243823b0dfd2e5e12d8cc9195d2af64eb8a5f018a01344e986df13961b844d68427094e1b8c4b48aa3090e031c4eb86e312d22af40fd897c957b01344e989d70dc226b436f89cb14be1b8c4b480c5157a40f40024abd87a2109c0ab800503ae06aa062c04d13a61b7c4e586e1135a109c25386e312d2031424385b30de241d252fc9d70dc226b40268e1b13a51c0e0ab8e60847301344e9823913ae1b7c37086e3139626b44b4860109620d943818a5f084e03141e8885e84732af44e586e5135a08e402689d3157a272c37289ad09621b9c4b484270a722b1444b8b0320312a5e54b8c90957b01344e984c3009a37d44e94703809a274c3718b971ed625a211cc703009a274c2588e4313961b9c37d89690c1a08e48ec4703809a274c25886fb157a1714306893b1386267c02689d31a3226b483286e5139618045d4895317ae248413b87029a3301344e984b11c86272c37386ff12d209ac13b895317ae24825cbc04d13a61b7c37089cb135a039e30080e7034a217a5c9ce2313ad1c062d684b91e2e16b405586490e0101ce03980528e0312e431b82870e012c2679285c090b7180c42d48e78c6e13fc68c48bb85163eba42fc8e7161105ee30182751ad600a40bd485b84ea05ee7108bc9037e05ea2d6cacf14dd11de13a8fae886f09ac0fa885f0d8216b484143858d7a11da055c5030155067e4eb8001069e272429991848157067c21b819b117629bc05180ab0e2e2e5c5c986291a9a1cfc5538a2d09da0e1480986c11d76216a192c6af0dc60c9242dcd291122355c5678b8d00020aec42d4d2984e2373453d4325a33a25920cfc19b117629bc05180ab0e2e067c1e88b97172635341c283250d8122364ac89d713923ccc4a043d18aea014a0cfc7170e76066c45d8a6f0e2e028c1e8819f0bea19340e4873e833f067c73c8e37077919e61b58d2e833f0ff433c8d1100b2067c44648bb9a521c5c28442bb8576028c90691d10e0e142605185090d16364439f84c121c222ec6bb42bb8576135a723c75f1616391c5bcc2ed0009135e3858b78857741e49bb90fc80f307ec17484d70eba100c72d90a916520a8c15d8079023541e63878713137d3d4e100892883a7074c0c54ea7906636325c4cacf195910ce4b9891312e224b499a897887d3066c56284ad084e10bc219848907d2051c2b4856d08321a749d88b8897a324944d18bd113253a4602d81630a7642926c7d291139d352e0a490a497a3255c49f9335138d2dfe48d89151e6224725bcc71313790e7648d8999131225344b1839d12692a763738cb491432a742b4479f8002267c498899d0402257a36cc8510f29008e75380228d331c6486f44eb8db24c9a23bc1f503f22a8c1c844538762437219cc19b0972352c37f419b8d32066a115c79f01b906a638a88a0833708ac0d48b7f09d60ce40cd86130bf618546cd91911bee00044c2893112be265c1aa907910663c8452e422b83522dfc0cd85fb1bee) (ReplayFast.packedGroup 6 0x224406a42d186ca10bc297848281ab035471e8971098225cc5378977084603544bd82d112fa066c3038e7b1302256c27a86e7158a38144ba9277122600a4247835508de203c4098a93143e32444a2938f23490b463cd8fa912b625ec4b889f112ea0d54260897314de25dc21180d5122600a469b82d1101e4e3c57f90de8f3725ec4b889f112ea0d542608973091e1b945378977084609c43cd8e09255e11bc4c18521015a0b7c90888268f3725ec4f889750dca25c42e8867d19f10b464b88913125a00744ba835512e6123c37285d111c209548538d3726061e6c4098e7d05a233c24f8c97b12e21744260897301aa33ac4298d9b128a24b44f8891289833c4487b84c090eb02b443a44c19bee0354536897114b224b44ad8945049e13044be897b0dce244c5f88975094e2c2e8f88f15015a44d411744c192b6296449680d512f6181c87d86fb1c3625c42608fec94b303543078d16946712e438249f9a75e47bc145c5730131035606a828b11730a1c5ae45c79e2a117a06ac28b0972035466d895a81ab035437d85c70c3e006c45c89808b8f0a2c6fb80d5051643ec4b8897b125a1b9c37f824d12f21734489801d14662c4c43a40d5851625ec2e380d513f2256c25c8f17125a37dc519c97512262fc4009897093f33c4414540d58516129c66d828b094e25e42e3819b13021b2c4bd89830dbe256c69f8d711b362c045c591f1125a244c4a2832701aa343236dc01d10e9171e4bd91c913020a2c25c89791602251437f8339049a0a1c35b8bd51259136e22c873f26ce1cea145c5c712b6136c537897712f609c433f898312e625e44b8828b0e5e25d22e3c97b14de25dc26d89831bce1b6c48989830dbe25cc000897913f225f48e485c7130218ac5198945274a2b04496938512e128ce4bc897d0b8e25cc211838f1602130c87449f98dbe108c4bc89f9128a28965fb87c1267927e6675827d12ea00ec14589708db729bc26d897300021b6c4bd44db89b6006c4c084c311732c0466d91c715e240b226dca6f12ee25cc45c84db13f2006c4c049f992e6108c4bc901509ea3c1226dc971091a123c24e89751226136c56248b994de25dc4b9819b130213d44bc8971084625ec7d48913093a18bc46146db92ee108c4bc89830dbe379c36d89710b96314236dc9830dbe25e42648e6712f90a2e29285cb1172475c27a86592026260201ec28b1489006e05189770e2a40745e089791cb225f4315803d1d8e0064170897b12ea171c21286e50db625fc7d4875f122614846778971270a006c4fc46db9cb225f438a8bc112f200f4763897b0b8e00644ba82e100b201743158a591466256c40d8f491bba29744898499144a155439f830326c21b6a512d17315d224b44a28cc518c228945284a5d82d609bc1884a33807a3b1c4bd8715003225d437280a312ee109472c897d178225e42e382e10c5628ca52cc715178225e401e8ec712f600644ba86e5014625dc2128e5912fa171c170862b104e256c519d129203a05ac61689f998ce251201ec715178225e472c897d0c56290c30e895b161625ec4fc8655007a25fc52c897517be28cc3ad4a5992f639644be86550dce1c545e089790c56028c4bb842514ba244c52c84c5097625c44b983551a3d29660b58715178225e48308569081e13c4289920b1e0928ce4bd89790b8e016c4ad80a314660fdc52c897521424184894c91314bb126452e50a192ee10944bc862b091a2974489816b098a12ec2b584f11e0929764bb842512f21b144bd85c70dce096437b8a5d10c92966362895b14b2123425584af094625c44898973180e09645ddca1710d61bda52cd061214100f638a8bc112f23ea452c875f12260ce45dd83f7059a25cc01e8975095a06941f8403d9a4200f44b88945220b130c5804e59833639644bf49f98e2a27e2585c61d161627e2880d01d0ee543e62bc897122fe0cac879c48f105a2a7c63a4a81834a2a0473c817d1b9d438616f826d0615003e0f8841b0c2e1384354863b0c862c745dc8da102d2100c599830f03ae003a86fd33d12894376590863b154e38ac841c74502de316a83ac1a513e5396638a916d0352256c4a280a312ee208444d897312f241d448990fd1cb2482c24892950a7225d272cc16b0846094c5978fc91aca24b40428971050a396283ac82112e606a44ad871522da2514129808b014625dc21190fd1f91231657f88c4a07b17e42dc83eea03b43f4051920c8d631ac422050198c3a1d7a809c19b12f93ee62ba92d49f0b1adc35a84a520f9374635b86b506ca12ac6e84f7d84da47ca7b5c4bb08ba07f40494ed1883a0fcc29b88569d9f0cd43114ebb8a2242142aa88609cf312bc70841d39996120a0c5c1d3269e062a734d2dd0891233636888cc98cf1b4c6334079814601e210bc1a5042d1a162e3868481ab095406a428f8dce0a3a642c4651909004624f80108daf013436b4e37835a4072719c6c327051d8e0a887629c4339347be43e987d24122704c6e126810a4e08882928c4706949644431886a188a215c4311c650ad60fb82b483fb10ac734410ba1f202a2029c10b00a50416082805282230444029408f811e014a049c09300a502460488052822f045c02940818102014a03bc07700a502a60fe805280130024054411b8012046a066c0090199228628a8ec3025e)) (q (ReplayFast.packedGroup 6 0x47c496b8ed914bf144469c4a2796de1c8c537931d09ea46fc5228e7d138236ec138803b07a24b1452f8dc5144e1eec4d48bb119d63c5c9c5806b212a022c00e84490866202c57187a51d09297e1388a5f01a9429e2e2805f219d405600e8e68948b1bac3918f7f05121c8c5228f7e9fc31a2c06a4def83de42126dacf251fc23aa26b6cdb51c0a345c73e8d6d11220f426b6cb6f1b764c1c9c5808b1d961c8c1bb8e3b00d6425400e84331a3e1a2c6e28def263a35b427a8ee9190602b46ec827115c536d66dd87230c523fb480a836d1d520694853847b1b6a1bec7bf4db59b7618a480a836d1d523fb40d28db5214f1c8c6dd902d1b8a428697290518eca3dfa816c2e3229d40560d287230c5236ec7f683e91efe36d42455013818e3c9433c92789fdb14dc29d8ea89b6b36ec3148db502aa14dc7544db59b7618a46da86671fc136d66dd86291b6a3aa6792800b03d21a826dacdbb0e46054c8a78f8699af0dac93c4be7834a121a05cc1a5090e120c05e80b916cd220679286a280d73aa403590951b6a3dfc12b8dd917ce07d41268aa923b23fb416f8b1b19ae0af40bb9013206a22043358de6a0272c6c070920099af0c3418580e103de335a7f6c06b1b6a3f3e7bf8f878eca3712782c4c51e813b2e31789a89b6b2f9c9808ea897cf01ac7549095271609747d48f7e96df18bc4cd43d18c5e262a035cea9049a47644e3893f00d6255c86a825d1efe1324015899307a217944d19317148e20b454f8d9b134609344d89283091e112c0428f7280d724fc754824d23b201ac6ec82571efe132406890c9171600044d18cbd23223c12035d1d9049a3aa403586f501763b2c548c16b2069287616d82dd00091bd60fa925880d72f9c5488ea926023dfc7a686f5221647647c3806a8deb2a445f38ea926023dfc7a680ad017e36d2035c9b123b210446e293011efe46543148d550d3e273c035931d084a093460d88330dea2a4c0b584d9098a2dbc27880f9143a268a6dac9b123b237149808db51f0f100c94a4db5a3b210447bf86291aaa1a7c03589cf263a306c41c88150dea31ea5f3d1d9049a3aa40fa862905be2aa41218db517ce37747658761213636f62ad92a895233e1c5488db513b92a4675491d9049a4c040158f87195226c40fa8aa91e4a3f3c7188ab5000a02b486983691522108438789931efe12540269195049a476472c83b51b7a4c7466eccdd18f53f3e16989809f0f00ac7548ca9049a3aa49808f7f1e9a01348ca81f5127e3c14548ca9113453c164e789c7262e2c5c9de88329d533aa46ec8f871cfa425412d938b04c23dfc1268f0523b13e1e7548dd9049a476449f892504b609844ab8f7f1e0b43240fa8f8f1e224d52754cea9127e09544924ea9a12a095473ec62f12393966884830d061605a4704c1ef0089379e30e87609b6b476468f89809aab17f4208869e9a3f199425e4d0d8cca17cc8368dc9030933e61558fdd04ca0b4c5718299029b4b640a6811a99e3128c1b6848299b3058c7e74c51a0c24aa430e4c2d835a11725eac3d906912c4e13792fc93e305ac57343998116108c7e4423783de1f7c35440d581aa224411b42398bea2b1211bc23912b6224c11b897312ea08e44ad843312fa00041cc80d521f225e4459c5f514f51df61388704847308dc4b980d5047218044b885f512f20cac219897d00020e643be89f1130202ac45949f1846e25cc06a860112e217d44bc832b086625f400083990ece260c05188b392ee45fc2118bda8efb08e406a860112e208dc4b9849d091e244c6cd89748473299c11b89731c0a244c11c897524ee089c6aa8399128a09443be8c90847338144898227046e25cc06a8e4312e2299c4a288b3125a3d1411c897891670a1c7c34239847203542b88237116510ce2198b0501a910ce26184c7046e035498384ad128a46d44f88e3b086527c6256897501aa4c1c2fd823712e627c473d8d5491bf180c68b423781aa08dc2fa8d168db712e458242379bee244c06a8979046e25f42fd90fb1ae21bf453d8e1b12e24144496824d12b6355436d423781aa2b3c4bc90f7128a37dc48980d5125a096c2ef823712e2007446f4a598aea0262455c1ad08b10e661cc89731e220e644b984b9160222aa466c3d31da122ae06a839912e612e437d8603125a1bfc1268a7312f22c144be84f1128a1b4c4558ec3010a082c3e38a171da922ae6aa895b01aa0e644b984b90df6180c49686ff049a171444889711bee22aa36dd2770db522ae93b86db12251e6e66c882e87330354448839901aa4c1c21c84f112e22c04675827d091a40ac8da887f115625e43cd8981058221bc35c88cc8f3703541cc827d10fe40ac98388ab087233ac8da8975203a13d44bb80a313061b844bc838f12e1130621c80010896303406d4399a03a10e406a8945098217ec2fa86030c0225f44bc892d073246d421988971aaa3cca1ccc0d5098218042fa85fb0c06251427884ad034a1e6c4c084f512ee14bc1cc85651d5210741e592528f3710e46da8d9b12ee108c21944c189822b144ba44c1898225c44a286fb098e244c045879b130213d44bb80a313061b844f8ca7b128a244c0458971091e256c058894504a225c406a8acf187224b23cdc46501aa02ac37e8acf14f625dc126801b125a256c6aa8983003a02c42928ee88983) (ReplayFast.packedGroup 6 0x1d1c72a848d13621c540cd875f135a18742a885d11c8e1cec4a5862901164c445e08bb09d0b4b4c80c4e7d891a00ec82b4e5d88760352723c0d50e3a4ce26ecc20112c136ee37f86fb189f0a1c30f443b8e3a033e72380cf0c3910ce6fb803b12ca1b2c36d84b912ce3c5c013892b0b9a10cc4b791cf0cba313c4ae841b08763d441a883271a3510ce2c28432989f244425c8f17125600741bb86db12ce173401386cb189e258439286ff23e209346924c4f8db6259c32e8497189e48f441c8327102a18dc01b896296f32de43af4c4f8cba313c01a8351087625726c5c6151a2d1b7638f86dc88db4e7c33d40af884a149c057846c97bb052c8348bdd000935b61ae8e5c96df14dc8344aa38a76362a4fec4010cf51ca61348f588e4f127437382f48e4b129c580458598d218747b7454da70a38ea1e8c6c31545052e2a5854c80d707c403540e5a10a3b32035c41b20b900ee0a58dbb0e461c9401d8f7f0eca3714051931d01ca4e2c2c2806b219e27f40f781e90c3a1ca41e887271cfa2b546998b6e95ab421477047278e520f44391803b1efe27f40ed814b0b0a433c03590950e4e128437b886b0f6a31f2394c72300763dfc3b28dc51b7627f40f4861d03de052c2c290cf01ca4e2c051931d0e52106c94a8e7d15aa15948428b6f1ab3108c5f54ad5a29212dc6ac49fd8e4600ec7bf814b0b0a433c072938b0eca37143948dbb0c522da456a861d0016058c4fe856d0d5218848a48b7b096e39f46accbeb16dd27f6391803b1efe18a46dd814b0eca37142c28ad516d2002c1718de719ae27f2513c04d144d2b56954866d0836188435045858e4600ec7bf87651b8a36ec31481f10b0a4aa45c284190ab649144fe45858c5236ec391803b1efe1d946e281f116d203949c580a3263a0134392872702961874005816305c6470c1888e7d049a2b5420d83d10942161469986f716de21943b9841f084a3b2c5d284a318ee120a56ac0e527161c8c6dd81f100763dfc31487651b8a2da4005816305c60c44126861d01464c7402687250e4e052c853856d0d52123430b86f707a22194699877316de10942518eca81cb1c8c01d8f7f0eca37146dd862901ca42540f88ad505c20b8c0058b6988263ffa56ac1f116764cbc0b1841925523ffc005428f84f207c416f917125f607d45f28de70486058c85a40e58e4600ec7bf87651b8a36ec314818f051e376416f826503ea2c6c72c807d0086106452e817718a20394984428f8e4600ec7bf87651b8a1c94393862f029627040c790cf0e4601ac051931d009a0a3c76584250ee61f4e3e7883310ca08bc2d284670ded0a3e3e98773051e20cc1668d8d0ca644ba3e9c5390146107c8df8ab3094602b4241822f06a21f4a404c6e715aa242a0a5cdbb0e46052c6ec8b691efe17ec394872b0db64c1c7028b6f271639f41288809158a3b2a6aac08b203534d630e875a99af058c34a84191f2d30de29f902c96d336ec39189fd1a3e3e1a513c495084a27aa0a5c723029637148288dbb0bf629ea3dcc01d0f71155e2ff900303e229142ba8d34842b13d45a4414b85be289c6dd862916d2052c2fd85570d3d052e6dd8ac90296085476587231efe1254026919516d21484051931d084a289c6dd86b52006425403585ed0dee218c5a3846b06a23a1c30e4b69944e1d8210aca270e462da410a912f1b8908563918215018e0694850421596d208541b580a91a62335c1254b698de208565138dbb0c5206945b48215048349e412085750b85085610a848b090e14dc91881cf00092da66dd8a270e4644bc6e292ed20a129162ff81810b81289e513803b8c5e00ea513c723144e36ea0a5cdbb0c520f440a583978cce35520a5c3d1072e36ec0a5835f16d210ec522802696d31c8c6dd835f0bfa34bc513c6651f9d052e1e8814b04de02a45138a1d0489291613b88ca82970f441cb80271b7618a4391841b148a30dc7bf8b6909861b6c0058f51029645d41a64c379b76106c2fe8629186d29166dd841b072e009c39185fd0c5229147bf8c378d3e1c8c6dd86651f0d291620d84c30db63d445d68564944f289c1af83631b7617f431480c11d51289e5138723072e36ec2fe8629148a02ec0a3815302aa030401385750b7e08ec2fe843b083630dc44f8333061a3b743548e590382439c78e4a459b7617f43148f250b82060c6aa800a944f36ec47fc5fd20260d940d284ab090d0e5e3148dbb04da0604866810b0bfa35648868153000a3c940e7939b1d3a0e5c351470b8d723fda2c2d07321310fa63508d5f0cf500ee6dd803b0bf635b201dc70b1b761c8c4e08a451cfa0fa40008b6f14de4c748df84f50b0a4e2c045803b1bb21b9c5fb880118fe113424692c5064e3c5c20d80271ea100ee2c283e9000236ec1388a27007638ec5c5458587d229bc8df872316de00045228e7d138236ec3858ceb04fa3b2c01d86e507a20d542c28dd9144e17145d44585892602c418d43e9948a39f44e08dbb0e463c4425c8dd91e2e42541f48ceb04fa3b2c01d8bf107a10fa639183e91b8a29146dd84b91e2e009c84a806b1e22376473e89c10c5223fc7658bf107a2184c20d843b0b0a100434f48ff8dce12e470d8d3f23e2171478a8c1b015a23fa1f4cdbb09723c5c84a87231e2237645228e7d138243dc87d86fb07a22fc44d4853907d2))) (q (q (ReplayFast.packedGroup 6 0x24ec4d6801d094e1d3c5cb9040980b195c4dc4bf397e61a0c3a3865700dd2fce3418d8500021d1c95085f51c82180430184450156171415d865711fa35dc4dc893b131e1dcc798849d003a0cac3f7863105ea3f7c27b8ebc8e9f353c22246838102111405585c513ae3a2430185f50c0239044ca862b0d06225c493887b134a37542998cad093a09ac0fa8bf318091a0e4eb86831d1218044ca85f51c82180c4a084450b8a1d3c4d2853315f6301c6cd882d124e1fcc24e8e2e9a9f050406a4afb815637544eb862b0576260c6ab81411f211d3e22289d71d1217d4720862b0c0202ac2e282bb1f4d111672385f51c6e194c2228e3f21c511163298e3f1c8e17d472485c51c822bec32b8d77131e26e40348825142e28145a38807088a13d44cf8f110356353c4b489ad0e9e10946e54445931e35dc365874b1a9e3614211832b093a11126a7cd771e2212e40d58969160226b46a7895295f7391c2fa91d91c92180c01585c515f625044df89951c821b2c15d8f87105a2a7c7d389a51baa14cc27a8f73888a113424e8085124e0a247b94fa7897206ac5808f7b1aae3e4663389589f0f275c76a8c072082396e87b89a49c8f391c9508e5a9db7161c22f4e498c024a847248e5b8102275a724c6011c8f4a8432a808113a137f64e7865513a92bee4eb865513a218044ca85f51c82180c4a085c50d06225c6fe8893124e2694299925515f5350627a8d409c6f02ac324881f1fc137f678891209b47468c4e74d7b813a118a6a5c5f51bf934b615580d498bb2874718800498af1c3c32b8fb4989f1afc22c4bd3817e2a8c7098c530a6e00120f9c04d0bae33a20e0c2df04de05ac52e830d0382445c0f98fa704861ae47a44a618582297e55e821c944317b413086f690f70ce438c80d49097129c2fa860d23e11ee613084a10f71191604c845c858f3234163851d191a2b440b9864504461af47268687867a166a322cc8d02e6147456884570516166a311c0430c8a29822d9ce49096602f469684828b5f2b443a2455189321bda25ecd7b0ded0f4e5108dac8357109c6cd84ad03564124243853b11260bf48458a5e860f137c31141ab9c360c1c44981aa860f109c2568eda835712b437f8e1b084e366c25e8f8d1db24b5c020804322ea0f4c1b685af0b6621cc29d91a1060e06aa25ec4ad21ee109c6cd91f108b20db41b592d51d2228f40028ebb01a90bf621384ad2092121c29d908b1f960d2422f42eb859a0a62040c0810aa237ca040c6870101062e29c848310964292040c5510dfe028c7cd82fd0c3a0354175808102d20c0c14d86990531020617e861d01aa12f40e8865305d615440408cdb14e614e4580924b0df6183c30685211b46226c8f482bb0b8a028c18782a5055a21ec627855105fa187406a84bd03a20bac18782ad0102226c539853919b61bec306924b0a4247a4307818b1602028c2788bd3244213d44d3898915fa31725e9ce37010121ee2a88b01010229cc9258cdb0df6183c29c860d0a42368c44d91e90a7a0aec37f824d014621ec2788e3717a50bf62a880810dfe29cc925875b0ebe3c3417e8fd4989f46443168dd90d9e1cc443c88350f2e3ecc2a0487ba32226ac4c6891f1272259c4a88fb30c5a007424b80b10d9e3e4443d873095632c6406a4873808a42142b283d308b1020634380811c7e154443986650ce219bc742861d000a016c6a548739c7e154437d88730ebe075c558866b0d2249740024ab18aa21bfc37d8081189d21ce2a886ff0df6020471f861d0cda313a34cc11b03fd0206040937701a902065588e3f0d321874338855119b6464437f86fb0b8a3ea48e38b010576074433687530eb214fc32980a30e8e476432480d5004e020435f81ff249221cc0208169248921ce86a811b09be48fc14c841506660a94181856f0746117c27883511caa1e545fb8a1f10e61cc45ac408185360a8c157811b0102315a6ddc1d725112ac62a88539156236ec6a9c3611aa536ee5588ac50c02154471f8e471cb6001434380189563154471f8ac51c8e14e46dd86710cde2ac491980049b77154471f8ac51b76391e29c866d0cd61a44002856d0292051c3f08ba4942b109450a4e3f897a03526ecc943128e243c8c689289893093437f481382c6001234ccf6f01a91a1e38e80d48aa3154406a40778d82233c524807722663e2a079c99d130a1744079455185b212b425c84c3098e12346ec80d50e3a10ec6248e470ebe396c30e853d0aa207547e793390e8e395438e875f0a4232144098a1f101e2a4c40a92210002028c62e91c1237638fc34c8dab1d5e3fd4152832b0d0e257262ec7471caa32144078a93102a488400080a31f0e317483f8e3f192213d45da907713113f3e38e81fb26e242a27c3c723014625444ce891f17a632444008b4726ea32127accb3f121e09544a14f51961e017402c8a0f22360c547054f1da08e379a765c32b141b18bc506916a9d53246c04589989d0f00ec27a90309cbb022c63f4dd9895a37644d680d51c8f1c7463490189bb31d1c25684b91caa130c4c389971d0e39744d580a3134e13d473e84c712320aec000848d0ba23aa44a58c651c8e24cc7f18dd89d5318b44d586550146269c27a82bb011631fc4008805149621e439882a512ea2ca42a04e87895a39744d584c7123212e44cb84c3130e) (ReplayFast.packedGroup 6 0x207c4eb84c10db6274430789b30e4e249c44b86968e4f275c36d89d11e221ce2307c94112b2207c4eb84c11a2e181c4e4819b13ba1b3c36d89d10972113c4ca86ff049a183c49391f1003a3492307cdf70983207c4eb84c1160a183c5378dd5103e275c0cd908113a21304000844f1282492c4e48533195a321c4128897239e2fda307c9a5103e275c0cd89dd14de26fc27a8dd5210227442608001089e2654581896f0c1e32f492589270a661c9a307c81f13ae130458189a50336277453789bf09ea37542278995128227442ec80011366495439c8355124e2d5c3038533196636e2260c9a5103e275c0cd89dd089e26544a0848d095a131c4d98e55124e13044e88a6f1aa2176439c89bf09ea183c4ac8ba90c0e27242998d068c1f275c0cd89dd06aa183a260c941089e26542638927003a12b472a89b3091a269440f89d70bf64c1c4ac83310116096c2b88e0b064e13040588e40903f19f40d8469792de1a5c4ca47399eee25ba34bcdf717e2249a307c4f504e2324406a880115c62d1c67a407784d607d403b460382c63e5a227cf710c2606c21a7c4c31609078614d82e705ca00120d8c9d7036221e441481e112b20d3c4ca938512823b5434b434f836221e441481e112b2275c1a789411daa2724558844e869f0d3c22781e112b206c443c887b23c10d3e307844f01560d3c68b89a4889f07844ac81b110f220d440289d7089e26cc39c89a50c06478461789d110a617d42b889b312b2382c70283271d5e249a301c1e112b206c443c88290c051ce60d8887910521ce44ca89dd13ae12e471186fa8e7312e422789b303c225640d88879106a275c61789d11bee336c37f8a73159e25bc5cf89c8889f06c443c88351052067c2278739132a06ac2568ac514e6171445e89d08e7327745c98ac4889f27740f08959036221e4414844f0c07265430186979c7a2722301c9d71daa4e144a0444f9fc226fc4d28959100a366c694892683c306c443c882913ae07844a0844f1392177c6a7806913b9113e0cf81b110f220d40f089411c7a26544eb85eb14ce22f42fa89d083c3319414081b110f220a44eb89c903c235ac4ca8c07035626920f0c1b113ae0a0443c88351bc226cc4e88c2f132a130c22741b183c2180c34b864913ba27244eb862b0362269425c82bb1e221bec2e2881f0dfe0a1c7d38891233d1a5e0d8887b1349180e8d981b1134a12e44eb82bb13ba07844ac86cf1e2225bc71e86fb14e6081430789d1239e25048e692b3049e3dec41d8d9b23e21f5c6808f1483c3396c0d8c439036238fc4ee8dd503c1111624e8d84869f3dc45628ab1136627244eb84391baa26fc000819f05762654299834f21ea49546038825105a21045a38a9f1f6a45ac70284cf124e455c0458ba912b1078621c89d7033e0aec2228e05158a26cc8d989c90c5607844ca8b891a422742222c43913ae067c2e291b3139218ac22289b30d2e180c30c89d11a42265234bc9c915f6225c66d84c321ea32b40429212888b27244eb82bb095a33ac6cd86ff12b2249c14389410e7222320d8c4390002275c0cf82bb0c5a11143988fe1137e37540d886970b8a17d4307860d13a226545068c151365283615d8893239922f601a8d8d1366224c4b74697887237547028ac514f6249c4d98d5712de124c05886971002292c5a3846f06a238f456289b314f6275c4ca8c2f13a215c456783908d2f381421c829114ce25620d8c4391fc2375422289d70c5a000415d89c90362381449381e1132a14cc603849d17b507867028927270a130c4a088f30bbe256439c8c66836310e47f08dd5137e0a94222800113ae0aec60289d1036218640f082712399078622282a508723f844df8dd50362186426189d7180a274439180010d2e249c01388bd03c20c2c15d91cd05a603520f0c4c30c3225044eb84450872375460289d10b8a27240cf81e1141a33ac4ac8b930e72096c57c8684941b1c8c9128d510926283419383a306a23f4c4198af921fd283621c8001141907860b48163082a103c02281e1000922f6189830d1a0a073c021803f0a3e15a445e856e8d2f05ac189830d1a0a073c021803f0a3e1a5c26c88bda2ee055c207854e8363275c60289d1139218b421c80010c3e265429982871d0e22f44618e7d105a127454f8927089a05ac9828085036203fa602c9c9087200043018601132a00ac2998c07105a2a7c7b94445887235020cfce37180a02044d98e490dd2089c72384450ca60aec68b8a671caa067c9c28e3d1119067e72a819f0ae238044298e0b161e01749154e49810230142228e4194f625ba5c4ca6723662e2271fc0a3015627726e5ce93101e2a4c63a4d8581164c42602c445180a345c6c24c058cae38dc4d68b9713aa02ac60285250e8e01bc6bb8dcb12d202c4950844511223d7c37e8acf049a24ec00e897d1dd2050404590409c6f11145624dcb8cae2e5c4ea8fa925421d1c2228ba90dfa410413a88911a2e2b1455889ee972f195c3a38445172e36146e5904114f61d1c3918e371b9a1a2c4be4e3792d21d1c6bb84f519062b149ae4dcb888a299a5f9c08526212e5e2228d1691172b8c607888a8d070b4c39944458d062fcc43d84448e9f3bac63d43398e320ce2341c683088a02ac60284231b0a109420f92a10c023d7c3a385f51c82180c2e286571aee)) (q (ReplayFast.packedGroup 6 0x1e1c2ef89010bc61b141608af31c8a1ec43da8af910d615f47bb86290e8a1b1c28980c895e7098436388d0905300bc0238049005a05143c385df1202178c03280611ec201a22efc02f008e012401681450f0e20a43d985df0bca23f41a788e48f6701940338e450f621ecc57c884f00d224140cd88fd033e18ac3444829809200bc0168047028a1e1c0328067049a2bcc2e285fb0c0223f40cf88e50c561a244278829148e2d744744af3849a1bf20a2c06500c205144728af31202340c47e819f0bd606543dbc5f50ae2019403387b70f661fcc42786890c5229cc2ca848d1ee1340e579890103364c1c22d890495e72a3447e8af3151a23f40a288e50bda39143da886b14c623a46688dcb1a0624226e5ca8d11fa1d944828d6f8a2618ec85b4d038ae2372c37b848d094212546b788d111da1b0429c8d029b9700043618905035a4242579c5f3044215c412e825704c2236446e88d102e62aa45fa8f25178e2a0e31e869e828b05140c7822115e60d3c2b885f70b7e374c7928669030a2404541890502c60b74574cae917b3351c0ba4145828a2bce47e8e3d12022a363b5876915e624120a2c145069e24020a2c5f70ae2051480f8a83120905161af857104422cac1b288ed06a217dc0c7800111d22f64482863b0b2a0e340a2925f206e01120a2c63b0b2a0c9c248804d2126051454688f1121214946e584f10e8937063b28908962309742f187dd162239125ecc5f30ae22a0e20d87651212199461b821916ed0886541890104423a7c482422184422364541890117b223f46c0cf2111c12f6612e85e917b22fb60248047005e00b43c38e4516223b525ecc76915e7226c4844a8395e624140cd88fd150618a431588f50ae23ab2541caf3120a066c0cf88fd04422364032806100c6019c2d786fb11221bf468b8e05091a239412688e911a217ac0458a828b5f0124017802d008e019403385c50bea1a242d7878695e7088422dc45b11b116be79a8ed488b732f447e845b049a432222dccbd11fa17ec03080631c0a0d3c36d88d111ca23a4045849d01be1e745498c7f11c21a2c47842218442240498388fd197a24141608dc084430124017802d008e0884767808508b6241436185af0f0e00ec2f187650ed624249bf88fd15e6234413d8bed22120872579c26117b22bcc37b4bed810a027c6f088e917da23925ecc06100c6098406f45af88b6241476785710eca1dac48488fd0cca17cc51d8c370b76166493d80a11b020c541c682190c39116e7678085044201840318f730582087413d88d101be1e743d18a9310da3ddc47a857108b623c42d7800111d21bdc21185c517b116be05082c70b5d3dde36285e30ded3dce12682c104393b3e7b98e9f8eca1dac48488fd1a3e23826f0c16b098a105426c856d18761872110cde10441375624d84a11ba937866f088ed091a3a7c48287650ed6242447e8c370cca14e47cf8b852296120a74fcde111da123437582c1043a09ec46880c90942144c4728e9f06ca3b3a110c2211ee73ec44824221891a1bac3b588fd0442088c926827b057a0c0c77f908501913dc61938f0a832301940308191032a097412d85e51202234426488e49ec320bc3bd819495071a2454180de9ebf2424775c76512093ba61608edf8ed6241276dc33508bd378624c84911bab23a404f88d094ff0184033838914fe29426b7c49b092a43ac4744b5993ba487c5ac4b3983ea3f021f6c5a30b4a0fb41ac4aed84f64bf240cc279167113060f58044889f01148428aec8363113c0d884c11ade0a1c26041b189820a1c2608de1103226cc2568edb0361206676f8a6f1baa26fc4e489d1132a172c29989a5091e06c40cd881913b93b7e0d884b91db73c5c26042d189560b4275ec64b0c7e4be2757c06b00663a4e25b8f409d0b12ec2579320966f176459b4e7d81ea03e4262802a9cb705ac72392fc9c9300a49cd4e478826357c3538d7500664012720c20304ba02dc4f892de9c7f07c452e4e379d0a361433792b69c5b3e6c0024e238272493a700cf611bcd36e684d861c80172e14335900502c6002a6c0c7611b42104c7304d57895e36026a0c66d0c3a355c33580050b2e35042cd4d9f8ec200e45b4841303de0bfc842856a9b0b1d743ad82e10c3935ae61b8db49aaf1ad43af4d4182c60a7c05186930d2233642b5856d08a24ec2694c60b1f79209e13782df170a209c3b086b90cd63fba381c3e50e05349635d8eda9a0f0a1c6cf4d019cf6258a67ac7470dbe01bc8e78e7b138132f63b38081121132ce2ff8fbc966f0d5432e8b36995b0974129825f11aa23744688c6583e20b7c52e4c3b83d205ac97e8311006629e260ac043007e147a602c1a51c95300e19a84df08bd2f6e61d822e9753127c4934b9f8bae25025c9c4c1128209744ed4b8992de095c4a04b57886a1c7c2188e2d09d92c0e4328af913fd2bee0fa91b6956315cc04843eb8e8a3b7c0508ad087cf0d641f383eb09a528367188fee91e7024c22f48bd838a04d40224897a1021a2c8e9488d898623ca43dcd77133e26e44b48d19135920d649f89d5040225b240fc41506820eaa04bc09708b91c9e300842710bd1c960fa8c031c991a5e2538b050e4a47c2307ca9b106513064a0844f132a207c4eb84c10db612e44e8860f1606034449387250e71183e22789951282) (ReplayFast.packedGroup 6 0x18141778e6512123ee43a78ed711e11fd6468819100e2034446a80610092011c0178063005a23943fa914d228e054c056907101ba4b543d191ef10da1e1c36288298bc21bda3fac8e5032201c406888d500c20124023802f00c600b470c85d51fca1fd43f887a510d6037c896808523de23d22efc19100e201840248047005e018c01680670946109c551845b0a6e2dbc42b848519e223941a880ad1c3217541c48e2501b9116e068845b11a9064606888d5091a0644468849f0942126447488e511da43ac5518b6f08b7001450e8f26832307d406888d5032223b424888e9035a116a0c8c0d115022352038c24d01a2235403888dd04a6096446c88d102d606440f889f115da442416089051b82089620c909b05c61874002856b07ba3ffa0c8c0d111aa23f40bc89090ed62a3448282c10e2a2b6c164822480e3093406888d50bbe234412f88d903ea1ecc47e80710f5e20a2038c8fd01a223540388181032220a63b4890880e323f40fa80d111aa20a448482df1dd201c487048298e8e19ca3d9c0d111aa0a3c3d98f5e8fdb199c10947b78c162c823d9c1f1028e0b040b68c4318b605a458e8d948f5f0b7c46b8de68dcf034446a85e70bb6173c47288f511f2195e085903c8c270b4c47045df849a16bc46c816b01a223542e988fd03e227c497e8cad143a24242098765120a2a9c3209059210e15aa2d7c16b0b5e23f42e9c7690ed62424482881b17c916be06888d5155e0a3c1608f5e8993290c48487690eca23f48b6890488cf18449d7445b813e241c0b68cc0873702a419a8c4e849f439c4704221882a13620a2d0591e8103460688145120208846c08eea845707ec86b422181a2051448081798ed223f20a3c1f5058246da068c17911fa08840bc88fd1212011c024802d005e034470c81451202175c361822b11b2097412786f7028e0e6c468424f845623640a2890102f223f44848047009200b401780d11c32175c43587b511c2093c38e917111b90e6e0a289010456236412e8909008e0124016802f01a238642eb804d073609bc46e824f0f5e292c50288e1045e1c7416c8ba511da119c2d2439b891a0514480816b02f223f4484818f2136187494a906111ca00ac209849501fa0e6c05e88ec8457051448086c302f223f44848047009200b401780d11c32175c0c7806500c201f446e825703321ed443586f7028e234413d822a828f24042508499093e239447688e908362acc29c906914b62e140a3839a84570514480818f121205e447e807d11ba095c3618047009200b401780d11c32175c032806103321ed443586f7091a05ac84d861d252a23940158dd501fd01f6132807d104e2a4430e419183ea2fba0bcc14512023b7c48481790e2a028c45182c118b61cf40e3812911c105e60238049005a00bc0688e19028a24042eb88d904ba08aa0a2c14502f224220a2c145120a4ddc470417982f223940238049005a00bc0688e1900c2019c36f8191091a12b422d419199b62374068819114de23c43888047009200b40178e1911d2108c0008145120a066c10088fc8323011c024802d005e034470c8145120a066c47e85d3010212e448486df0cb2336c87b88dd11b2093c51885a282f3130c0a289051c7a1bfc12680d1005e011c024802d0f0e38640cd88fd0ba61eca0a2c145197a23f20a2c047009200b401780d11c32018c0a288d902f2132447285d903223c2c7f283271b361a5c46888e914de022c4788b91181a31fa0c8c047009200b401780d11c32051446c8179099223942ec87f50ef6093c46e8e7b03221e1a127c06500c2093c0cc44c981a201840318613099234fc53d88d1167e23b48c888dd01622f6a0bcc48d15e2011c024802d005e034470c848d19b6237437388d9049e019403088e50bb206643d78a4b140a08bc056817911da06944f4848682f323740238049005a00bc0688e1917e2123c4688df711d105160a2848d160105160bc8c6b0289116e59b88ec82f3184c4464145808e0124016802f01a238643c385cd11ca33ac47693310dca1fb2068c5af11b20124017802d008e05e448080d111fa05143c38b1104433604482414581a223f40bc8901028a1ae422d863b0442241222dc0d111fa17cc2d781791202051435c86bd031e38ac0ba804304422d6c48240d18b5e23640bc890101a217a4115ca8d17d905e62d788d901a2051435c86bf0d7a177c468865708b623f40cf8bed0bea05e4476885f0f6e39120bcc5f500ca0184031806714e605e453d848d0d12237442780b10455195e32b845b833624142d7845a8caf23f42f5889111c9177e1448eb511ca432447e819f0bd616bc46c80d100ca01845f687b7033116be0a281f711c108863b5876511fa24243328d8482f318a4315862d11ea24142fa88a881a3051411088d903ea2374068825511a103460a2822111b207d446e81791202093486488fd05760124017802d008e063c46588e501a2000447485eb10fe366c3c388ed0c560cac3748eb8844305140bc8901049a0124017802d008e1bf443f90c90f0e23f40cf862b0b5d05e612e825711b207d446e4145809200bc0168047031e019403381450f0e177c48085e302f223f431589ff105e2be43bd884d1c8a1a2412b82610cae237446881c1121105e60a28221031e05e44148905005e011c024802d028a)))) (q (q (q (ReplayFast.packedGroup 6 0x18746289085042b0b843ef40d18ae623ca055c5fd04322eac35a81cf159101de35b86bb00ed01c623588c5101d019e92b89870936265a032c9b9033626ea031c76710f5012675b89b0808f149410a402f8b320c54463402d8d9613e46f540238046006600c890101a22354143802d0e5e23b2016c047009200b401780651c3200644808067120a066c47e80631212034446a938511ca174432c80ab11e2109429287bb19de23a463788d080cf006448080d111aa32f447e8f17091a07c430a8287008e0124016802f00ca3864040900b270a28cc256890911a22394014800111d229bc4768d51037a23c481c835509ea149447a8b4902e2022c46c4065803224040688acf11a9018e00c80811201006600c85d311fa1da43b58909120a1c5447082d90ebe279c3ae406186ca16ca00cc06111d2018c484801911ca0e2c47a8a8d08ce23f2031c01911ca0184474838b11ea2a3447e806501a223543b2890503e22f0431d8b210d6a2a9c841859680c3019406888d50c262a3447e80611212372c0f88b2080c3184c54688fd0032239406888d500c2175447c866522210186309801911ca01c4030806700c61254119838914fe1fcc46c886d177a1bdc361890480c7184c54688fd00c623b487584a30992177c28989048c27006447280710092011c017802d0f0e1b142f085d311fa1da43b5890926fe241438a8f930a26361439d82b1154e40741eb90ed144e2f7c47645d39b02174a2efc75708b9116e2098d750ac90196032845b0ba72414264c7650991116e6c0806487171b1424d838a80cb019400c86eb11fa2a3430d406581a223542ff88fd0ed21dac484890500ca19bc86542ef8826001211fc5111dfd03c635d80f08467034446a835106aa08cc47c401981a2235400c88f90c0a08fc48490d100ca23f420d88d30cca352435a8d3480cb1dac48287151d8e38b200cc04d00ca0124023802f005a019c11f890926fe174c47e876b151a173c482878708b61c546c2865305de006447684250e2618ac36c868885df0bbc48445d3847e13222d7c6170836352430e84e100d607c4335800502c63364019856a89932424233c58511c1116e00086c50a2612dc47a81ad1cd506460f8819087df18440b8821d0d7a2dac726424f804a0a140b58f6d1fe605540a98ad503d6470a11fc0d111aa1d943b4890511fa003e035800f041f19045534191850a37fa0bcc4f518e9018e127817903222364038806100c6116c468820f047e294443687a301be021404588e9035a0d0c25b845e847f011c024802d005e034446a817908b6083c32b8e190c2209b437383ef11fa07c4590806b0c264452107c24f047e23b40bc80d111aa09b40c888d900e22394014846711f20604107916f06a223f43738a7e88b7093c11f88ed02f2064446c807101a2235422d88e508ce23e410785f906a216e453f8e3f0dce23f2233c0710baa0d5453f445b82d609b426286111eda00946bf934d0176207c0228135026e498c002840f1bc62d8a127c23f11da05e406888d5091a1264248849511a223a44728df5035a18449a687fe847f011c024802d005e05e406888d504da22c470c8613047e093c06888d5034a064446c807100c2018c1228243216602b493c80c702fa373c468800501ba0d9c3d1848310da12ac8bc88e4847f034446a826d0c2608fc22d43ef82f2034446a86e70baa23f4472863b00d505e60bc824f83f6238211fc1910d7e02a4233848d01a22354127823f1eda239424a849b11da2f4c474424f83221afc0548467091a034446a824f07de23b2233c48d11a2127c25088e911ca0cd45d98c0287df09b405f8b6522ba314c6e7424f891a034446a826d0932124424a88d111d223940b5839b210a144412791c482f3034446a826d02f2184c1f788fd08b623b424c88d102d6174a22dc0d111aa42cc122824311a2031c0be8dcf093e46b447443ef891a034446a826d1c7e234424f84a1093223a447288ed0c2e106c6b692c082f300bc0238049005a1e1c0c888d900e2034446a817914a244b437385e111f223f4472818107de433450e417988b62424309886d0f463bac0c888d900e205e406888d504da01840318e3f16da234455380df01ba1064320808b015a017c4748ae5158d116e06888d511ae0bbe30e8f6f11c1099e1ff8a1c8323034446a82670b5e06440248047005e00b4177800111d2119c26487870716239425587b3018e116c29b8d52871701c40308067065617841c586f68993119c177800111a206440fa80d111aa099c03880610092011c0178063005a05c445891ef1492409491b8e19010a05f46e780df090a1e8c255886d11ca175437b446785de07d406888d504ce1fd42ef88f502e2119c81286b5154205f426445df85de0004468819100e2018403187b3015a03743d1886d0dee176c2ef47b391a206440fa80d111aa099c03880610092011c0178063005a451c70c912d10da1e8c06f8085043e3ba42efc7b311f90bbe468819101a2235403880610092011c0178063005a177c3fa84b7109a1e1c17791471c3244b42e4886510da2be43d180df010a3fc40d68cbe85df00bc0238049005a034446a884d0f0e177c476819100e2018403180ad05de037470c87a310da44b2426c2670c2227e2177c0ad096e07d406888d504ce01840318181229a) (ReplayFast.packedGroup 6 0x20bc3e58bfb05621ccc62d82d30386258c470933d123500f62a6803d09e223722a6c659073a2adc2a645a79eb6299469c403d807a22e44cc403d8b4e00f448d45a78b4e253437e8d4f13791bf62d3894d0dfa2adc4dc46fd8e4619f432cc0811b99169e1ce89b501164e144c48895100e285c6b88c0713710d4e1a98790873b020432c89b9002619644dc86070dfa0a2448d8d010b4e26dc42989350dd626241ce8bf11c36269a32cc6eb1c7a0e7487b86eb1c7a0e746fb894d10a624d448d825b0b4e26dc32c896303622a343758989073a2fc425c8b0b134d196637582711e2223241ce45a783622a3442985a6873b26ec0d88a8d10a60e744db85a78bea21fc5398a6714f60934144848d15210e764c489bb10a63ea41ce8ceb04fa246c2cf89351ace269c468896303ea3fa47c7907125aa34b410f439d929a26244dd8853126a17644cc81b1151a246c754825b003a12741ce89a706aa2fc44b18d0104e226e432c80d515c602b471385a6873b26ec4c48853126a1764449839c952325344b1891b0bea24d44488d17158a26247548bb518712a3636f86e3136e22cc4b147638e2a38dc38a873f0e7a1d8c16c897e8ec70f7428c801b0d331c54051885d05361d8c34c4a8182c2414c07b48f18e2a23c253fc3450c4529c63048f848fcf1e443f34a65a51a3c52530c3ff2119297e0ab904294931d9c0d84a33815249e47c743a786860e9c1d583f32042397c83e42fd87b23b6417e43d387a64aca518d0db0e7523c600088f115a214745ca48ab87b622aa394c1f50e5119160d6864493ff017402c8a0e93f324dc369892893eb190c58e80a123d927a628a84608f0b0d143c249e7930e17644d541bf807e466c0df8a3a9213425c8dc49078b0a2602482c0a105164a940224901868612dc84288aa91fb06b49dc48f996c23c94823800491eb182473848f18e2a000462a873d0a362a9a476c09d0275239625189b08f53045c5ab4549833e15223c2c63d0b39137648e8499135111ee78f89c0852f18c4090414f8dbe2394122411d8c661e12082cde9127a4ba44b5408386d602641b6836b0d721adc35a814f1cc2020c23d845f068a1644926408386d6053c35c86b701060a5c0828461025a137408e410586da0dac1a281050f51053e35c86b70186053c04147a9808a05cc35c924c820b1ae435b86b5010604ac08282230b2239823c5c86b143e36da081c1030f161ea2446c88d08b923a654d87ce8c8f146c6468aa70c8e1cf2472c2cd11512386144816b260a1d7246ecbfb01a923564c389891a322452458c18f11aa480c45848d99262245c4cb898511a3176446848d5918a24fa469cc25122923461aa8497207523164d88c9b132522fe2128c66916306c46e68d8f08a606c49ae87670a4a10946bb898f2332125c623874b191122a665385a288a724ec3b3893e846302c412a8230803300642294121803204821c3c019070d00c600c80308cc30064330479180321e423b8c0190ee11e3e00c878e80970064025478b80321e2a3c6c0190f191e2600c87888edf00643b7478580321e12446c459066a026242fc355091e2d2201ac5d9006921567b18e17126d1b9e03489c713464c5c2c042a9898a0aa22b3c49d118513f630b83a0828b108c597413184f604c41f7816b0966005c0a2852f0ace29c48848a5e828b04c4375814487df05ac25986e71e8105160a2816b096613f400b827b07de305437391211a0a296c20a910882bf057c05e80f8909f34ec30947f589660d9445f8113090d0fe6048857302ed001e1608a611a0a1d7435c8006826305140984383814609ec15581f715720b641fc838302be046c048821e8f330aac0fb82d910a904c6098827b02d61ecc97583f985560fe23c3cb5f1359027e25f809e8eaf26e427a899e82630514375912104f61e640a28757082a1e1c26c83dd098a05ac8ba856d02621a7c1d08fd516e6153c07c914506be0242098c27b028a1d5c20a84d90a2205ac262856d09e204c400b85c50c121fd404280f902aa486471047f58fea27b4426c9a30eca26923fac9b30eca26c23abc4c52212027c3cc816b04f61fd420d8f410eae30540fb8bf48feb1bac8904799898a05ac37587990ace4a548848c5f22411e6613d86eb0a6214d40028cfb0f0f13140b5841b18763d0204fc09f234d0516160801704f605ac26281450d721e1a2b3c4150a02159a098c13104ae1e64262814512da09ec3fa47b382d61eca3fac16b0eca1dac4b789690f6736e494a4799802e07dc8554787a2da1cf43aec313038634123abc4c502d63d048308c3b061a1b9c30e91db02ae153a04fce4d0d7e027c76d43ef82d609ec2b483ef09b214dc20a800522124d92397c5390ad11b9e20d906118761b6629b853b000905160b5801704f605145304131802e04c2365c16b1e09195e20d84e11e4a058c7578615966615b2309cb850009025672680948bbf0d94302826d14ca36bc4fa45d383e217fc86e45d183de316a2d9caa91e4a44c22a5c5710e4a2cac9b68bf489f318141b284b30171132603e81c088d7152c69e43ef8a764d2a075c17104f207c430581bd036a119c8bd92f307de46a401480eb0f31119e13c860b02e207c40de9109057e18f451d859d0ae6459c1a0809100510e2e2b98d0a87130cf4054423382d612ec94a841b1d26)) (q (ReplayFast.packedGroup 6 0x9d42e28acd171909ae04087190a1200f458c8fa9036209ac4d48bb120f6081213ac2bb1e6103a64cd80e9129109ae48e8bfb09e2320a102c08103621b8c0cd819f05762c6456284ad034a187c3998e91059a0b548a584ad010206c482484870a4202b46768750829f214c079c5f51ea103a6074819b133e00047998773126220cc1438acf0dfe12b407940e9810206c43718df11126257a062c423088901c6024867f00e20b3439980d480e3066c44884c30d02020415d86fb0c1a186437f824d239e2c0403885c5036203144b48777183503160cd889109861a0404082bb0df6183430c86ff049a473c5808071033e17140d880c51152130c37d860d0c3224dc31589f911221a0404082bb239e171401e81b11ca621045fb84d118ad03160cd889109861a0404082bb0df6183430c86ff049a473c5808071018a0f4c4b240c583362244261868101020aec37d860d0c321bfc12691cf160201c40cf85c5007a0ddc0d8862b018a250c76a88251516292c42087e50ea2168462b93990a4a14a43b884d1099e1fac1f340c583362244261868101020aec37d860d0c321bfc12691cf16020f4c038c9c11272272c4a886d31daa3ccc417841f23ce1f2c50d88688093031400985a71346020402480c505a200f421184b113aa225c0008205138e390c8e384e3139e24fc62487730d0901262d38fe1018a4e1404089b113aa0314102893f220a39bc4ab80e9124a0124261807119b625b2038c25b0162212a024c5a7018a02048828957134603a4492808b127e08144d892830926277402486e104b601c41a880270c02130c3be9389072103a62d3808113aa08144ee89b10dc24a0c44b8001138e03a473389ce81d30a2446580c58b4e268c04088b1007a108c34b82051326271c4c081fb01d203144e7814f124a2f4424e826b108e27941598176829f169c4d18205010222c401e89c7132603a449f85e5018a273c4ee921f0f7626c434b937d1301031607485a713460204458803d08461a5c102883517a2053c06289b0829f264c2d389a3091e1a5c13b8205138e03a449f85e500560204458803d08464c5c00089dd0dce209441684c7168e2a7c63d8caf089503a634b898103f6081413a8835029e11dc88680e910b5053e34b8275130207ec1028081116200f44c985a7112e268c4e389dd139e487c2e587bb1362069445d84b5017e3844290814e9177264c10289c7139e172c04089dd243e138c41a89570b4e268c458803d08464c5c0008925093a022c500844a906b1a5c4c088b119f11a5e34b88bb010212d42d39283040a271c4c98835127e17944ee896d0dc6225c47448bb840a271c4c98835127e1a5c246808113ba25b42d389a3124a3d144ab84ad13624a0c05888d1139e4c1c4ea88b1007a2e8463d4835917620d434b848d040a169c4d19317095a23142d689bc918b24944b689b10162169c04089dd18f6203c549902b15b922ee34b848d040a169c4d18993138e02044ee89cf14de172c01e8423095a26c48068049191235c48d14835898e1a5e34b8835118a22ec49f48c5810227744b686e3040a169c4c98897138e179446288e98002271c62586e6918b169c9ab89a29163169c7f0483592da169c4d1808114de00f4211820513ba1b8c4c9889700022fdc41293928d2f25b4492907b132608144e385a713462c0449f8f4512ad169e2d390fb1069169e1028993118a37dc788883511620bf62d384a70d2e0bf437d48c59e2225b445889cf1bee24944d888c517e224fa462cd8b106922ce2718b5891631b6c41acdf7124a081404089dd09723c4487b8d170dfe25b44ab90d50b8a093414386e3127e20d44d880b1109622444c9801d092e39b4042935b007a420443ac42519b9212e4ee86e3139e368c7aa4835810212e437f8287127e345c2e290f712ae3c444b68205138e109c0d58891139e368c307c60f1b1920c684284628bd723a46d6423993fe2c3a102c5eb139e020411c82051c7a214c49f88310c0e20d44d18f111bee22c44b648358bd6020441886071b4638f44c989cf10a624fc2ec8239201a08144ee804913621b8467992ae9063214c49f85eb139e08e471e8e0514f623144b645eb8102277411c89b10dc238f44c985f5116625b4429893f1a2e299c70289a312ae3d644928afd1e9d081641882051a2d08e65d38239095a341c2f589a3095a0204537803d0846273c44b800119b620d22f5c9d51c7a264c04084a71a0e24fc2f58ceb1a2e3c446cd884b0bea25b47ac89251e2a138c00e887485a30b445374a91a3de3e3a546cee50619299619382f4949318f487848e1808a442409b88ac91bb04ac0a648c985c6470a455d1e325991d0e16080a50e85042e136810b231121fe2898135039222ac02246fd892a25c2375c82f0f963ff232cc343164a034635d80d08c073acc563454d8d7611721cec36308220ea2094c12912ed0d3e040803d807a0352032c6a5082610643018004807b019401e839d263a0d3c4a681f704fa0aac87b8ceb1602087c8828d67091a0214989434f873a26d403289bd0a9a26e41a78069105e1f2c4128a4b0362196460d89b68cb300f449a86db0bf626647028f4712350d3e01e8935073a26d42f285cd13120d3c4db454d80ca29244de4065807a24d41ce89b50dd601940cd8141067228dc4a689991daa) (ReplayFast.packedGroup 6 0x2abc04f802a8da7198c126834f13761dac3b289b9137e01f44b1825904ae246c49a816b13e207c45578225844a4422366c4f107bd198e4a6834f1376097c48d825312c6097433189348d2f0b4c4bb466382d60d3c4dd876b0eca45cc4dc8663137d1a160f892fc898718440b884c3275e2e6a340d10b026119d679d84608cc7187441346598eca26fa30fc34f0ed626ea30cc61901462f044de461997822772306c80f15262bfc648872d121516fe4ac8601134a249c04581b113b625bc2a39141000218342df8c25136516fe2fb860100022694045860d0ae23a041b285bf03aa08bc0569177276918365028f008c0306b470745dd9e4a3de22d6cf2520d9131e16d830e88fb09e426343198082128c450409381262a020a4c1f106162abc7de81491e49012e0268b470632292c0258849207e198a1e8c71307a110ce2ee803d08fa16b4391843323f911f6301896d0b5a180423e89688c071c8c01e46018ece1776040896e8b5b257c2d3c0630079166625f86588acf00045f089a08a13303c14c44f3882610649979109155e05240b48b070ce9138e257816b0e5d13460b5826905560b4c18644c782e23cdc9d78f750b320f6c35c8e4d1bf20cdc19e8f8b00523e348cb81bd0e8607c49b744c39562459a147c1e90d1e379a03ec28f00f9127616c897a88ef0b84171800505ee00cc7ff44378d7236121bdc1ef1f2d039620d84b725521874072856d03de058c5b48004864b18241a184b7083624041d5816f004d0a1e1d784f309a509f613284190826287472c427588363d04138d32d18b508a60f89304840b05ac28984bb047e34ac8838602829f12948c540778c1607c43bc8fbc80e305bc738406f897213fc31b86dd03fa045a031c06f007602040d8876700c610e403880770b5a08a471d8fa912a61d5c014887b10b62d3a03bc07100de02040d8876700c610e4143814f00ee10848de89871762252c98384e280ef053c14384c7091a01c4037808103621d9c03186cd04ea0d3c27a8077040a09f453385c504e23b2c4e18937123a25944d490c911a22702138c915131e2ebc4ae90c90a4a0dcc693898c840b1b344a3894f125217947654077869e13d40a7807100de00ec04081b10ece018c36684390e4629ec03b84d10bf62d4203bca7b04e20a1c263807100de020421c872303ea33e439080770a12130c02e93550de901de03b8436829f10e40a784390e46020444b86cd00de00ec0318071050e131c101832501aa1a2c1a781b11cfe1b843b389ef091a0dec1388a7b21921714102437b8872080c73f803b08ee149437082030d9a10e48ce85dd05ea44641bd88d4864b10e47f08d66850f01c4037803b0102018c3918439112e1b345808275069e13d41438d5117162d447d4860c840b08143e142878e461b3404081b100c61d9c0378b01050d01c6037808103621d9c03186cd08721c8c2568ceb00e229bc3808287960a1342038cceb095a01bc01d808103621d9c031834f084613d4038894712a6253c83d8df3160a1f0c2b3890e80e30d3c211806319d612b4037803b010206c43b387230872225c36685a7050e13442fd8e050efa0c94300919d17ee209440087c100e24cf424e4601884610e4300460d884610e42ee8601a58a24740458bf710024c6a2eec42318cd0a1e1438fae8b4f0d3c67584ad0b4e0a1c71d87051f5224844c789c30b8a03122d3c34f084633ac21c8081112e06c45c58fa90f861b7c102c423087208145fb808b104a200498d92c518c201c2037c08103621d9c36684390b4e12b492586ff0df629cc0378b97252209c42e28a6f12d20d3c51f8d8c8b4f15e404081b10ece018c3918439112e1b3442985a714de33d41a7923b0a12492c73d848d098e17744d589331d7e279c65a45dda4761b3429290af1909142621c8a6f247602040318fa926ba485428445a780c617d453380e68a1302040d8876700c610e45379291240646644fb834e89c710e4537834f09ea33ac91d80811aa22c0424687230872020444b8cd289a3254c7d48921131e270c229808b04b608d2140cae11f2908a604081b10ece018c3918281156e40ac37f898f13864a4425690390451133e2ba8091119d130e9808ab7260e07d40c3935514ad12d609b856e82c3058405d80fc8963001420985371705127670f891486570cac135c5e50af5053e27a826a81e715c407940e78ae217d45628a7b029d018e06a8081036210e4391868b01ce004c88284930cfe018a249c081209911de4b28c831239039e69f93850e4610e4882868b069e108c2618081112e06c436680e7209a336c9d391cf0ece3ea4512892087cf208c41942d18e3a31a469d814b16f10ace401814a8513251c045891484ef29a41b9427588723f82135cfe1069d08165bf891681d3137c57740719af224ba01ec04900e2035434180810e32142401e8a370c522c6419c81411f52066c074896912862594488895d12be177406240e9946e066c074824d0dfe0ac45fd855f18b60c4c0f5875c81d3020438c8509007a0ce407484231ace068c10240e9810206c437187190a1200f451b862905760ce458c8141033603a41358953128e32644a7426b82822c6419c82bb01d202040d886e30e32142401e8a370c523ea40cd826b04ea263c48a8f3317f624bc278828719062ebc37f42758336))) (q (q (ReplayFast.packedGroup 6 0x31321a5d0f701e5050646f80f38b4e03cc97680f3069606c44cf8767007903ce44880f302820204983804903620f763b3899e81e726142fd8433132e1ba43458d67034624c415d894901e6266c2f28f3318ce267c01d819b009105361ee88768197129c065412b829a04ac59446d3a4f2092a33fc6db0e4e06aa2fdcf110102224c0d886030092018c345800b1ace265c3b3899f14f6336c33f85c50bf612344c2915313391ac606a897e8d3306c44ed429383f620442ba829324f2447c12546978516162c79444a5894a3a6a344c5711562434c1348a908d0f0d8400246718ae61a1a331cec70295191e4318a0510ca1b240268b450ee602b459e46198e2a3b1c778451d8e322b1c15882d917f6146c28e869888131c54323871522bd0ece15581f70446087c13c817686f30de47d5814a86f33c24427435784ca07d4121423d809a08f21a7c1a51cf10b0e2508b8e80e3184403841dd835a22320e7c1fb03c22374151412988361824353400b869e26ec00589b90e020b0c00589b9039e194c1a789bb0252253436487470eb214e430e8753134e074433889b70b9e0de41d9891b09321bdc432886b10c62be44fd835703ba0c3c2aa87eb1b5625da0eec34f13761dac4de8619056226d487e8ed503b90ece0e782c30c3a19c44db800b13720d3c4dd85cf03a21d4c3ac87470ca604a44a6816b14ba0c444b18285126a36343b588330c321a5a1bcc1cf058618740e88759025225341a789bb049a097c4018310858704a44a6834f13760b0c4df83790cc6094c4de8b8112c50de616189bf0da6073c16189bf00161ac41a789bb13721dac4de889b136a04a44a68b8112c626dc2e786530d9201341bc8833143e2be43b9886b184e107c528843d091a26645df93bb10e50de61a789bb0b9e36320eec62b0b9e285c4288845184e370c1d983c50ff21fdc3df87fb03ba1a241bc84088da73dbc80e46b1858626fc515872e8cb309bc0fd8a0c85871e2c005c1cf0586187c00589bc8c3f1a343478641163a2a9c28c8169061e15ac17dc1d702ae100c002400b839e0b0c347834f13761d944df866d0cd61874002800b00663362161c1cf069e26ec30f898900d624d416189bd05f60b0c4de861f131201ac1a789bb02522534358886515fe1cb436980e50cb11cb616189bd069e26ec30f89890836131462886588da726641a789bb126a0974608891a8d630b0c4de834f137604a44a6861f131201ac49a825d08361d9452889bf091a03946288999093e246a17dc5d70da50b0e17d834f137604a44a6861f131201ac49a825d0836073c278851318b6266416181ef0d52171430485fd136a26dc3588a51093e124448d89a702d64a54396830e8d6304a44a6834f137609740e78653009a219443586b1143e2fac6c6891b1626258a17dc2fb0e8920d637b87b78882219237fcabb216d187e0e7834f1376187c2e285ed0baa24d44db81f11e4a1aa466b89768c3f187c37f89bc8ebf07c43db472d83ae1b6230fc1cf069e26ec30f86d3936e199432c461f8da6073c094894d069e26ec30f8a510eca45e424a89bf1236269c29c866d0cd6001401c8d570ebd187e0e78653069e29d44dd44378836182434f4107820e0a620e7c61f0e5a26f40e7834f137625dc3b289bf145610dc7e88de68f874b64125461f8c3e26e43e1841921ce25da3e1c61f13721f0c3148033106a26d432582af12ed20d630f89b90e5a26f436981cf069e26ec094894d0d9220d449a89f103e2138448d86a7131212842e2871a906b1cb44de86d3039e0d3c4dd8129129a1b242f18765137e44bc4d38bff10ca1bdc24684990ade200e0b5891a8f87187c4dc872d137a073c1a789bb0d4a07a46f386588e5b187c396477d9eee178c60047798ef22a9c28b84190c8215ac18286a48ef31dc43bc8b1d0d3636623bcc41920aa42dc34e82b88ee309c43a28da11639187e1a789bb0c3e26f44bb87191b0a1c063b489be8d2f2be476a89b489832a9c752830b02d2130217dc2b112ed073e1a789bb025225340e7866304a6097412f89bd12c624d448d82df143a26fc44281f108261a94107c20f0451073e1a789bb0ee226fc3808771137e073c1668129129a0d3c4dd804d05f61a5c4dc86a50d4e09c431d8641163a171483c89b5154e05a46d0856f0a4212343bc8a51126a218c2ff8a8b23ee26da34bc7710efa26fa17dc771137e0bec4bb818d85aa063217dc34f1376104c44241cf8ee226fc17d81cf0f16104c34b800485f70bdc1a789bb05f626e43e187eb8ed626f23e1c78b21761cfc8a1873c8f1726e43bec34f0ed226ea34bc2d712ed0bee34b82fa8ef30d3c4dd8129129a1b242f18765137a09c43a2856f0c5212346008f7685f70bec0e7861d02ae1b642a789bf069e26ec8ed8f210e031d944de42fb85fe0bec1a789bb0ada15ac72889bd0ee21962094c70113720d3c4dd81290eca26fc2c289768eef1e2c37b477185b225da3aec413083200148848b8505c207a497f475785ba39623a1c1f104f20c2a399c13f02b91cbe7608f9b1b0a19bc00247018c3e04a64de8129137a0d3c4dd87010ed21cb637f89b88e0b295443781c717711c064df90bb114629540e38c5a8dff3c844bb46fb99be29dc761853b21151b8636c8d528dbf06b456986448dbb086c616409f82d612ec11f8ce12212) (ReplayFast.packedGroup 6 0x2a29ac535001514c6298800a8a5f14bc00545058a0a002a281c50300151406280800a89ff13fc00543b7876e002a21ac435001510be217800a885310a400547178e2e002a38fc71f00151b8e2ba836b07210dfe37188f686fb0df41bf46e78af21b9a0a4c27902911b5643f8f92897f1b5454a424f897e093a404c89b1a811fd636a880880f31c7403c46078c0e4c6a372c4f90fe9152e372885e84ff09fc2a545b38bfa16ca465c5791d0d23160208ce2917709bc57541278152049a45cc51721790046364801080eb072403a4347862a0d1a45bc6371a391b5e36b84ce916b1fac7c142b3856622d2374c60f1b7d113e25b844e8da3182c8ad428788460a1a195c6d106550b0e13082c284631ba411843a18d7623ca154c2a907411ee62f687b8872b18141ca48b18db246b2455c2db20951a267268688829f11940a74659943a196204fc27b013d0e762fe839c8217181408541e183f60782454c42717b9228e2138cf09143128451046f584ca1bd244bc0331925224e25f8df489d7075427548918cce3a5a446c7132731221613c9136882f17dc20b41678976059a2dcc5f90b71218630b8f648987010c4304273a0ce124a036c27300d9129621384a484ff09fc261487b8cca41b226ec4dd0861146e28d8f2290ef14ec6ab41a18342135a42dcb1d15ad0e7e2b8839e90a74ecc249485191de124a427cf9d099d212e66286b090933fac2674847a5d61ac2401d13f08a51fee94e84308ff342c425347f7a1561ac23f5d20b0d611f4692186988f7f3d3426747a99bae1a62273c9e309250e3618a838c816f02dc2d343218e2a01e400d42fb9e4a0c82036c0bf034a01b2124c4e7001501b60c0910d04921af4054836b00da0bec24544ef89de002a3c9cbb90ac90c862ff8181148a444458a83210d7a049a1c9c48b07e60e4c1b8411382261e4a369c0a90da5004e0098e748acf004c2b34105802604123c5c01311551dde0098d088ec7004c3b1475b80263a123acc0131db91d4e00990088e5b004c54240c980260322377c0130ddd03be00980ee8e4f004c7bf470980264ada380c01319391b6e00987d08d17004c8ee467f80264502331c01324c118de00991948c43004c890461b802648221e4c0130791186600992048c1f004c96746078026483a301c01324dd17ee00991e48beb004c8c745c7802646c22d3c01312790a36009828c8b1b004c4b544d78026274a267c01313b1132e00989908973004c4d744ad8026132a253c0131341124e009895488bb004c491445380262732219c0130c3510c600989c487d7004c31043dd8026277a1d3c32721890d2e0d680990c8a2f5422f4281850216ea19cc49912490bf624a83550eed0ba600989af1322255438489c4858f004c095897e839f175c5f5412b82560ba40fd824b039e060c30e9332839f028c0fd82e9049644ec0c340a380b2017417481fb0e3a028c0e790a8857710541d2412b85d207ec38e82a3014604aa0d8c4d7014647420d7d12f08d606ae3368004833f14e413681f105be2f945c2846b1025066e33285ff162a1ad47f3414b897e0e9a0a0c013135e3c4c2d540e7858e0faa06acf4313510206546831080df198c30c401380260352031c75b1e92052a024c0a3001500f635e84ce802700f403180131172068a009c14101ce080c00984b900921c7c4738ed6809301bc01e80e70026345c2e285fb0092464415d800b033626ac21280810076319c4e04081810201bc0cd803d0026345c39186071b1d066e005803d01ce004c68b85c50972020402485fb0866066c20f842512663afc30789a90c0e4d720cdc06f007a039c0098d170b8a1b3c04081b10bf601248c882bb1a89004e0a0803d00c601bc2fd843300920aec3458d67133a2364009879e8283039c01e86cf00c601bc04085fb0092464415d8df71c0a1a2c6b38d69133a171465a40e7810206c401e806f0bf601243b38fa901ce25444a980131ae23762073c03d00c601bc2fd8049086643dc34581a31ace267488288d8819706bc55e40498282066c024806301ce032c037819f133a24c44cd85cd0282066c02482d10362018c037819f252e26720cfc1411a7e032c03785fb1b360bf20a0c4ad0c0601240318141010222da0a0c0cb0092067c073806f0bf610cc21380811a2e43dc0d884930b8a363c22987670c1e270a079c18d0535039e06580e7094e3c5c9c281aa81cf169c0d140cb8196020401e84ad0362018c92583dc8197366c25380cb084e0cf422f8bb321ee137a065c4a7084e03cc96a845d0a2a109c07992d50196129c22f84a501ce386c30385910b1a3b4425390e7247e2b0c36c9033053103ce253842700de28f424383ff14da0dc2073c4a7084e01bc03992d9094a171a037c141069601bc31480e701e617d42fd86011a960cf470d82398ae208e2073c0e700de18a401d8af50091039e037862901e6039c01d80490e3228c2073c06f0c520d2c0a085710bea38a42cb407f92a626b4832833880df0d2c07982bb0bf610cc040803d0db606c4037800b01ce15c403f86db1c8606aa073c0f3069610c430080e6886301bc00580f30db602040d8803d06960aec2fd84330cfe01fe03f85c50dc61d9c9ae8953067322fc4e1407f9a2e03ca037c0f30db60ce404084ff0c6e01bc21887a90c9214c42ba831500fe)) (q (ReplayFast.packedGroup 6 0x2c41a28d6f099e23c46da813d021205743a7466d9abe1aa42b1830f0b0f0634358409791b20d141a1862911d2025c34c868b16d233642c380050b2219b4350468b83de07a484280450c3a05a42b4458796d23364384800510120c3c6de8760812f0d146b784cf11de114c0d884cb0e8e1a2c00988f1036e169c2ec8c1b143e221c04b85870d7623cc92048f5859a0c3c185816b051923ce0b48515061e15a41668c128d7707bc34e908519aa05a42b74097868a0cf42cb86bb11e607bc8428097008923ce35083e903ae0c3c0e591de836f08a430581f11a5200a41f481d5036d23c63a383450b22162c47881f11a521b441f481d71b3123c62c585910e8e114c1a2833d0b4e176460d883b0ef623c435083e903ae0c3c185816902d616c414648f183b607bc0c98045049a025408248ef868a0cf42b885f31b6a058c4778515210a115c36885b103de00ac1898a81051923be6da816300b215a42b78b331fda1a540f89127264923a646c834511bf439c35848dd8be635aa1a1c34311b31c9c17f88b99e421ac21a1c4b70c52062c1a182fd099e144c56f44eb8e02159c75340638e2a2e0416f806309d64572449c76310a30ac4358407980f21ac2409cb2b26da443a2dbc3790d722e144518005030e16da3aac5710be6327c2ca439187222c9c06386f4877b13bc27483cf07790c960ff871f0649151637188c10a8a23e2351c43509c917060c08c308b7317e42b886190cfe16e40c088f9018e00320f3c5f90ae219a40bf81e70b821a8c1c68594821f182c38f86a907d21a840eb82990536043c35e8bc70da10fce2c685a7049a0954082845d055607dc65c821f15622caa0dfc60119a217cc38581bf0be615c42ca860107e648ac2b8839087e7017433381850b7906fe87385f30ae20b4c14c811100a63c94507804520d60fcc0df470b8ae60cf42ca466f884e3832287c17116821a5c2ce450d8a1e1432316c1a52051179e2178c0a87a71c5c1e945998b8a17cc273438b98f20e2c519450d8a1a0112273cc1b08a512f638b873d0e761434553440984b611721e9c4e5257e002a192c11705450bfe26b862b08610906120848a84d304ac4c0403d8aea07d413490d3221a00f217ec62d09ad062e0c588930c9616620c5c325120218fc47a40a383160bf430e80a312890bf60c59333128909ce0c3870a846709b40f892fb10260c420c5c493031609cc170823305fa24a42d789470bc217544a789510cca380217ec493031609cc17082330bda175c4a38951083602ac30e914e85c3151c4f8810484e7062c249895304e608cc17e854711aa12bc5d2816b10ee379c7ea800484e7214444d88528317124c17082e320b6062c2a3823304e6254c27388510bce19bc7bc894684e71714170861d20b60b8c249866b08261a9c34f82ff03e207bc2b58929177217b42eb89470bba25420c5c2e10c3a416c249816b04e6251c0c584130ad611dc1148105125217b4119418ba0b60b8430e8273128e05ac24989530bce0bf42578fd51f3e062a17ec8b9046509ce20784c520c108ce11983d305f908ce4a18273125208cc432886b10c6287c50280490e26239c249804d08120b3425e8e95129512f629c912f229e194c6c689508813418c249423391ce124c11986f685fb239c4a988df05f90f4e1e98bdf10a50f4e29c82e320b60f4c4a384ab039a103c1b08b83213e0fc21e9c46512a6124c1bb83d3091a128424d890f129205ac875818a87a7239c24986f708121dac4ab42739286239c249804d009216bc0f8894707a6252c1bc8539097a0b3482d875508262da45c186a70c52243c3058273129e1bdc5608863129228145f18ab2897b14e42d7894711ce124c4f8912f229e243c3298951094212f21e9c0490e2616bc4a388e7144e124a119c49307a6254c46c894b0932124424a890f129208cc4a34215842a187246cc2d112890f4e4a1867d05fa214c0378bdf12a20b341e942fd8092252c21289430cfa239c24988530e2a226c397885112a21c4c45c82fd0dee251c24c8491121e25241278f529173012433e88530e261c543978ffb12a2226c505894f10a2252c21288e7092601342a381051172416c79781231e5a0c9c4a38351098a009420783a291730414249854702d6093442987150e5e239c46c84c1106622e426291c091ab041417081e511a921fe8b9887f1485102620480490e2619f4428886b143e21944738493009a01243b98425129601bc504440980921c4c20489490846239c46e48dfa05e237a473c5fb11e21e2a46fc86511b219f442948dd90c62d5424948d980922f7c4a58425179e124a46ac24d1b2e151a451c66b19f921fe24686b925f62aa4002816b1faa1eba07cc285062604d407c45ad960e16b22fbc5fd034a17da01ec57100791c8636c834e8dcb109c8c943ed8b9a0fb20a4c5ff02911b5636a90ee8c0f108c30345f79c961b9213fc5f704fd01d601f8074850f1c4c14343a18aea0e82344c5730d11153e29b88a2899b13342a7451f899a1c82276c4cd0a3d046e266811a878313341e043c3899a0f0a005c4ed00151396272800a89d313a4005485fa09e002a08bc11700150436086800a87770eec00545078a0e002a285c50b0015143e287800a82130424005410f821e002a08ac11500150ee61dc800a8a1b143400545458a8a) (ReplayFast.packedGroup 6 0x66622e83e70e3e2f0426780490cc636d40cc841b086e1aa40e880050a620ff435141999ab6169c22984cb0bb2168c41c883b0f461dec0cc81db164219ba1f3cd5b0b4e012434c85c50be618242cc84cb10761dec1f3869111d61172348c2ab02d609ec1f0818d0619066600e8255033119be2658d5b0b4e0aac0fb8aed0d221174377815b02d2007412a804501be05cc99143e7855607dc38f80490a02141402281ef02e62bb4926923f1a863e2c0328d11086a19ec92384ee83cf1ac40ae871f07e62f0426782fd00921a64330858d0c5218940f385010a0a439c02281ef053a17142f9860b08a623d4511429d9abe1aa40c682b883cf1634249815d00921a64358871f07e62f04267866105fa1c3c04b84a7000218a41f382cd03ce0a7422e890b0f8e287c33185991b6a114c3fa841f084212e429784e9186a22bc1a8848a8cc71c7c08a853502c613a42178758853b012434c870f02d60f8433180050a6a0a742b5841921cd198e36584cb02d607a492284191dfe2c84917875b095e1714229812309710f8620985310ad50a7638f829c83cf057402486990b1a0f9c16782cd09261ac438f83f31782133c17e80970c520a94153811d0f220f840f3816b1686001414ec1150a6a0a7435f84e883cf079c00286ad02c618ce146830c83cf01240f4830b051a079c08743e78c521ac41f9815d0e3e2f0426782fd0c4a163424980490cfe025c25380010e560f9a312c4930b1a0414128860b03e211746af818d13e10f9e02486990e1e0f9c485845d02d63eec210875b097214bc2b443f382ba1ac431487270a064a2a1f3cf670f810576358815d099e0f9c58c82fe87cf1ac40ae8f21099d0d4e5a1800482bb025c2538423000218a401d82fd0cc61a6433f86250b4e0f9c0ae816902c636d422988231066306c45785d906a2132c20d86a9055207bc9a4415d812e000425384230cc619fc38987730d7618cc3b787ab05fa163404b80010d62129c211803b0cc61a6433f86250b4e04741f386290cc20fcc6da813d02ba0b5c391879d101e19bc265835309721b8c7f688a508ba1bbc12a801d01ba02b4474c11102b1229616b8b83095e21dc20c8569114a13b21a9c423091e0d4a337c2fd012e000435884a7084600ec33186990cfe18941f386290cc20fcc20d86a903de36d433782d721ce11a6083804487e7163421186990cfe169c1f3845311e2208c87388331686306c45785d909960fcc21b867b08063f5494a848d0956117425c852508d10f9e1f385988d77198c34c866105fa18942d38097094e13d401d872308461c4c35880010b1a18a408f86bb08a623a402288ef11e2171454e48f18832114c2d384230e261aa434f81e9228a00142018401053e0aa426585d9153923be20c85a7094e056c0b1816b08ba009c12a80890e9e18241a084370d520aec0f48401000923a608f84a70846010c0f784ed0d22056c0b5845d04aa02243a788318836308a3a7c45d094e000426586ef20291a469228f9707d201940028691248e15aa35dc11f05fa00ec35886290be636d40b186bb06f6011235dc2fd007618a4312866f8be636d40b180590ae2325c595818506760a7c7f68e028cc30bf401d86290ca6004c2f98db50d421a7c09e81ef08321984022811f0239189631284b905fa00ec30580970d6218a4337857103ce2d8400286ad8c1607c40b18b211f2d19be17e803b0c16198c358862903e201ac59083e921ce2d0c0db816922a1189617e803b0cc619fc34c8097094e1c4c35880010b1a1494312866f1ab6124a337c52509ea108c641904508ba0b344f846258cc619fc04b84a709ea108c38980010c4a2b62331c2fd0c471614358450f9922124a22ad10908322e0a084c10904911146128845c863b0c7474743fb8cfe17d41a1c71506f107e644d86990ca6004c2f9905481a3182c287409791b20d0c2658629012e0bf426790ef0a262f0485b8745097a0b0434c86b50d6e0d142ca84590b8a123425184b91b4e188c2fc8452812f2364314809708a203440208043083214443ff856507be07f421483fb07850346228862911b2025c64b84530686132c2c681f908aa19c42cd859d01a2182c69292d508ba169c8118bf1097111560e288bd106107e66b78c970e02114c265858d08aa1174068809f0452166c2ca84930bf6169c08285c50cc612e41aa81f9149e10a470a466382d619bc8609085010a351c10582cd1de61f0222acd6f192e114c06984550972109c22f8bb3010a241477b84930bf62acc81182510d3216542e2820b149a306a22acd6f192e132c24b86630cd9114631488d9012e325c1a184cb0b1a123425184bb097217d422e845507aa19b422886628cdb114c1aa84cf11a234dc2d3880f01d617ec7eb46638d5a107c21284ff08c2021433189050925198e05884cb04a2082c3e087c9140a1e8c7c080db00060b3400e815b1596169a22ac8df08a312ec22e84a3097233442298bf10ebe169a04bc8d9068618a41a28d6f099e18cc04b88df0b1a12ec22e84a3097202c42fa848d068a35bc0d8833d09961144715866308a617ec1aa8bf10636169c2128049036d114625d845d094612e42288455091a0d146b784cf0b1a164433681f103de169c0228255003a047c0b4813b0ede1eac35d86990092237421288d108a51aee08f85910b1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ec39381e70272106c30484ab0d520c142b6413982720ab435841398872071409c829d005632a4377845d08a6169c26585d9033e1a64009861b1bf6133c27882a5008a1404108822b13ca124c0458a0118fd08ae211824d04ca124c04584be842310e414e802b19521bbc22e84cf054a1624108822b049a0994249808b166a31fa115c423008a106414e819f04560b4c17c82cb0a3e15b48d584751a1508ae2d384cb005632a422e801d08721bbc000866f0622022c12d815b1cd108460f4830105ee061c1ab822b0595071609c829d033e08443378203038a01141ec81750b3907166fd8139008607bc0e28bc50d52357c2ce855d1d910a761a7826d0c1601ac3af80291ac201120f3cdfb0e4e18a42b881e683ab025c1218439001a18a41fe86a303aa23fc2b888f905ba058c06393a30ad62ad4460841917b23c6a0eac6a30486003404b8629033e08440ea834f04da07c4139c06b00524e6c1f4421185b60bdc1f441d58d46025c121862903aa1a7c350841303d20c04108800483ab025c121827303aa0a7435842738486025c53e869c833f45c416f81af170a067c13946a387fa090c04b860b0c1200ac654869c8cdf124c13e835707e6061a1fec8510e4d090e21c800d0c520764209866f04861b6c2b5872705f20c145538b230ef24ad41fe83de8cdf18a400681d9012e228c34c84b90272174422980130ce219bc6fd87268ce3104c6af869f03e207bc20085a7008a14041ec85250552132c2ec91d68cdf171430484cb0f76140446f45d1882618a433382710d3e17cc39341e7827217cc7158a491b65076625c81d90842079a0ecc4a703b21ac223cc1631e49076600690e7055a144456a81d883cf025c00681e703f34ccc35841e7887212e400680970c521a640f38493058209f48848727099e198412181f9091a418430142438ad61b6c1828c2283f31a6428083d90a4a325c2038b210d3e07a433d41e78d3212e4152800d012e1ac487382b10e4e133c3af86610b4e079c22e81d90116096c2788b351921079e20c865902d62dec229856b099617643dd8500801b025c314800d0e4e21443a28c5b0aaa154c13881ef080602a650e830e801b148404b8629001a06a45e081f9097a1ae42cb84cb03ce12e40548425040a2aa425384cd091e101c34841e797821ae40d486d905b607a42e890b70e8a10640f383f308f2090c1818efe8ba3155439b830e8b2f2f0435a841b0c122cac35485d1216d02a625e84b9084a2f0435a81f90352148439684070d22165c50e8233099a058c574400d812e0b1c04b84cf001a171430485f308a6182c015866f05b607a452e86290d7614bc351848d0dde109c054855307e619c2054c09703b207f422c851f015247fa351c4cf001a171430485f308a6182c015866f012e0b6c0f48a5d0c521b4c35183f28da7025c267800d0b8a18242f984530c16169c015866f0d7614bc26582db03d2297422e801d0c520d5c24985fb04b61a742788555061e04e433884a709da022c21184492302202c0fd91548ce3155416d90851a8e19c436946bb8d321984265809705b607a452e805900ba148425c84cd23ae129c27f869c8cdf132c29080970c52187436c8699097219848eb84a70cde0014209853108063bd46d39085091a219c396466f8a6a369c246872d04de0582006c0970c521a4450e84cf001a19bc00281e914ba1aa4351c5530d3b076435846918826100c34f466f88a6016c02c853f0a6a14ec8a28699097234a421b85a7099617646d388bb0e5900362b88db50e06058c0aa8ab5001a2f642cb455b85461ac2006c1810019101e2e285f30c12114c67b84ca8477104c1fe8da11511076604b862903f60b4c945872703b21c7c14d871f02560b4c0fd90e708320a8c08a81e7181e14bc217829d09ca0fcc1db800483cf1064122824b06020c0c1f9823b0ad50766314928b099e025c09586990cc21c9c0ec812b03f6079c81e860b03e222ac1f441e7a1ce106494581990bf6124c267845d0b4e096c0f3829d07e61b642b5856502b6123425584a30996129c00e808b084613d473443f383d20754352429da1ce106416981fb0456092c1818eff08f215aa0f3d0e7083204ac34c845d09721094292829d03d248bc59084530b8a18240f3429d8332124c22e85a704b6439c20c928b02561a6426783f30ad6056c0b1830505390fce87382d303f608ec1808ae30fb605541c9c5f31b6908ee20c8b210d4a491c81341d9812e0b4c0fd81d90535079e7ae84ca83b3025c314928b0e4e0664249812b0d32117435b81e705a60c2c13685a7049a0c3c0b1816902b60a741f986a50532076408d823b0ab61a8420385f30c12114c2658ce7072612e21f9c05d03f6377412583e78532046c96c429d8b4e4a2c26782d303f60194002866707ee100c6af8453030e15942e286090496123426580ad1b4e007425c80dd09461e742538a931cb9079e35a80970c524a2c393819905a607ec0f881ef03d2079c0ba85971c560a6434e81871b42092c36c8c0e83cf06640f881e903de0b4c02286b503f605d4715859b0532061c19d87c283330b4c0fd826505563f74186821f02c64b6c14c871f02bb046c03940978c52163404b86b102ba012438f86990cfe0fcc5e084cf05fa19840f382ab07ce0744348819883a314042828e090539) (ReplayFast.packedGroup 6 0x3bfc328431f82d612ec11f865086130934082819100ba05940f88051064e03bc0b592fd09760bfc11f80331af6011217ecccb017106f625485ff07422d847304051804a185c02881c703790646004854708a2124a0b2c3090cfe1f4402e82fd0ea605943fd878b0c520414324870f05fe05ac0c884bb0eb603bc797430980ba19240b2889285fb041402e84c504a305ac32482ff0c9a0f5c6c3419198b6361c46283d700890596004825301460a744ac405d8012017412980a312b20a7405189590c7641ba02ec19109260174082800904a2192c126845d0b0e05940f88309055e1ac20c8c1910c4201742c380090926094422e8ad102ca0b14126830c848b12cc6ae4191832218ec17e419180ba1c24082824d032207c431e91148323017438480090926094422e8105049a05ac188889703ca001430e934b0ad60f5c20e405d80120414122805d0146094c128845d05fa14f40b582ff063e06443b0431f8a7a0fdc9d0856a85ff07ac0e4930485fb2b441628762853b1da46d4405d848a0174568862080bb0914082824d008200fc327805d00b62f0450384c0848b0024082824d03e2182c122849304a2396c22e4245820a07c41268e5b0a8d064616c86b080130414126858d0a8e00240c8896903e2182c14e896f119206ac31d863d048a44520d5c1f11f7a357c0d542a18ae22d8214ec58d053a1d1c082819112d207c42c689430a8e0934720816b04ba4bf20c8c58d0012064444d82a085ef14c427240cb855a0abc3ff40098b1a032c6d4800905431da43e840098b1a00242a3824d02d60c34122c2d912b5032e2c68547049a00243428104801316344a18547020a032c00489690bfe259c720816b048a1f4412e829d8eca25b212ecaa7058a0ac458e8dfb0832476c53c913d0dfd09162a3816b11aa187401c841308ee15aa004c0cb001219f412284328197163412e8da9019645a212ec10503e216344a185471c8205ac723818d12b503e60f88b83095e1064242856901f22a9c5e242458b1a1dac3b4896d12de090e38a872e837703f42398568832345a42c640cb8562256a004c58d0012151a05ac61703e20174208888101690026082858d019609340c88009082a13048b48da88197151c0c88009020a131412681bb01961f420ddc54711aa187483040cb898a05ac18881eb1b0e47f2004c4c5049a0414012816b01fe2df40a98ff3048606ec1d180090a6e1b6458381e522ea032a0ddc105049a1054207800503ca2c1c065c1bb036622f40654009898a00945b183a9074604dc22b861100122eb2121c105004a1314126816b16fa054c9148ff28323151c08282e1252a005452f8190842f1f9c19742038406097405b407191fa01c20a5c4b904be2462039c6110c0200940a540718c2206b425b8d1520fa3a6c84286b50d7a15cc038807303920a8442342119d12275a0fcc439000213c47d1850283b338c40ec41e7801a0bf4267809705fd07669ca8244838b1c7c14d419f8e3e045c274419990be044428f41398a4a4aba08ec043007e13b2080c5e51d1502a6244831f06e1025e58c86b0806b15c42f988f8801b025c314800d006a129c0808513210a1c9c26781ef023a297409c8199015207e433086988333062c28a85111212144c5e284a3090a047c5518ef707263a62054c139006a129c080908503de025c08e8a5d0a261c9c0c584ff001a18a425c872d084a07e434c8525080e07640544139806a129c080908503de025c08e8a5d0a261c9c0c584cb09fe003431488a3082617446af86991dea114c2e28401023e12e43968da6823f144428a8513178a20aa08ec22b012d040601a84a7001a3b8434e4035801a025c09c8035020215ac2098a1d061a09bc34e4101806a05ac34e4035827210e4000800d012e00d40d4850318b61c4c21181ef0202058c0b5856108ba1dc4792861b04560c2c12682651e7e124a080c03518b607bc04b813904560c3a054c6a91abe1584054403589e204e421c800d012e18a40d88727099e00d42e885f311ba36d450e869902c6371c187830d03de09bc13281d508ba124c08e84b90a4a324440086b10fca040477c411d82c617cc47f88c1176e2f642ce40358e4e06c409c800d012e18a408e84cb006a067c08f81990d520fa42b084c68333186c21c81f103de00ac0ea8ca908ba1bbc0cc411f8c361a6421c860b005632a422e86ef023e07bc0ea8199838a124c13281990a3e06941c541c58846133c0d884390002355208fc60b0b4e132c0158ca908ba007421c86ef0b8a114c278811f0116096c35882d3061e056c2af874f01be107c91387a0823f124c6218b390abe085a01ac45309e212e424781c5023e171430585a703ce194c349803510662a4c108822b85a61ac2108ca5d06161174132850e83cf33f477a86991b4e075628085050089071620c84130ac228746e3830f0b4e07bc34a85d9008a33f42828da70d31047e22984b9084210e400086a90d3e07c432985a70bb2048a08ec4530e4e10e400680970c52106c3048437252a1aa40f481c50972171c301811d03f219ea08ed29508ba194c314806b0836133c0d884f10872000445184010d320aa43388327023e141463a811d0a4a20043d38b470fca02bc87241c58c12106c35481e900d64a540138437033e12ac2364139801a025c314824303aa)) (q (ReplayFast.packedGroup 6 0x7e41ee89cb024a254c369825f040624842edc16b22e61c82092c6792426108c042879510b2285c54f812483f31c3c4cf8001009a1c8c0fc89530bb619c420f84230a5e39e44f989210ea6263c0458a5110ca2be45498aff187a225401893a88bb7097c101806d124107e633c9213028e108c042870517ee1b244128801024b15f40fc86291b2900c609280308a9b15344e489d70c56176c34680010d9e002433046cf8236260a2a6c7690a9a0f74346804d133e270c4e5870f0d9e00244a986d38f6e44b22a6c76903c61a34000804d133e270c38786cf0012254c2a6841f084614bc4f98753106915362a689c28d9f1a3408d897c8d9317146e887528237046c5fd46bb84a20a7233cc7170a0621ba0f1c1e30cf21a8e34189828cf3078c3b486788ce30004338899e8cf31a0c4be467192a61536387854d009a1d4c4f5431988462bda0f1c1e30632002434680010ed2272431585db0cc32c0c37b41e383c60c64004868d13ae267c4e191bd12a615363878b2f12763f24042808b24d624820f1c31900121a3400087530dee219457c81e3009a1a3418c800900021d4c37b88650ed200044eb91bd1ff10c6634686790ce2046e28c811b0cc1092e251842708b20c6446685650ade14dc0b58b31060d060e2518c41084e144c6ca81470142053468940e98946109c5518c410a26153c50e800503060d5c8ae80e90a3629dc85b8d4d1ded03a62a78a1d0946109c5518005030645741ab851308b2310418c80e91dee2274125439b8736042c46d8fb90a991a762898bfb12f91a5656890b68d27128c21385131b2a053422c86fb06920dac372468d8a2619e65fd867192fa19be3b4898287a7144c5fd8717085212f45e08fc503924a8c55383d31fb119a672a88228c8f1c042b343cf8e2619a21dfc539034a0efa176c95f0e26191a164c35105510ade3cd857c82bb1c548b682c900360f3c38a8049056e07dc39f8c5b10e2318c6d882ed02b919a602684408cc31c6415b873c8c9f343c104464995fe4e443b941458e260512317c8610e4113de21184f7268d1896033899b133a265c4c285c91b4d0dbe2ba836e8c23140c217852f036917e624d88288ba3045429a84e8833f067c1ef459d8b3a08722e0c42f0a5e120a2cec16d18b5138e25384b90842180c2714589885e27ca2c3c3651d3a1b6483a455f8a4230a208dc2b703ee1c6462d850310e2046c048936a8abb108c00845478a6a0012196c423065a3ac22a1c5710bf23b4c9d181d70b8114fe42185671b861c5c1d6850e8a5b1c5c287c52f0a0610bc272419f8772067a271c52d08b9067e21a819e825f2c74289886908b204bc577856f062a1a3469742e5884a25d2149c811052615d417282e724f2452c24544b58e2612d2053c9471296029c4a844b58bc2289a259c5711021002e2308eab001512a621384a30a720efa074cd4d01d111de3898a2688eb26542f089c8877717244e442f787760bda239c4b703b911b636f804481cf45b40fa83d501ce2c74050822323ea150a1dfd08f0909046e6d883bf02351146009934308a510ce3b286f712ae097c49244118c6e1a644938995139225646e285e104be2eec2bd440782d612ec11f43d98c5e1a643648e52879f1c5461043c180b62982089c365095619a42fe841b0cf23a740d283a90226009a174c6b118b6190c51b42678b962b0212ec59b1f1a088a0f2c51d0d6106ee7098ccf04ce330a0dac7170e761cfc0e484e509d228b495841b383ce132c21884a701de43cc1954191879e0f020b2c04517ea087c25684b4827306cc0da8617005104168d386bf262900260b281bb049a04140c8868502d6002402489f104ba017646f850123020f840c6400982ca04140dd8009099e07c4126874107b100260b286b1020a06440dd81f1049a002422985ff13e2396c0c6400982ca1ac402e81bb0c4a059424986cf001207942fa870d0d6204140c8805d0376101c3e8824d00d612e42128773101e149426582e9027205ac342848d094e08fc873440783e22da438489f081f317fc0f8816b0d0a27c47de8e5b1e4a36ec29d80f883cb05940f286b0848b09744f841e5820a06ec0f8805d032205ac4f884af031a0b54032cfd500c906ee0b28191020a0934203841108661a640f28137809200940b584c51afe09140dd8ff3026e13b429f841520c10916262816b1afe091427141e582ca10cc34c840703220414126816b049e22a40f292068867059420884cf0ece135a122c137096600947db8244882304140c8805d080e0a7614e8dfb09b21054553440782ca101c4288410883b12ec8ba8ade882304140c8805d053a101e0b284cb09ae17ec310804907b20b6438e83fd0e5e2e9441987011dfa12e21fec71d05b21cbc5d28453185e12e21ecc1650d610f5e2578252874712bc36c81a505f90e867cc8004816b0e5402d80b4853b4c143a281eb18b5094e36c8cb682cb002412980a312b2059414e438b8a061d120b2c105032209340f892fd0012094c051895903220b840b5825d20dd01760c88009020a0594107805d04a6028c184d06f12b1017618481050322059410784cf0362093402e81f10f1605ac4f892fd05fe00cc18f87f9065e12343ad84af0bea0e2c165818d05ea13d41f0438b8322041402e8165041e3d5a197c1f125fa00cc17f816b041e) (ReplayFast.packedGroup 6 0x144c2518c41084e34ac22c81b5063a2efc43941b58dca0c54598834900820f0203fc16b041e0a1425790591dfe42da00fc0c5001e04143c583430dde007c03f89591392269449389d121460bb412f808b225a140c4328af915fe3c1c327407f80fe1a6200fc1d7063a007c28181b4803f04140628ca11172003c211871121461bbc3c5877317ee1fbc432882510021bdc00f89c1123a253c8bc898a803f19f40c7801f148e251a00fc6ef065a13dc12f876f122a11fc00f41d7820a031400788b921461bbc3c5861100121c4437b886519421e2c82f405f83e2187c1f4805f03ae106455382b9216d0bb64ac8995134a14cc493855d13a10a760b182dd06210a262118d65051104be38b84bd0c862c742868b94820b03142ff800f020a144c2518427025e444c20c90b6820b328406291af018a003c17686ef020a07c42ff8211001201bc3c58723053a25644ca853312de249c2f085f90116219457c8a9315fe30f422588951216108c018429d820a031417681f10bfe003c108829d0c2106d621781b485db083c14280f885c70634187429d80121c44211824b128e0a261448fc88497108c004878b04432fe42fc421184da01b40148bc8820b22e4062c0c50422128c213810484230314003811b82361ac2052c2790582029458681bb9b2a1ae42ce40c5800e025c00380c5094e03562898bfb0d61031606a800703ce10c403f86990926135c0dd85df00da132c3a9845d180e031410841bb81aa001c03f86990e1e079c21884d70376132c3a98c071e62084641287170a1e21041d68c56837712ac27c836520ea161c3028be70a6e14ec6e88c3500f636ec2ad415d8d061ac206ac00701aa114c03f86990e1e079c21884d70a7e278206ac3dd000e114c03f86990a92079c218878b0a26128c620842704a21164193824b1a36146c1a890b71a9a0c1a03fc0490e2a01bc44d8899174a12a4229843103ce00242c682cd0e12129c32382670f9e132c11680ad0399001e003801b1136057200dc0071136001c00d81bb0641006e00380a30422080c3bb871500921cbc00d89c312d224ec4e5871301aa26b403f84250c522cbc877878681ab2e9462282cd0ca6288a00dc0070e2a1cbc10888e7014601243a3804d053a006c1108e550e262fdc3cf88250922035200dc0070e2a1cbc28e801a853b001c38a872f174a12a429c8c4505c608849948f0d091a0fdc1f8848920c2427a108c0070e2a084416f8a43103622647cd88d718a629749af4211800e1c5410881bb044212341df86708443001c1ee800911ce028c0248747009a2944432866910ca239c0518715009201345d28539059a0b6499482ed203a417a108c009000e239c0518715009a43bc0dd851d07ba40747e28513054a2a9c1ed821110ca294424686d508c5084657f87730412107c75041bb8486001a086c461067a04320c8c25f1dd9060e50e81d8824b245c12f8948817f07fc60f4081884e2964360406192f225cc6048970800f0134092848d000e275c05f8bc101021adc38b8001134a108c24f84910936249c4d9899500c227441088823106628a205fc007024a123434689a5093e249c24d89950d76250424889b30d0225644e489d70c56307438982212039001e2a6800681032f0435b851311fa116446283450d29001e0928007010200040c1878a8103001c040819103760a740b5826f195202fc01581cd143a2974773915c86473e2c519429d824a02041e541bb824a1a0c9364191824a1234338831d03220d3c3774191863a06ec13685df0ce60a742b28517098228741b0840509060c8c0c8431d84da1b6416d88ab25f6314c5cc84c10d7a1afc2408dec853b09b42078415073506ee38b831c8103001c092848d0a260f4c14e838b02d609bc0dd8ee10ade0fd450e84cd00b202021c5c7770306144c246804d0716109c62080e908b2092c9508327067e42dc3148d4d060e0d443b489c31a36272a20ec3c7016d0a7609280070306144c2468251053a10742138c411546136c1258b6f25f6001220ec125091a09441c5439b943a13021c5c7691c710a76289848d01d20e6c39642518a2605ac128841d216d060e28982c1030607d40a382650e5221bc6ca8ddf038e1cb435b844e800f001c1c5829d0cc21da44e18969139624ec4cf93a512a519861c5811b1ce50a76092838b0ed212344cf81a10936094414e898e87971da40d0438b8a262fec739410589b61ae42898d95029a0622003c125000e0004362878b0a260b041e5810509b9001e3308125071619bc003876900121ddc246804d1386267c4a9870f0936263c1b285c108461a4e5fb88250f82294c7f84007819209ec0b580068cdf19841c58125091a144c2138c4117f611640428327079619bc00487771386254c326c6eb0b010f2e28991650d250e2e09283cb0ed21e1a110c2b102d6140c1c5822109b21934207818d0fbd0f2e28983d30e221da43bb8125091a38e44d6816b092a15bc4c78415026242dc314807e863b140c287852f0b8215941e5831c8ce3123403386bb0c05198609287690cc1136e28984da8cc31a743c3899f0342126c27c898e8bb7149463d8fa50ea104960928b19130604942a6cb191ce507e65c9825f0bb6249a092c1250d4615320f1cb9304be01b44934125969a1da42a681e30d1a0004026899f0e1e))) (q (q (ReplayFast.packedGroup 6 0x171a03cc00707f61c54731401b800e013424983fb001e169c35781a90c36186409788ff05d2129c01584cb1a5632a422e9335086205d47464007800e057400d82c1000e2f0435c86b50c76165c6ca8c5b03de05cc576825c8037001c58c801b00f235bc1224079800e006c5e086b5001e29fa00dc0071632091445c80070c76165c0008bc10e2e2c64007801b001225cc3f5842303ca1d5405380790eaa2edc64b40a78be608e203cc0070c7642dc20c87450be648bc35486d9060a1bfa00dc00f000e18ec2cb802b17821ae458c807902d609bc6548aa9206a416403380050dfe1a4429085c50be6006c1018a5110c62d1c45a4079800e18ec2cb8bc10e2e2c64007841d128a25cc496891312e2108c04585ed14c62fac43284f115fe403c3a2401b800e2f0438b80a704cd001e00380d5000e046c00d40078036001c79e817b00f225e20bdd16d0d720b0400789f507a901e600d80071e7a1b1c007807902f6376c107892c82f705ec102861f1b29083e00d80070d8a3cf480e86c70cf225cc4898423093e29aa102c2c1014a09f416d86d90ee101e600d80070d8e3cf4102807904c2244a102c01b000e3cf4007892c82f714648b686b90d8e003c052921304ca09f450e8f8b1c4209c43338f8e80f3006c00386c70c063ddc432867906321b1479e9100803701e42898bfb0d6201e42898bfb12f2003c03c801b040a107456386b70a262fec3c5817b041e3b0c251808508b20c9c49685e30c99083e0bd800f00f2144c5fd878b125a003c00d8205083a083a097cac70a26128c0978b1d0e6a05a45df856f0db21a6c263420f8bc62b1c35b82050a262fec489897509323ddc4328af915fe3fc42be83270c521184943874482f701e42898bfb128904be2898ac70d6e128c22c8ec31a5608143a290b7058a146c11f8873060e0c0c17c853702f62cc2073ca97182101e607380070862129c249800f0eee04bc34c824300f2083a097c00709ae003c2d38ed5104a21043878c57075a04bc21084230a5a12e2097c00f1e66169a073c8b9025e1e2c007825104ce080c18a80e7128224c41a182430e26108c13a8932862b003c128826704061e2c4cd89c90e26108c1a18243135209d624881ba81cf0944133878b001e080c38980e7102e2692133c0a312b1094600787470e220944113800904ce24dc494893108463594497841b056224340b586cb098a09d46fd851918b609c458e81ef1faa19ec53c830e84cf099c8d742b9831a00140b1830c84eb131413a426784a21e2c133427582d61b2c20d85fd04ea316c30f8e7684cf3c8411380090e222514073897284a31c44007826702d6094449580b7125224c413790590d962154699892e84a309444b2868312f1094679082670e221e2c007825104062512128c16b04a2123415c80e712be09bc81a90590d9615a436c806685db09bc1f742b982d6250c4a4826f09364164365894684cf1c44007841d04ce24a4498839912190ac60458fc884cf3c844898f2112f2003c20e8da504a305144b94245800e1ac20f2c92d03e625ea090c86515fe04820ddd0cf13d5039e21185e30d260512052c265028e0b04007805f861607bc0bb401f8bb2369a007c01f001e186412185c6801f0294007889b00bd003e052801f01ce003c0f281bb0f16002412284b91366252c79088210486407472a82b08377003c3638029037509160f280a5001e039c00f878b0012091421282511e42208412180a3203a099c158c0670295099e218800d0996129c133845284a300243c58699139212d44ca4245814a039c02488a683cb029400780e7048a06a44e886990c1e27244ca85c9025e007c4d98425014a09144e8835510463d2a0a5d0a31ddd039e0528f2101ce0294007874703ca00a40dd801f029625d20ddc2c122da2abc3a18a1309e6058c58e8a79140d052e0a580a5001e007c3a380e703ca1e2c3968d930209052e09780a481cf02940a5824512f61974052801f029625d407381bb014a091400f800f025e1894851814b0f7625c2122c26d03e217fc7be8b53154e1904655873a829709b415882d316d9039e13681bb014a07c400f8ac70e821c1c35a86b90e2e1bb4007820501ce1e2c0a5897a81cf0b04073414ba146029c32e872d0b4620e450f881510d6221c37b85db029507960b58245045106ee45c80a5814a05760038096814b001c0ae8007014a0f740dd869903ca083e003858d0092135c229865509d5075e00382c10ec506ee0dd800701a906ee003801f0972079c21884d7014a114c32a84a71a42132c0dd80010b1a007c25c845d0c0602c40eb81050cf1075e000849300120312082c71110e90296003815d020a02940ddc4c50d7502960828007014a090c34c878b003e12e43a981e70e1e06d425d8250836b10c425380ef1d71041600380a50012090c34c878b092610c400f80d5018b1c3c25c845d094e022c21086b300df1f2c638401f803e03140da8105003e01bc2a1867e836b007c0f883fb0686186c2ff85df0421041600f804d08621abc062806f0cfe177c074806d014a079c3a984cb094e11742228492818b186c38087151131007e0628343020a007c02fc60b0c7634a42e9805e820b0b0413c8743155e284c4068b1d037501fe3c58431099603bc00684530b964a642bd401f820a0314007807f003e) (ReplayFast.packedGroup 6 0x274494a82ed0a5e1b6407c896e83af131420d89390c2e009400a83ab06ba2eb436541d3800e003c20d804d139e172494a82ed0a5e1b644b680f9884607a46338ce51539018e097805d033600c403180f9001e01343b289d113661244369406380ba04bc031819b849a080c34286cb006601aa031c00f000e00c44e785c9109204bc02686d280bb04bc018806300b903e62e480d98eca274205cc007001e013449289cf12da127c2e487b7182d018e00384ab0836018c4ee89d1124e097c24f808b225a21944368a930f4631fc29781b90ada02b40ad80d880c71d94031406d8b82496c0dc4063800e249424f825f0956001c4e7912d10d6287c43285c911660d441e785c080bb003c03189271caa0172031c765000e003c492928300bb097c158403180c6188c03184a7092600c402e84af0bee03bc036867f001202e40cd8285065e03e20cdc007086217dc036867f099618dc2d3819b087e08d20cdc0070862169c2fb84cb0c6e074a05cc007001e12bc26786370336169c2ff80b9197606e427a8fda833717dc0cd84ca83a7003c8ac419b801e10c42f28493095e079c56084410a5e17043f78b8306a2381a036c06d005632a202ec063094e124c30c84b9084201740cd800903a506c600781b083a7001c00784310c6e079c0d8cbf7104a1f0452985828337018c25384b900ba123c2658063033600c20d4c00f0842446460c82f48337066c358405d800e003c03181e7094e12e421086190862133c0188637035203bc0d885a705ea13d40b589f100ba08a20d8c007001e132c0f384310c6e17940da41a9898a06a4012839d072906a6007841b0bfa12e421086190f2a285c94a85830a420c9c1648c8e83371b2c137865905a6225c1cb40638062018c0d48585008e1fac2c28979014606a40cd81b10bfe1cbc61b81f1050a27c435a8e5b1cc107160078772835319942fe84c5083602ac353869f0c3a070c3c9417b934a051e0038d9c80c7001c42680070062018c24d81470bee264c3b28994828f001c24888490eca26ca031c12f033600c40a3817b00c6003c018812f0336051c0bd84af009a06a42ff806d09f202e465d81b90eca092c4ca417b800e003c25789c702f617fc03684f9017225b44c98cbb1aca06e6297842f090905ee00389c7095e24fc0a2852f085e074a0a3c14700c6051c018817b036217fc3b281f1050a27c472d818d130506c6003863710aa4e020bdc03102f606a63b28078828f001c09780312506051c0cdc00901d2080a0a3c007001e271c0268637028e05ec110899282f700541b18394828f001c00789c7165e24fa037c00720dd00c601885850d6200c42c28973001e01243328585014601bc0cd8009028e247448884e10511051e007839880df011c48984f508462fac8448978808f001c4c04031808e00c424686ef0bfa0d9420d842b1b120ea41a6802707b601aa018c0070062129c249845d0116133c0a3858d001219fc21880470c6e05ec26580ef1e8a169c0d4841f084614bc35881b109e22254037880a83631c7c2ff84e509d2198c86181168353003c771417b801e17f41b284ab083617046c4842309ea29920a3c03108ba129c2498047028e096c07485a6828f23fc2658493086203a45ce85a68063001c4268007006203164e380638eca2722018c12f00c600240238031018a127c3b28926818b003c0038009018a249c158841f084614bc4f985330821031600487650063003c003863712da249404582b1083e108c29789f3132617842fc886515f22a4c57f8c3d112a00c448540a58a5e1622031c007008e23fc377812f109a001c47f8063018a0292031c1e300c503163b280070c6e249498b899304be022c2fc886513022a4c2258607083e14bc38f8292808f18640238009028e124c062869882bb0abc17140c5800e10c431b80c4828f011c003812f109a003c00481470eca39541588926828f001c007892525060ac2097c0070611046e3b2895880c706e403c40478c32018c2498699008e03a60f8826d053a0bea023c007094e12e4210845d011610c426786030c6e009c2d39001099617f420d80e90d4e1a7c0f781e90ca20f6c15d86b1081a0d440fd82d3000a011c06a40e99e4a0b740b180e90a6a1d6411b81d481d3096c073c4f501cd035638f81150545018e00380630052029c84e87650661029e0f885ff1795018e00386030c6e006c20e807900c6266c4989383134501e600389dd139238cc4a0406380361074003801b0c6e018c03c80a58eca271a04bc1fb05a6071203cc0070c061df43b2893e80c7001c20d85fd0c0618a401d8397245e1aa44e3893f000a07bc0a2853502c607543ac401b8bfa07c40c0810b04da138414e85b51611003e0d88007800e013400d800f03ae19fc0fa8c2b0d61003e003804d012e001c026807908ba003c00d80070c361c0403185c6801f090c003867f009a01e422e8619001e32a4602802a80f3001c02684310926003c2d3825b014e186c003804d00f2029425340a7801e001c02685a70036135c3558763054a348c76a40a58036001c121867f01d2186203cc007009a124c00785a70862006c3bb81e717ad006e00383fb014e006c160814704ca01e458f863b0ae217cc0b987451492238203cc00707f6006c05380790c32029416e8f250409029e003861b0686)) (q (ReplayFast.packedGroup 6 0x15a41b5841902d20d2477b8462828b2be431b857c818717fc25b841b1d8a030c2c341279f7a1aa47928cd7130104960b58b4307ad042e2fe807f083639dc84240c394ee030c79240fb9d2611e427040df82d2057200ac015004902e6137816b097640d41f08161000901fe2fe84b70d964b2c0138f25073a358c028c1e900090046003863700220144218807f0792003c00384cf094e0124211845309ae0b1c3808795142e238a05ac72f0e3a1ac2028c0070022014485f89a280a3001c0088051138e02363b589c280a3001c02880a3002201fc046824d0012080c12f812b05be244c0b58a5d22e60c340f5861d1bce0b2c053ce230ced0236003800f002201fc02880490846028c0268637011a1dac4e5877310ca44b43c385391ede25f2046c00f000e0124211804d0c6e273c046896d1aca2fdc4c980b910c6131489688490a7218b2046c00704d101fe003801100a201b6397871d108d014600380110c41009613680248063005402880b4802b09b400a4025814e00a40c082fb05ba2afa011c8c9035500560858575024d004600884a7002a008c1268009004a132c377848f03ae12e2012c0070046093400a8011094e124c21880310c6e01b42d3825b004a1ecc22e406d8046002400a848d005a01ac3018f8900b90096003800f0c36093422984cf0b9a096c22e83ef097210845fb88250f8216042be84430e560832011c0110c46001c00a8011086200c431b861b004603bc003800f094e132c24784b908a6172c377848d0926133c01285a713e208a416682a50c921f3c0368085255a1f1c50b857e80db447470e80ad045a1632011c0070062186c00a80110862114c25384930c6e008c2e685a700d601b4314843d036101b600380110062114c21885cd0b4e129c249863700d600b4314845d011601b203dc29b10ba01ec32d405d83e21384136829d00ba04e2036c20b151e160a02ec17d0dc23772011c007001e0044018861b002a129c2498637004610f42218f028047001c018861b002a00442188453094e124c31b8023004a169c016c05100d500960078c871e1e209421f8bf68047001c00880310c360054246843108a6129c24986370c0611740458f0f0b4e001c007863700d6138431486531e5e346c21183510b810086169806b09c207c41368bc3112e0a7422d8ddc802b0044218803108a6129c00a84cb004201fc34c4021800e133c024842309ea079c46140158022188c00380310022114c25384310c6e186c0118009002a108421184b9095601b200ac009049a129c2498021001e2fdc3e085cd0b4e005410682a503e208ac1854015801e0214045845d098a009400a862f01f60d4425c80ad06350086003800f099e129c5fb8801005a20943b987b10012089c1bb84930cfa008422484f10d96117412d85a71e0e01aa010c08d01161dbc3bf87bd0fb2008413181df0329008e00380110062114c21884a700ba17342d386990c36106c1bb8493099e18dc03584e10ca6014422e808b024a12ac0a2819b084614bc942856d09e2056c60887c70f92211454f87a3146a111c06f83c50045066e0078f3e824b001c00784a708ba022c26784b908421dcc5fb80d90f3a203c400802d0ede008c3d584e3081501460f8828500a10176003861b08a6124c2188637024a01740a2c007001e133c15384fb011a08243e2887903ce1cc202ec007001e12ac232841b06ee133c02e84230a5e4a542b6845d02b6022c2208c710f3a20cc3e380df142e18e43b780230fd20fb2092c0070c36133c25c842100b9036615384fb011a12fa02ec00f15310046008805d028e269406c81450249052e2098038824b001c4d1803b133618dc3be8ca1126103664a4800904063194092405d8022051c4d2805d05a225ca02ec01100ba051c4d281e3000e268c01d899b0c6e1df42d7893080bb25240cd81248023001c007804d006218dc02e80490146108c008897905a20b6409580d900ce0b840a540d9800e003c008804d00ba012431b80310146108c4bc82d10b5e080c0f181ba802300c402e80d90022051603382d10fd50046003800f0146012421190a3002213d45f5804d0c6e0514168891322c200240a541458092028c00884f50846428c5f5814502d607941268009040607c45f241e5800e003c02480a30846013431b814a828b245448c88cb123d0046007800721460124211804d0c6e264c98b89cf1aca00440e2896d124a20cc8b08b1681b300c402e80d90b5e433a06cc00700ba036401d804909ea108c051863717d605140f1853905a24a5448941e3800e123420d80490c061364628811d177105160518049084613d45f5814503361c6a0a2c0490b5e10740a2890c81b3001c02e8031139e172406c81d385a2260206cc00f000e017406c80490846013431b884913d5036605185af04050176003805d0189018e15282b880bb04bc018805d2146018c0e980d90eca265424d8fad10ca44b40fc800883a7001c851863713ba264c24d81d314a210cc126800903af05ac81a872083a7001c4328af92725018e00390a3009a18dc033806301b21d944d98e55132a0d540e28f4a81f307144324063800e18dc4ee92831326273c4d881c5101e20cc5fe874926850176018805d00c603e42e485e303ad03e6003800f0c6e00c4097805d00c6074c20d804d0eca) (ReplayFast.packedGroup 6 0x8de007838e846b001c90f422f800e18da116c007196108ae00385fa844f001c3df4221801e34ca100c00f0401085e0038f56842b003c3ca420f801e2162106c00f0f2d08260078bf683c7003c26a41d3801e134a0e4c00f0ea1070e003896c8327001c267414b800e255a0a2c0071249050e00389a28237001c4ea40fb800e273a072c00713b9038e003899281c3001c4d840c5800e0b2a046c007138d013e003893e8063001c02789c7011a013c06280311382253c00880e101c6433c2d7907281c7003c00380490c6e01344d484250ee621945138a5113161374072816b080e4a5410a865081c3031402782d112f10316003804f018901ee03d8299186a1f8206bc4ff0946048429785690aca3b84766816908262cc41b884df08c5021e0039264809f001c02780d7010e14e47b78846810f001c00780e101ae00c402780a3010e1724024804d0c6e1dac4d6842518ce2fdc39590d881c3001c02780d7002200c405180870b92013431b80fb023614e421384a31566215c8ec8dfd06a2346c7b483271066116422f8bb315fe42140428ef701c603840f58bcd2559046e00780070b92012402689b1084a289c3b9899310ca44b424c892502d621fc12740fb800e028c4ea85c90092013449f80fb083e10944d888e50a72215c1a88cc910663da207dc00f009a3cca06bc04f002200c405180870b9201340d680d701f614e4251885706a23d2c2e48cc881f703ec2d7808702362194896848d0e5a05ac14289f1213600e430e841320c1046e003803b010e17240a240fb800e00ec0d680870b92013431b80fb10662194896848d023614e442b83510b42194c3b08d9f0072053420990690d160fac353411b809a03ec432912d091a20cc3e787b1035a19f42e4811b126625d409589610a8217ac32f822f0326050c14a411b801e013402484250b92319a07dc00f00922be4630892d05a23a5449940d7800e013c01880a3010e18dc06b85af132603ec8969179091a072449289b102d627c429c814b0ad903ee0038049009a03e4212811a81af001c027867d0062028c04385c90e8e24fc06b87b110ca44b43b688890f0603ec08dc1d3136103ee24a84991cad035e003893f01f6021e0038803093a021c43280d70b5e27c44c690a3123e128452840d7800e003c4e7803b00920134867897b05a222fc4d54087800e003c4e780490c6e2be43ee897b12720b442d789ab131a428c513404f809e01e60038620809f00c400881ad0386128c03c84ff0a5e04847708ecd0aca013c2098c7709c901e60038011038600c408d876513a217244ac803b00f2013431b820910662194043899522f2249c0de8982810f0044251846512b200ec270802d03c6194c49383270b421ba4412882f10821f2c4468a3501ae0ebc3f480870edd08262e48bfe83bf128c0fd88ab03bd078e20d84e118e613f20e1c03102361d944e880791366070c432912d09321254493802d1329070e00389d10b9200ec0a241bd8452101c8734197800e004425b841b09c201ac01684fd08c610047ab84df06e9046e00386210062273c4ab80790022070c4198a1f10d6221c896848d039226c408d800709fe14bc7668ee1037a264a08dc00710862be44e784390236264c8bc89250452101c87389808237001c00789dd243e273c026837709c201ac0cb914508023774314811b218a223410b86268393001c24c8495124a00b44c941c3800e00c44ee921f047a273a0cbc41b00d613f431483a68243128c2e0411b801e001c2948751059a0b3c4c0896d03f62f0a06bc37706b101e600381210062433c00886370076046c31087650ed6250403c87dd104a20bc50b8a4b140a1dec3e5886b1306070c4d98197111e035c49388a11329065e4e8896f220636b46c681430326197c14a40d785da249c7fe80d7032d070e007804d092a12644ca89270d9622fc27f41bda2f22492090c0070062255c00389dd127e273c867929b01f72be457f829718c100c60038031138e1d943b589c91386347c4bc406da4320d22018c03101f61dac036810b05061cba085c5ff0cca1cbc61b81f10d6a1a9c64a82ee80db001c07d803101460044036810b10ca161461b807f10aa294437e89750a72153c309410b8b0a2be43ee892c81f7001c01881e300d901fe25b807e8063001c008862100621d944ac810b03e203ec2f08995096e195a07dc007021617fc0268637035a03ec4ca929f14a2123424a84a11366249c215816b15ce0bf420383490a7606f207dc00f018603ec4d984ff1e320f62085c0070c6e25043d4807900d206b42468a1700fe21ac4ca88a1092a260c49389b3080e153c87381248063001c310804d002218dc4ee810b002a25b409085e10de6264c06180fb006226c427f8925024f02c40824121800e18844ab80110c6e04843148c0114a2049c4c984a1124a0bfc18f4127800e00440618031067226c2090c00703e217fc093410b800e255c31080110c6e24fc3df81210efa123403f8993092a1284104407f8bfa106c03f810b210a07240e186a71e4a058c30a4121800e24fc31486310216264c0908a511142123424a8209924a26c4875816b080e153c12981e9266d0816055872f186e379c35a90c683cb199465941e3800e241a0efc6d910ad06c629287cc83571c7c2e8419b800e1b5a0cac5651dc2)))) (q (q (q (ReplayFast.packedGroup 6 0x14940c582430286108c07d822b042a07cc02742158ebe01ac08281f121ce192c0b48313061e09b4166822c841707ec30480b9041608cc01383ef042a439c1808caa846702e4255818b0c12106c1d4881f06c20a2400281e901bd085694a816b16861b62105c0b90956062c3af81f109c20a240b48fd501bd02a602d853b1546031c05441fb82c6106c0fd41ff8c96182c1f441fb8a7612ac2b6419da10a07bc28a864b0e161aa46af855306e2047a0cbc515147504563b280cd81f6038407180378baa12540ce8036817312ac20d8f410aca05a436c864b03d220c203bc015017201dc35880150172051c03bc19700ee085410381630a6a0b5c08a80d502b207fc0fd80cc840f17cc792820b02d2081a10ac1970be615c40b581df04160854280837b03a9085608a85350db6092466b8280841717cc79281d1040f192c34f86a1083238220e8c505055e043e1f08352820b1d7c873822880ef1c7c668842909fe041408784b321ce06ac0c68f25000a01dc0f4828d0615065e38f85f30ae214bc2178b61032e15140e88115077907462d68324832f17cc0cb857116c210bc29780a50e3e32540028115035613bc28281d5079a192c9c34197885e1c7c27f84a31f9a11620a3c19f1305041627f84291ed502e605c8147094e114c34c8493037200541158013020a169c0e884b90842065c26585d90245065e25385a703a212e40c9841b0c12077c22e80271f7e1f3c41992e30b1a065c2d483a4832f1c7c1a0819683a3129c0c781d3099611742ec852b24cd051e0dc80b9002a08ac0a3895901ca26944e881051282175c0e889b31caa124498c41d1934a063c0e98995124e06ec0aec08b10ca2bfc995414780de051c3b280fa828f02e411581d1028e081c3b280e302ba2a1c0dd418782d609bc5969035030d081e05c81b9002a04140e8822b03be180c3b28253009e175c0f0c0f90ded077e94a816b0d9614c429a81d5098600120e8c1b9002a063c0e981050eca051402780e322f2175c03d41058ebe182c08290e70a0a192c0e841d38a5e05ac5c184af0ad2106420981d521ce063477d41b98372260a0ddc5d509361bda0dcc6b1033f1d94023418f8a5e4a140c785050c95063e2979285106207bc0ea415d81f6038c0708235268904962eb85d5125d02e600a80b90d62005405c8047002a49fc05cc4ff020a062c01584ff08521c7c0d5810f000a07a406f818d0c9602e47b5828d06220c2c06590e70ac615641a2819e81731c7c08784ff085202e416981fb024a0d1433a4125a1ce0782087c4ff0852104c2988da109ca192c1db823a820b07c43af90e7021e192c0b483e102b903de38f86b08187094c0e240bf97d2263203dc86b143e021a036c50b0a0e011200ac0310c46005433f861b0c3223fc0188431002200940168124802b00c43118014803345c416f86b9046619ac3d7401580da00c434c843103260044117867d0032167c016818f002a163435880c3037a06e425c845d084a02c41418215020a1d2c1678845092e28d42f883b10f2220f2016c5a700fe1794265401980da17140188699092610c40c98011045e114c2e585cd0996169c270806b005a18a422e81bb0b1a1ac405f9145042e03dc27881df054e01ec25c8525084a0a0c10682cf103a00640e9407ba10a144425b807b16de06320efc87d18b103de0f8841b096e03dc2b2845b099906ee01880110d6200860fd84b70041059e842816b080e439c0228167230e23b2036c0310d3201e4036820b024a12e42128431045e079c14b411985a605ac203826f0231049601884930862064c008822f084e128c2a786b1031a030c2d3807f099606ec0f38069105e1f2c10382a5024a1174146801d0616076c15b41bb831a2a8c792800503d23f0a061c0110a9e063425184270bfe005406181bd0856077c0dd84850a2214541a48ef708bd077e2ff81f10db2077c5d5420b80621a64158843080f70ab43ef855500f5077e20c86f8837715a42b2816902c61064873807a832b077c169829506ce4bd207bc1bd0946109c0f8806b0c2e116c0c680d7029a439a06bc2991d063b0a036c031092610c40c98011045e10a427f80d7097206540dc85a700fe01a4265802b104a20bc502877b0f961ac40d581bb0b1a082c042806d08ba02c41bf406d897605ac20380f700da118a0ddc4ff017206ea0dcc031002213fc21481f10bfe1ac40d58f250d4e104c0c683a0832b00c40f384930862114c0ca8a190b4d065e8738c32832b00c4009845301ae12e400884310d6206f422e817d0b1a02c405f84cb0e5a1144238883b0e9a1f5c99f40bf8e3e035c00884ff1d263b340cb81690a620cd419f8045031a02fa0bec011037a13fc21481f105a609b4185817d217204e20bec1fb03561c7c0be800505460bdc08b40d78022035c00884a309fe14bc05285c1032a06e2158c19324a220cc273429b8972109414bce4f04290a560fd913b11564e520ddcc8b08b9003e00781ba836b003c0da4007800e19b208ec007023906660038198826f001c09b4293800e147a144c00709d90a0e0078a1484eb003c54e4271800e2392134c0070dcd099e0078b2e84c7001c6c8425d800e214a129c007250509460039114849f001c45b424b800e213a122c00f05e9048e00781228487001c424423d800e211a11cc0071005) (ReplayFast.packedGroup 6 0x13d40e2880f10ca35cc5318351132a106c15483270489003605d802500c601dc00680b30326124c22e84a7097234642c640b38c0604f43b2874d01c2050c0a281c306e6203c57f8262801b06e405d807700c6009418c807b0b3e00542bc822b020a037c0c98493094e12e42c6800d0b4e1494069848f01b207144078c7b016613d41068245103a0ca408181e281a712e429280d30cfa07143d8819309ea083440e8879050e3164153878d0f1220fc3c085ef1cad037e00a85f304561d940a580e10486050c02780df01c603c62f6822081bf149420d84c50d9613c40d440bb804a018c00a807b017606e4047809305ba058c02d80e90be615c45ec8e2b118e28ec01780df0d1e34ba05dc01500f6018c012808f0126058c0dc82dd0ae22cac7cb90e703de11a2049c5f30ae23c94898904720d612b4002836907fe449c2b2856d0d3e04cc325408f81d205ac1379035011e016c16e80bb053a0c3473e81ef026a1964062408f8be63c94002906b08260da434f90d30c96023c73e406f884a03e2012c07b002a33440318077004a058c049806f03721ab416b90e70c6501be0b1805b0c0233442f9857101d201bc1498f97037e382c347922b0b75024e668857109760194149806f012606b411491230da1024e25d80590c0217cc015818501e23af4385809280df17cc0748150804b005403d8cd100c617cc2b8807700de00940dc90e7037e192c28a8169168608ec002869b07ca36820a8c571035a1b041c48e0a804b005403d860100c601dc037872d1e4a33442f98571004a06b40f886d10d4e14540b48413000a133406f817f0ad22c241a38461154a0b344c186b1027b1d94070814518da070a037cf250be615c42dd806f07fe1332037c4bb02d6418456a806f082616b46a3411585ce33fa037c5f30ae2065c2b44063802a01ec2f982a100ee08ac06580d700b2058c0fd853b022a01bc253845d0dde064c24984f501161ac463f818d0d5a20144608879018e079c146806318b101be00a807700f6032c06b811503f601bc0728959134a265427a8423124e2fac4c185ed0d5a2502037c06f002a035c29d81fb02c6016406585f30542067c0c686ad02b223041e180c7051a0ae415790e708320a7c09e864b0d9904f63b280e30286013c0a284230bda2faa063c0c711d1045602c85f30745035e06585f3054215c40028b27043232541c68e0a819717cc150857119a2109c0658f25000a00d473085bd03d232546e48ebd051a0942065c4a3084e17cc2b881630a7615a42429085032e054c6a3407b80f6114c34c8493032606e403b80150456032c25c8525022a129c27a812d0996123c2a5808b08ba041406b412d894e124c115812d08ba180c09e412d8c12106c3659295025a0b5c0a891450d3e00cc14c412da52a1b2c30484b90d32149426680130d22192c019812d0ace220c17581c8822b01dc03d80cb09721a6422981b9002a062c26580650e5a045435680d6822b062c265869908a612e4032872d02ba035e00f85a680cb062c0de806500560452065c07b08a61a6424981b900ee0054115820b0196129c06b845d0dde04f604580ed832631fc651880081af159c419820b099604149cb85a68197005403b81b9041601ec34c84930456109c25180cb01ae1454842819d0c9607bc07688330b3103b657f81cb0b22069a06bc4a3084e032c11f8ec316ea00140c681e901da035a08fc0cd01c901ee0dc8077002a19f4115807b13a2256408f89b3084a059c09e86ad1282175c0db899506aa125437b886b10c6331c3f88b4712de148c3ba80ad070e061c49341b7884a039420d86090316269427a8491242e2fac37b8327124e218c1549295168e157a0b3c9b3084a03944e88167132a175424a86f710ca21ac4318a930fe22d1c291877517fa02b429381b7134a13d44f68291010a05ac0828e7d128209bc663896e836f27444d9899506aa19f4032815d124e0e1c4a0416793661094072818b134a13d40b3829102df0824400416781ca062c4d284f50c12106c4d99295020a13341ff89410552175c1939216823f01ec4ac80e513a206e403b8015041626542ea811f05ae08fc0ac89a5124e13d46ac411f80f6274400a80770372082c4ca85d512b20394115811f134a13d421181bb17d621944938aff02d612c461f8b42823f27444ca85d512b2109c251822d03fa032c28a90850c9607bc1198927047645e42aa856110d63bd450f86530b420d4408f407b80f601ba08ac1630232101c1bd816680f708ac03b821500f604520aec75f03e2439c0b7851502d249140ae416f8ebe192c022816f036d05760f8860b000a07fc2098d751b41019625d8119037a05ac203802b21ce059c5a1863f03de0194002407b842a06e403b801500f61ab416b823f02b21d940a280fb01c6013c0a1815d22f1056629d8163095e02f45c1856902b210640968288847f14ec0b184a3047e15a46f78f9680f708540dc8077002a08ac3b280fb01c601ec0a18423155606ea03dc0fb01c6175423290eb04e2032c0fe908503de08cc0a2807b22f108ee189830f05a60a32119c16b25fa2d0c18780050db20c5a0fec46521d6128c0658b7503fa4e74002818d06e207a407680df060d08b623284a30c1606f40f8819d16ea07f49ce80df06e20c1a10ac1b900ee1d9400a820b01c2)) (q (ReplayFast.packedGroup 6 0x80441985a707fa132c0178071004613d42534023894e12e4012845c802b002400a86b0804300240088049001a135c0c9822b08620f7431a86b1002a0a6a004c01100121cbc38e8019801a08f2008c00d00f10026006822b002203ec08d80790092008407084250012013c00c8201038500660088009009e052c101800d00f2012401080e1084a03ec11581c1028a12640f94009801a01e4024801100420384212811b01f6173c026822b00320024018806501c601c412181e08033004401080e1001a01e408d80fb0b9e052c026822b04da008c00c816b028a097c2a84011809a003403c876b04ba08e40088921006624ec2eb805d10c6281411e812b002a25a497189ac80bb0034490825f006208ac8bc86f7131e38e40d0814f094a2acc28a8ef68067003412e876b1242097c018807900920134115823d025600544b489ad016210942bb898f00e2267c27a8024802300343b58079009208e412e804d045600844d684250022080c49d81c112d2208c00685d70ed626b4026822b0fa50046006807900921dac01089ad084a05ac11c822b050a00640048031002200bc517898f0dee21ac4318a1f168e08f45fe82d90a4233349a2402f850a003403881368033003403c82df02562f948b9830d03d6379c30e80188043003403c80150479006605380c4802b0b646be4011802226b43c3849500e6263a008c92103421284038898e801b0054006800901d202dc00883c70812124a008c00d00120054074824d011e05ac008903500fe12ec203802b01fe058404e8f25000a011420981ef1dea15bc01992fc802b0054051800d0012006403180b70406102200ac00d0012093402e8493005e117412d85a703e200543af860b04e6192c1288169143a391c189401580ba124c006802f08ba096c2d380150972114c34c800908620084265872d0b96369c0be884a80430044249800d08ba096c2d380090c2e0084425402f802a017425c800d049a0024037802f00ee00ac03d84a70842114c05b84cb0bb21a641158013024501ee0b590350976101c0b080ff000a02742098fd50c962a2203bc05d0d6201bc0c5805d002a186c09681de80df0174006800900220464358405d825e003412f8203005e249c006825f04060174017c1f1001a00244f8822902d6287472384130c16004425d8fd50ade00cc35240158c3601dc249800d0012093411581d708ba096c2d381f1053a00bc305875f002a01bc01486ef094e4e6c6b0808b0db2001402280ed082607546d0402f89260034126800903ae117412d802f0b4d01de097800d049a00240eb825f03f201763b28144802b106c255806b002a01742c984fc80df182c0c58e49116100be0088195109500561ae8361143a4bd2006c00d002a0134311402582de3242011c04900de038200ac00d0c4601dc012800d00920054115802301c2070c212807b01f61994085906b1a1a0d4431f8175005e05140cd84990fa901ee024842510461f3c03280e30b5e02a402792e3028901962ea8476804701dc012800d002a008c33285710be6042c46e8c370c9618fc0b48175005e0a3484d8f79161d00be39786b70cca41ac61b85f30ae23af401790c70175008e03b800d01460124115802300ca02e403d89ab133a039c48f407b8c060c6406381f300f6083c498808b153e13d464040c783e624ca05cc049017212744ce8939017603c44c640bb82d6106c26286cb18a200cc147830e8173012418c80a900ce049467440a982d6106c26286cb252a3144019853d0c3a00e491140658046003405180490b5e1614054402380ee003402480150456062c0118065017226ac4c689390bda11da05cc72d024a1bdc4328efd130e24643dc893280cb005403b800d00ca25ec25d81ad1d7a3144203868b16d205ac01c830f224601146a388090ec2154c7b54023802a062c03b8025001a0124011858512f608ac172872d10461f3c43286f70baa261c469895c804707c430581ad1d7a008a03bc00d05a21ac403b800d002a30dc06b4077801a012405182d100ee005405480b386f21ad4024841b01722cac52d8169051102be1bc8539170a012c35b848d0dde120c0fd8686815325c44b990ad044101de00a800d06f229c429c80cb09462e1442b804b18ee19ac2358b75093a14543258d9e809721dc2584025801a04ac358800d05be005401286650ae217cc78e4025801a0094025812b0146011c024831902560064031807680f7247c0f9890c80ef25ec4b98913125a13d40e74063904e09bc0b58db8809700341bc86b905be1adc15980190a7216da012c00d02561ac400a800d004a012c00a800d05be19942b885f3229e1804769906b07ca405a025c22b002a0034012812b00921d1c33e80190316018c396804b0dee049448f898d114224e2025c72d10d6218c50f8b4712f625c44898975268a02bc212804a80c70b7c25d84070d162972012c2df06f21ae421382b314e206bc25180a8801b003430c861b002a19fc01a853b0be601342dc816305ba230406386b0801b02ec03b8063004a0c6403d8015001a039434c8959136626944b7849109ea02cc2df892705222654058860d17d6202c23787a507020642059c00d12b201dc03180250632269434c89b30372005403d85f3045604144a080b30a424a5407889948167250407286990922) (ReplayFast.packedGroup 6 0x84268813080fb0024010827b05561a12010c009028e022c01080d31bb6041403e876b0219034e00480210116051c26487f681170464069823d0116051a08cc009028e01f411e410d9242098449d409b801205ac72c80451b76026c73e41098be6042420c8a828213002472c8de520d9005e00481f10bfe005c04f89f10d0a442420c883719563c940ab86da81bf013c12b81c28183070c12c814480b70024051805b05ba1bd472c80c106660d7c44f4035801207d40eb80250212043402d8537006a06949aa80de822700240fa85ff03021bb40f882130fda2914866836e817700240c08213219a02ea086c00903ea060a084c5ff0bbe07c41084105809e09840a240bb8012015405d4031801209f425b8031210a144415e8e591672287422b928f0131040e004809f03d207bc07a81d501ae4c2c36d40fd801209f40b5903501ea15ac28081d5221207bc57640f58a62151a078c765171103b64a08261124d039e00484af02d627c434280e702ae0bcc884841918763bfa074c42f0a5e128c27f8121250a2dd4598845881cf002422a868481a70084489825912b5031e1e889b2808f18246c140218042011a054c13f0151015e004827900ad0316004849b0942050c04f8144817717fc0f8821101750086010823c81531e3c3d6873280731d944a085ed13290086010803900b249fa03bc5f30ae216541e680a880b3002403085f30ae221ec03b805880bb0024132805d05ba0c32059c0c701a5017600485f30ae216548848bc706761a7c333805d1e4902a62f985710b2a02d41c9853502c602cc14f804480c300242f98571073e11f40b8846705e2192a02cc18500b21d7410c4039815200e4062875300c1031601c927f01520084085885500c10256004872f0d6a30dc03e86650a7244bc5c2800506da37942e14061807602a436187eb00c100e611e927f015200840738039018a025201cc02124fe00e4073c00900aa079206fc00904ca07d41238ab509160b7469840d9801210a439684ff2629035e004827b15da05ac0f481ef07c20c3400281530a6a03d436d809b2435034e00481f504ca09f436d85350a623172065c5330dd1031e004852f085e07d4132827d0ad6058c79280c703b239641db8f38818f1bc412040c58012027c39640bb80121fb42ab40b9934a14cc0bc89b2815302a411e40b7801207d47d08b70816b00242b8936c8167075429a81088153106c010927f0cca0812053c0090bfa15c49b68b2b008a141400485fd0ae24db4595804502d2023c03f809d07c23c9400281e90251028e2fe8f251b6a358c10b81e903de011400283db081902760b185350eb102564968e3312f1024e00484e108f22aba047d07502261b6203fc00900fe0154035407b8012006c03f803d04ca23fc2b8809316561d5a03bc00903ea19947f38265163633f435a912502aa2dcc5b3405d81821bd2025c0090ae20a841c8403d801207d401e85b28043011c3b5897d008e008402e804a80df00240378130809725ec00480770096008407586c3122625c43dc892c80ef051c02580210d8601240c580b30c061bdc18c8094809700243618147013e02a402580670dee023c43140618dee219457c806080430084867807b028d00864bd80210d86051c03b86f7015e180c0548066812b013407c408f828e0124026804b06320822025c00904f605ac84d804b06f1022e00481f104f205ac4f882250d090086010897a8073128c04540218012051c3618021219e00e437b848d013e022c489849912e9022e00481ad085a01f404f85391e5621cc15e81ef19b21d740d7908d2066233a01cc021219e051c4358863143e28145a3800900fa027c0d6804d12b6244c6c686530b4a0d4404582cd00724c7c25183f081170124897876112ea14843e64021828e008403dc5af214500860a380210d8601dc37b4021801209e424681ad013e16bc216872d0052008c01085391e5613cc93e821c80ef00ec361886515f215f44bc4073884a2342020c00902d609ec25780fc807f0024020803f02d20afc0b24071801209f413280eb0c1201bc013807100820afc04a8e59066e28741ad83a480e30024075806f004e182413e864b121210dc418834103d227f41d24051801207d4132827d1bbe192c48483450a2206b423083df051602641da859b143a086c186830b02c60142019c009085213fc03980710c9600cc230828b00ed00ce0048345067a16440194077801213fc214859b08c2241404c84190772163a039c00909fe10a40b482bf0142043409d40718012192c2d8870b0d7a0a2c32284610b162902037c00904ca18240fa868910250196092898d0bda24e2031c009084e128c21687ff057a05cc325927280bb00244bd85d70b9e24b4075897c8067393404c924c806311cc004402f801244b40dd849f01c604c40a24025884e128c5518025143a0b6c29b9234804b002413e8265084e128c21683571cb2010c0a6887307e61b62011c00902da42142364021801207c404f82790946109c997874316761064288814d0dba058c5ba86a51bba04e200cc3bb13a1005621384a309fe1164297807916ea04847668b308023141c791400d994a0122004c009002202d4006870100120b1c008400d8012114c0088049001a135c24981930456008400a84b9084a0064095858d1fae))) (q (q (ReplayFast.packedGroup 6 0x67c0cb816700da1182001c041000605140048143093e08bc01080110256030437b804d0019004603c8003002a01040a280090286127c046801108460094027810504cd00960018009028600442118021019a01040a2849f011a025c049817b02920534071862917e500460018041028a00240a1849f011a08bc010871f0022030437b886515f200940528268804b01340614023822e04a200ac021019a00240208079002a046416981610322010c0bb8130802b000c07d80e5046a00240a1808d045e010402680c1140600ba008c021019a02da004c02100ce002403c400f81a60544288819480170b340bc40098012003c0018041028a08bc0108d1f0116039402781050016070c03f80e311420314431886d168e1e8c00881b101c1004600e8021019a109c251823f0a9e00145a1815b01ba0b0c0568085090a3aec761400b8042002c00840098082000c0a2800f0012038424c842900421c7c04680cd01160264027810503863ddc058886d0f4613fc03f81ab01c6007406e815b021d003e00a8003008205141178021009a0334011812b05b20b44060819101c2109424c800e8047005400180fb0082051411780e50046013c01380250386021c4198839143e2be440a886b0362228407090eb04e2038c0d28327049d009602080fb01ca008c0828027004a0464018811e80470084066804101a6025c0a7816f032204940d6844f05a6008c07180c1006e09c200ac0030092039411a802101f602340208145002a038424c80cb009e04145d18f768197033421484ff022a1c7c0c8811705ee0632001c02101961c7406780028197000c020876500f2272406580d9019226942118159134a272401080cd009a024c11b899481b30104493807f011626544a080ed094238ca065c765139201e400180410042034c38f80d9019205ec013894101da3ddc4328af90196028c06ac2d701a905ee01080cd0082034c2ff8149012e07c410b819d26760ae40a58667106d03663b28041139201e4001807f0012022c06c81598342250208ac71f025102de61980208133008406680410232222a008c0410042033408c82d30a122b8a005c0d3019a04b408c82d315c604541f3400980421c7c020800b016e29dc00890e70011020608c80348017034c38f819f010215d408b800a81170084066805580aa0522001c13f00f2056404c808b000608bc020804d02f6108c3b280ed001d05660c380998132010400181a2813312340208003004e008406980cd0eca27444938499094243ac4d9899502b2009420d844f12de07bc0d28327066a1ba44128a4b1b1a194c35281c70132037a0d2d3bf08be0d7404c408b8006022c0c3804103471d944a089c9034303b471941878eca060e02081828117061c21480210e3e00ec001822f0082013405e8ddb0dee21944358af9143e11ec2bd83270eca25044e8892701d213fc39c8459096e022a0c3c48d008203a427f81870e59060e5d489a48007000c09fc0670041000e010800303460334117804100761d9403c81911392249c169849f155a1f8a05ec0cd1865000e0108067004204fc04280cd017a00ec11780410eca01e40c881211392249c4d982d302b615f424c896f155a20b43d18002817b0084069809702de049405e413f829e060a05ec4a3004501b6283850b026e02f4022400b8e3e04fc03684290015067e069871f08521b02004d007001102060408008833b4dac00440d181a200220cdc34b0011065e34b8008832b1b7c00441918e8600220c4c4f30011061e0ee800883070ecc0044149829200220c0c27d001105fe268800882fb1d74004409f813e0022041c083001105e696d800882eb2ce400440eb81d600220b9caed001105c613f800882df2064004416d95f600220b3c28b00110596392800882c33964004415d870a002204cc09900110246048800882b310b400441538b620022064c0c90011015602a800882a30624004414f8ffa00220a6c8ad0011052e4428008828f0ad4004407580ea002209fca39001104f60f6800882733f1c0044137a3f2002209ad109001104ce5fa800882632794004412fa04a0022096cfdd001104a66d88008824b377c00441239ab60022090caaf001104661328008821b0afc00440a181420022078c1f50011037e111800881a707dc00440cd8556002205fc2bd001102f60b98008817305c4004409784f20022037c27b001101964358a1f010e0392020c00900421e6403c800900ca03940108fc7008209ec65c81f70556087c048833b2022000431e806f192e025c0b584d1061a2d0c06f82d709620332032c0790012010413d8021197207dc155821f01220cec04290111f8e18f40378c9700ca05ac268841916860c3415c82d7076a12c41ef876509e226cc4d28b8913d9025e004804100420aac0fb901104f632e410f8043043a0fe438f84350d81022e4358a1f132a02fc497407d80120aac04b40418042010403c80678f320022020c0090042010403e806709a2037a033c009004201f41c1804109a203c2020c00900423f1c000807d0082023411381430116038c2fc886515f2000413440418012008403e83831f8e000413d82ab011600ac42a80410dee2194549816b15da2d0c18682d70962040c3b280b8808300240108fc70556019c0b58041168602f4258408b8012) (ReplayFast.packedGroup 6 0x201443c8c59054a4bf4186868503d200ac8fd84b0802b05ac002808f00de03fc0af802b096227c416a80e68027003400180090002003c253800b09ea004c26580ef023210c400280350972044c24785a71d46179447d4013801a0464002803d00b6006c013400f80062362005c003001a012421880090002002c33f800f0972004c00b84cb0052006400a85a68033002400285ff012e07c40c4813d0d4e075404e8f24802f00340018013000a17f400b802702ca028c06a86b0802f0014009800f0012024c270806b017e3c945dc809c80270034001800f09720124005867f08620024000800500de005c2d38013099600562f2803b0369004e037841b252a1b2c61d80f4801f000c024800b0cfe16342188009094e0014047852f085e132c077800f08ba032400985a704aa179400e81e7065620944168a050f461fcc0808e2f06a20f8c1be848b015a036c04480a880270014047800f005214bc2ff809703e2062409e86a90d4e075479281632009003e297806f02d612bc5c185690832075409a81ef25f9002e0068003001200040028119006a03f425c81130b4e009c02d81b309e202ca004c003000a002466885f3016a011400c8135035a42140b4846102760cf402986b08013000c311800d0006008434c800908ba10c4002807f019a002c00784b90e5a149421280130b1a16ac4078af9002a00b4034401580aa0012009c0cd000a02ec08c82d300be05b2007c00500fe00840048081084e128c11f819b06d63f2c243400b804210a427f80cd022a1c7c069811705ee03ca004c00302721ac2002c0030c460012003c067004100160018009094e001c005869908a603ac2d3800f0972007c00180070d32003c25c85250c36002c00484a70846000401080d300e21634002863d0c7e04cc008c45d06e607144074005801a000c34c8007001601c42c6841b0c12003c25c852501d6002425384f5000210dc418914503d200142018401252a0aa422e8603064e0dcc5088ea2801f000c34c80070026114c00580eb0b4e002425384230002008410584cb0bb2003c0668119025a05fc00a40098006008400580110b4e001c34c84530272062c03184cb001212e200fc4cb091e007a004c72d003d001e00180250972002425384210042002c30d80eb019a01f42c68023099600ac003845d020605ca004c0210012002a012c00300161a6422980eb0b4e063c26585d9004201f40e9858d08ba306c12a801d1695003e13a858c8017000c218800b0042003c34c8003001a114c0178430801f003400180cd01a61a6430d8453024208a40c881e7002605a422e82cd05a606342c6800f094e13d42118025006212e42928277039100960018025094d00c629b809700d60734942885b025d003e001814f001e06b4227848d0946132c25c85cb1b4d009626586ef1185002e001800d08a610c434c800b00420094017d3730b4d0096001801303ce1c7c06680d3094e10c422981f1024208a40c8933b02d210d40c680f5004a12e469084cb0c2e2e1c0ce84e50a02052a012c003001a114c2188025099603bc2e592a6804b025c035928500ea0752005c00308621a64229809f01d2117425c80210e3e032c2d380bd0b9a163460d883b0fae002c118402180061ac2006c193000700840018025001a046c12585e9005d0036012800d0006171401080cd006215c409180b5009e17b40718b2b008a05a45a188910bba06340834031804a008400680cd0006089c04685e10126038a012c00d004210ec03c8031004a003400180211a3e00e2018c0030b8a00cc00680b50ae22cac022802121ce01040128027083605a420b8b4300061714019800d016a15c459580450042439c018802500a6061414c90cd031900c6018802101a600340198003004a18040d68903007100ce012800300421ddc2c2802500061d943d44025827e01e401280210b0a000c019876508e900ce010800d019a024a006c13f001900960918020801b00340018021004a03ec2eb802f8246013a012c00d000600840918765173e2742011c0cd01a60354017864b004a008a017c16903a1008e38f8022804b15cc02340198142059c3258152801b000c85190cf07ba16bc00687650032000a006c003011a172407d40038042019c03c8041001a05140128143093e000401980c10dee218c5a3886b0f6a000c02185f30082070c0a280e50042034c0668123009e00bc0d880e105421b8c047818d01c645f414c8c7d0332014c0ed8f250c961a82021c041001a05140128143093e000401980c100ca1bda019c031004b000c01980790042048c06680d30be6334405a8045004a02840df80df0b2606b44f44033801a03ec020814500060084091804f00f201440c580630386038c0708073001100be01080d301aa081a006c7650082000c010812301da1b0c03c802f03061bdc4a08927009a00cc3dc899504160032019c7650082000c010812301da1b0c03c802f03061bdc4a08927009a00340c787b9132900be01081231282010449386c3031626544508043005e00ca021c18b132a01444e880630e7100de325839280630084066804105a605d46a18298805f008406380258be602d46688045025a034c02b917d00961b8c0418053028d00561918174802302e430580d10f0a192c0508136801b395407c40098852)) (q (ReplayFast.packedGroup 4 0x106464b856b067605540488e7c801b00340018009001e001400580610be602d40ea8015005601dc325810d01ae027410386b0802b002c0028171014d004e006800f000a002c00480f100f604640c0803f0c960e4c0b1805c801f0034002800b00c217cc1508081012a0574371917d001e0a4c066818d0532014c0888036801f000c002800b00c217cc0ae80f70bcd002e00680030012129c00584f50002001400a84b9001e1a64332810b1b0a30dc2d386b502fa06cc05585fd16ed003e00680030032004c00a85f50972003c2c68009094e002c27a842308620004292801b099603bc7518801100a2d1c43c81411c6a316422e80ad054a01bc0b580171cfa169c042930c8037000c00580150972006400985f50b1a0024000801b024e117200dc00d0006106c00285fd0016005425c85250032004c2fa8009094e13d400084c5035100660068003002a12e400484a70016001424680c9091e01bc0b584cb1e8217f494a811d177236d40ab830d019a1ac200ac00d000610c400a8009094e002c27a8001000a023c0778ea3100e285c00784cb100a21e462c82a5002e09ac2d34017800a17fc04b81f10d0a0484014816303123c9435340158006003400780130012129c00584f508460004002848d019201bc04780af02d603bc00a8085089a) (q (ReplayFast.packedGroup 1 0x1400580590006004c2c68009094e003c25c842100021a6430c800d0a4a00440098005001601842f980b50ae201bc0b581090cce3c9404d863d1492) (ReplayFast.packedGroup 0 0x700f2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462028 : (runProg 6 (evenMask 217) (s2462028,get4 s2462028 0) p2462028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h17 h21 h53 h64 h96 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462028 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1263 u81 81),(R u71 Z2003 71),Z2681⟩,⟨⟨(R u65 Z412 65),Z3881,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1416,Z2214,Z2862⟩,⟨⟨Z580,Z4009,Z580,Z580⟩,(R u96 Z1624 96),(R u112 Z2357 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z933,(R Z4088 u29 29),Z933,Z933⟩,Z1809,(R (R Z2565 u18 18) u49 49),Z3353⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3756,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R Z1319 u122 122),(R u57 Z2067 57),Z2697⟩,⟨⟨Z466,Z3922,Z466,Z466⟩,(R Z1479 u85 85),Z2243,(R Z2907 u128 128)⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u65 Z1682 65),Z2382,(R Z3155 u117 117)⟩,⟨⟨Z980,Z4120,Z980,Z980⟩,Z1846,(R Z2615 u49 49),Z3436⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3801,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1365,Z2126,Z2793⟩,⟨⟨Z512,Z3960,Z512,Z512⟩,(R u96 Z1520 96),Z2265,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1731,Z2419,(R Z3208 u128 128)⟩,⟨⟨(R u70 Z1097 70),Z4147,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1903 u69 69) u117 117),(R Z2645 u123 123),Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3854,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1395,(R Z2168 u122 122),(R u53 Z2820 53)⟩,⟨⟨Z554,(R Z3987 u29 29),Z554,Z554⟩,(R u96 Z1569 96),Z2316,(R u57 Z3011 57)⟩,⟨⟨(R u112 Z772 112),Z4067,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1777,(R u112 Z2476 112),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u96 Z1191 96),Z1958,Z2661,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1292 u25 25),(R Z2033 u48 48),Z2685⟩,⟨⟨Z434,Z3891,Z434,Z434⟩,(R u96 Z1420 96),(R Z2221 u123 123),Z2882⟩,⟨⟨Z610,Z4013,Z610,Z610⟩,(R u96 Z1634 96),Z2361,(R u57 Z3106 57)⟩,⟨⟨(R Z948 u81 81),Z4104,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1824,Z2571,Z3375⟩⟩,⟨⟨⟨Z189,Z3778,Z189,Z189⟩,Z1328,(R u121 Z2096 121),Z2753⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R (R (R Z1505 u22 22) u29 29) u32 32),Z2253,(R Z2911 u128 128)⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1704,Z2398,(R u64 Z3172 64)⟩,⟨⟨Z988,Z4125,Z988,Z988⟩,Z1850,(R (R Z2620 u19 19) u49 49),Z3446⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3824,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1373 u123 123),Z2140,(R Z2800 u117 117)⟩,⟨⟨Z521,Z3972,Z521,Z521⟩,Z1526,Z2269,(R u57 Z2950 57)⟩,⟨⟨(R u71 Z720 71),Z4052,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1742,Z2424,(R u64 Z3219 64)⟩,⟨⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1924 6),Z2649,Z3569⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3861,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1404,Z2185,Z2839⟩,⟨⟨Z562,Z3993,Z562,Z562⟩,Z1573,Z2325,(R u57 Z3015 57)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4073,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1784,(R (R u112 Z2484 112) u128 128),(R u64 Z3269 64)⟩,⟨(R u96 Z1198 96),(R u7 Z1973 7),Z2665,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1297,Z2043,Z2689⟩,⟨⟨Z450,Z3904,Z450,Z450⟩,Z1458,Z2226,Z2891⟩,⟨⟨Z618,Z4017,Z618,Z618⟩,(R (R u96 Z1638 96) u128 128),(R u112 Z2366 112),(R u57 Z3117 57)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4110,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,Z1828,Z2583,Z3382⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3784,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R Z1347 u19 19),(R u121 Z2104 121),(R u53 Z2759 53)⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,(R u96 Z1511 96),Z2257,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z673 70),Z4037,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1716 u2 2) u33 33),(R u112 Z2410 112),Z3183⟩,⟨⟨Z996,Z4130,Z996,Z996⟩,(R u53 Z1866 53),Z2627,Z3509⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3829,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1378,Z2154,(R Z2804 u117 117)⟩,⟨⟨Z526,Z3979,Z526,Z526⟩,(R (R (R Z1558 u23 23) u29 29) u32 32),Z2287,(R u57 Z2954 57)⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1746,(R u112 Z2462 112),Z3237⟩,⟨⟨(R u71 Z1146 71),Z4157,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1941 70),Z2653,Z3575⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1408 96),Z2195,Z2850⟩,⟨⟨Z568,Z3997,Z568,Z568⟩,Z1579,Z2329,(R u64 Z3059 64)⟩,⟨⟨Z886,(R Z4078 u29 29),Z886,Z886⟩,Z1795,(R u121 Z2516 121),Z3328⟩,⟨(R u96 Z1207 96),(R u71 Z1988 71),Z2672,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1307,(R u112 Z2051 112),Z2693⟩,⟨⟨Z457,(R Z3912 u29 29),Z457,Z457⟩,(R Z1475 u85 85),Z2233,Z2898⟩,⟨⟨(R Z627 u69 69),Z4022,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1675 65),(R u112 Z2371 112),(R u121 Z3138 121)⟩,⟨⟨(R Z976 u19 19),Z4114,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1833,(R Z2591 u122 122),Z3390⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3791,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1354,Z2117,Z2770⟩,⟨⟨Z504,Z3950,Z504,Z504⟩,Z1516,(R u112 Z2261 112),(R u121 Z2941 121)⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1724,(R u112 Z2414 112),Z3204⟩,⟨⟨Z1001,Z4136,Z1001,Z1001⟩,Z1883,Z2639,Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3837,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1385,(R Z2164 u122 122),Z2811⟩,⟨⟨Z550,Z3983,Z550,Z550⟩,(R u96 Z1564 96),Z2305,(R u57 Z3001 57)⟩,⟨⟨Z735,Z4062,Z735,Z735⟩,(R (R Z1768 u3 3) u33 33),(R u112 Z2468 112),Z3257⟩,⟨⟨(R Z1158 u85 85),Z4165,(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R u70 Z1949 70),Z2657,Z3582⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3876,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1412 96),Z2203,(R Z2856 u117 117)⟩,⟨⟨Z576,Z4003,Z576,Z576⟩,(R u96 Z1616 96),Z2346,Z3098⟩,⟨⟨(R Z895 u81 81),(R Z4083 u29 29),(R Z895 u81 81),(R Z895 u81 81)⟩,Z1800,Z2541,Z3337⟩,⟨(R u121 Z1252 121),(R u71 Z1997 71),Z2677,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1269,(R u71 Z2004 71),Z2682⟩,⟨⟨Z417,Z3882,Z417,Z417⟩,Z1417,(R Z2217 u123 123),(R u64 Z2867 64)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4010,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,(R u96 Z1625 96),(R u112 Z2358 112),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z942,(R Z4089 u29 29),Z942,Z942⟩,Z1810,(R (R Z2566 u18 18) u49 49),Z3357⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3763,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R Z1320 u122 122),(R u57 Z2070 57),Z2699⟩,⟨⟨Z468,Z3926,Z468,Z468⟩,(R Z1480 u85 85),(R u112 Z2250 112),Z2908⟩,⟨⟨(R u6 Z651 6),Z4029,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u65 Z1684 65),Z2393,Z3158⟩,⟨⟨Z984,Z4121,Z984,Z984⟩,Z1847,(R (R Z2616 u19 19) u49 49),Z3437⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3803,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1370 u123 123),Z2132,Z2794⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,(R u96 Z1522 96),(R u112 Z2266 112),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z703 7),Z4048,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1733,Z2420,(R Z3209 u122 122)⟩,⟨⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1904 u69 69) u117 117),(R Z2646 u123 123),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3858,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1400 u32 32),(R Z2169 u122 122),(R Z2831 u23 23)⟩,⟨⟨Z556,(R Z3988 u29 29),Z556,Z556⟩,(R u96 Z1570 96),Z2318,(R u57 Z3012 57)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4068,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1778,(R u112 Z2479 112),(R Z3263 u123 123)⟩,⟨Z1193,(R u7 Z1965 7),Z2662,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3715,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1293 u18 18) u25 25),(R Z2035 u48 48),Z2686⟩,⟨⟨Z437,Z3898,Z437,Z437⟩,Z1421,(R Z2222 u123 123),Z2886⟩,⟨⟨Z612,Z4014,Z612,Z612⟩,(R (R u96 Z1635 96) u128 128),Z2362,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z949,Z4106,Z949,Z949⟩,Z1825,Z2577,Z3376⟩⟩,⟨⟨⟨Z190,Z3780,Z190,Z190⟩,(R (R Z1344 u19 19) u25 25),(R u121 Z2098 121),(R u53 Z2754 53)⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,(R u96 Z1508 96),(R u112 Z2254 112),(R u57 Z2914 57)⟩,⟨⟨(R u70 Z667 70),Z4033,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1707,Z2399,(R u64 Z3173 64)⟩,⟨⟨Z990,Z4126,Z990,Z990⟩,Z1851,Z2621,Z3470⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3826,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R Z1374 u123 123),Z2141,(R Z2801 u117 117)⟩,⟨⟨Z522,Z3974,Z522,Z522⟩,Z1532,Z2273,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z721 71),Z4053,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1743,Z2425,(R u64 Z3220 64)⟩,⟨⟨(R Z1105 u85 85),Z4154,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R u70 Z1935 70),Z2650,Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3862,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1405,Z2191,Z2840⟩,⟨⟨Z564,Z3994,Z564,Z564⟩,Z1575,Z2326,Z3052⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4074,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1786,(R (R u112 Z2485 112) u128 128),(R u64 Z3275 64)⟩,⟨(R u96 Z1200 96),(R u7 Z1976 7),Z2666,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3721,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1301,(R u112 Z2045 112),Z2690⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,Z1460,Z2227,Z2892⟩,⟨⟨Z619,(R Z4018 u29 29),Z619,Z619⟩,(R (R u96 Z1639 96) u128 128),(R u112 Z2367 112),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4111,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1830,Z2586,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3786,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1349,(R u121 Z2106 121),(R u53 Z2761 53)⟩,⟨⟨Z493,Z3944,Z493,Z493⟩,Z1512,Z2258,(R u57 (R (R Z2929 u25 25) u49 49) 57)⟩,⟨⟨(R u70 Z674 70),Z4038,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1720,(R u112 Z2411 112),Z3192⟩,⟨⟨Z998,Z4131,Z998,Z998⟩,(R (R Z1874 u5 5) u33 33),Z2630,Z3510⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3830,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1379,Z2156,Z2806⟩,⟨⟨Z527,Z3980,Z527,Z527⟩,(R u96 Z1561 96),Z2297,(R u57 Z2955 57)⟩,⟨⟨(R u71 Z729 71),Z4059,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1751,(R u112 Z2463 112),Z3251⟩,⟨⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2654,Z3577⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1409,Z2196,(R Z2853 u117 117)⟩,⟨⟨Z569,Z3998,Z569,Z569⟩,Z1586,Z2334,(R u64 Z3069 64)⟩,⟨⟨Z889,(R Z4079 u29 29),Z889,Z889⟩,Z1796,(R u121 Z2522 121),Z3331⟩,⟨Z1212,(R u71 Z1991 71),Z2674,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1312,(R u112 Z2054 112),Z2694⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,(R Z1476 u85 85),Z2237,Z2901⟩,⟨⟨(R Z628 u69 69),Z4023,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1676 65),Z2372,(R u121 Z3143 121)⟩,⟨⟨(R Z977 u18 18),Z4116,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1837,(R Z2592 u122 122),Z3432⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3792,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1356,Z2118,Z2790⟩,⟨⟨Z506,(R Z3952 u29 29),Z506,Z506⟩,Z1517,(R u112 Z2262 112),(R u121 Z2942 121)⟩,⟨⟨Z682,Z4044,Z682,Z682⟩,Z1725,(R u112 Z2415 112),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z1002,Z4137,Z1002,Z1002⟩,Z1889,(R Z2641 u123 123),Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3839,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1389,Z2165,Z2812⟩,⟨⟨Z551,Z3984,Z551,Z551⟩,(R u96 Z1565 96),Z2309,(R u57 Z3002 57)⟩,⟨⟨Z739,(R Z4063 u29 29),Z739,Z739⟩,Z1773,(R u112 Z2470 112),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z1163,Z4166,Z1163,Z1163⟩,(R u70 Z1950 70),Z2658,Z3598⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3878,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1413 96),Z2205,(R Z2858 u117 117)⟩,⟨⟨Z577,Z4004,Z577,Z577⟩,(R u96 Z1618 96),Z2348,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z896 u81 81),(R Z4084 u29 29),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1802,(R Z2562 u49 49),Z3339⟩,⟨(R u121 Z1255 121),(R u71 Z1999 71),Z2678,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1290 u18 18) u25 25),Z2005,Z2683⟩,⟨⟨Z421,Z3883,Z421,Z421⟩,(R u96 Z1418 96),(R Z2219 u123 123),(R u64 Z2868 64)⟩,⟨⟨Z607,Z4011,Z607,Z607⟩,(R u96 Z1627 96),(R u112 Z2359 112),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R Z945 u81 81),Z4102,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1820,Z2568,Z3372⟩⟩,⟨⟨⟨Z187,Z3775,Z187,Z187⟩,(R Z1321 u122 122),(R u57 Z2076 57),(R u53 Z2703 53)⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,Z1481,Z2251,(R Z2909 u128 128)⟩,⟨⟨(R u6 Z653 6),Z4030,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1687,Z2394,(R u64 Z3160 64)⟩,⟨⟨Z985,Z4122,Z985,Z985⟩,Z1848,(R (R Z2618 u19 19) u49 49),Z3439⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3806,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1371 u123 123),Z2138,Z2796⟩,⟨⟨Z516,Z3966,Z516,Z516⟩,(R u96 Z1523 96),(R u112 Z2267 112),(R u57 Z2948 57)⟩,⟨⟨(R u71 Z714 71),(R Z4049 u29 29),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1736,Z2421,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2647,Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3859,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1402 96),Z2170,Z2837⟩,⟨⟨Z557,Z3991,Z557,Z557⟩,Z1571,Z2323,(R u57 Z3013 57)⟩,⟨⟨(R u96 Z777 96),Z4070,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1780,(R (R u112 Z2482 112) u128 128),(R u64 Z3265 64)⟩,⟨(R u96 Z1194 96),(R u7 Z1968 7),Z2663,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1294 u18 18) u25 25),Z2038,Z2687⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,Z1425,Z2223,Z2888⟩,⟨⟨Z613,Z4015,Z613,Z613⟩,(R (R u96 Z1636 96) u128 128),Z2363,(R u57 Z3111 57)⟩,⟨⟨(R Z950 u81 81),Z4107,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1826,Z2579,Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3782,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1345 u25 25),(R u121 Z2100 121),(R u53 Z2755 53)⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,(R u96 Z1509 96),(R u112 Z2255 112),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z668 70),(R Z4034 u29 29),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1710,Z2401,(R u64 Z3174 64)⟩,⟨⟨Z991,Z4128,Z991,Z991⟩,Z1852,Z2624,Z3472⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3827,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1375,Z2142,(R Z2802 u117 117)⟩,⟨⟨Z524,Z3976,Z524,Z524⟩,Z1534,Z2276,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1744,Z2427,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z1142 71),Z4155,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1938 70),Z2651,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3863,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1406 96),Z2193,Z2841⟩,⟨⟨Z565,Z3995,Z565,Z565⟩,Z1576,Z2327,(R u64 Z3057 64)⟩,⟨⟨Z882,Z4075,Z882,Z882⟩,Z1789,(R (R u112 Z2486 112) u128 128),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩,⟨Z1202,(R u7 Z1977 7),Z2667,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1303,(R u112 Z2048 112),Z2691⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,Z1466,Z2231,Z2895⟩,⟨⟨Z622,Z4020,Z622,Z622⟩,(R u65 Z1670 65),(R u112 Z2368 112),(R u121 Z3132 121)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4112,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,Z1831,(R Z2588 u122 122),Z3386⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3787,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1350,(R u121 Z2107 121),Z2764⟩,⟨⟨Z501,Z3946,Z501,Z501⟩,Z1513,Z2259,(R u121 Z2939 121)⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1721,(R u112 Z2412 112),Z3193⟩,⟨⟨Z999,Z4133,Z999,Z999⟩,Z1879,Z2632,Z3512⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3833,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1383,Z2158,(R u53 Z2807 53)⟩,⟨⟨Z529,Z3981,Z529,Z529⟩,(R u96 Z1562 96),Z2299,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z730 71),Z4060,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1754,(R u112 Z2465 112),Z3252⟩,⟨⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2655,Z3578⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3874,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1410,Z2200,(R Z2854 u117 117)⟩,⟨⟨Z574,Z4001,Z574,Z574⟩,(R u96 Z1614 96),Z2335,(R u64 Z3071 64)⟩,⟨⟨(R Z892 u81 81),(R Z4080 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1798,(R u121 Z2528 121),Z3333⟩,⟨(R u121 Z1246 121),(R u71 Z1993 71),Z2675,Z3660⟩⟩⟩,⟨⟨⟨⟨Z161,Z3737,Z161,Z161⟩,(R Z1317 u122 122),Z2060,Z2695⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,Z1477,Z2238,Z2904⟩,⟨⟨(R Z630 u69 69),Z4025,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u65 Z1679 65),Z2374,(R u121 Z3144 121)⟩,⟨⟨Z978,Z4117,Z978,Z978⟩,Z1839,(R Z2593 u122 122),Z3433⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3793,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1359,Z2119,Z2791⟩,⟨⟨Z507,Z3956,Z507,Z507⟩,(R u96 Z1518 96),Z2263,(R u121 Z2943 121)⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,Z1727,(R u112 Z2416 112),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z1003,Z4138,Z1003,Z1003⟩,(R (R Z1901 u69 69) u117 117),(R Z2642 u123 123),Z3546⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3840,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1390,(R Z2166 u122 122),(R u53 Z2817 53)⟩,⟨⟨Z552,Z3985,Z552,Z552⟩,(R u96 Z1566 96),Z2312,(R u57 Z3003 57)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4065,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1774,(R u112 Z2472 112),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R (R Z1184 u22 22) u23 23) u32 32),Z4167,(R (R (R Z1184 u22 22) u23 23) u32 32),(R (R (R Z1184 u22 22) u23 23) u32 32)⟩,(R u70 Z1951 70),Z2659,Z3602⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3879,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u96 Z1414 96),Z2209,Z2859⟩,⟨⟨Z578,Z4007,Z578,Z578⟩,(R u96 Z1619 96),(R Z2353 u48 48),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z929,(R Z4086 u29 29),Z929,Z929⟩,Z1804,(R (R Z2563 u18 18) u49 49),Z3341⟩,⟨(R u121 Z1258 121),(R u71 Z2000 71),Z2679,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1291 u18 18) u25 25),Z2011,Z2684⟩,⟨⟨Z433,Z3884,Z433,Z433⟩,(R u96 Z1419 96),(R Z2220 u123 123),Z2875⟩,⟨⟨Z609,Z4012,Z609,Z609⟩,(R u96 Z1630 96),Z2360,Z3105⟩,⟨⟨(R Z947 u81 81),Z4103,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1823,Z2570,Z3373⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,Z1322,(R u121 Z2093 121),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z471,Z3932,Z471,Z471⟩,Z1500,Z2252,(R Z2910 u128 128)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1693,Z2395,(R u64 Z3169 64)⟩,⟨⟨Z986,Z4123,Z986,Z986⟩,Z1849,(R Z2619 u19 19),Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3823,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1372 u123 123),Z2139,Z2797⟩,⟨⟨Z519,Z3968,Z519,Z519⟩,Z1525,(R u112 Z2268 112),(R u57 Z2949 57)⟩,⟨⟨(R u71 Z717 71),Z4051,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1741,Z2422,Z3211⟩,⟨⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),Z2648,Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3860,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1403,Z2179,Z2838⟩,⟨⟨Z561,Z3992,Z561,Z561⟩,Z1572,Z2324,(R u57 Z3014 57)⟩,⟨⟨(R u112 Z778 112),Z4071,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1783,(R u112 Z2483 112),(R u64 Z3266 64)⟩,⟨Z1196,(R u7 Z1971 7),Z2664,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1296,(R u112 Z2042 112),Z2688⟩,⟨⟨Z448,Z3902,Z448,Z448⟩,Z1457,Z2225,Z2889⟩,⟨⟨Z616,Z4016,Z616,Z616⟩,(R (R u96 Z1637 96) u128 128),Z2365,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z951,Z4109,Z951,Z951⟩,Z1827,Z2580,Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3783,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1346 u19 19) u25 25),(R u121 Z2102 121),(R u53 Z2758 53)⟩,⟨⟨Z481,Z3941,Z481,Z481⟩,(R u96 Z1510 96),(R u112 Z2256 112),(R u57 Z2921 57)⟩,⟨⟨(R u70 Z670 70),Z4036,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1715 u2 2) u33 33),(R u112 Z2409 112),Z3178⟩,⟨⟨Z992,Z4129,Z992,Z992⟩,(R u53 Z1860 53),Z2626,Z3508⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3828,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1377,Z2143,(R Z2803 u117 117)⟩,⟨⟨Z525,Z3978,Z525,Z525⟩,Z1553,Z2278,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1745,Z2434,Z3231⟩,⟨⟨(R u71 Z1144 71),Z4156,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1940 70),Z2652,Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3864,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1407 96),Z2194,Z2849⟩,⟨⟨Z566,Z3996,Z566,Z566⟩,Z1578,Z2328,(R u64 Z3058 64)⟩,⟨⟨Z884,Z4076,Z884,Z884⟩,Z1794,(R (R u112 Z2487 112) u128 128),Z3320⟩,⟨(R u96 Z1204 96),(R u7 Z1978 7),Z2668,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1306,Z2049,Z2692⟩,⟨⟨Z454,Z3910,Z454,Z454⟩,Z1470,Z2232,Z2897⟩,⟨⟨Z625,Z4021,Z625,Z625⟩,(R u65 Z1673 65),(R u112 Z2369 112),(R u121 Z3137 121)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4113,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1832,(R Z2589 u122 122),Z3388⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3789,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1353,(R u121 Z2109 121),Z2765⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,Z1514,(R u112 Z2260 112),(R u121 Z2940 121)⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1722,(R u112 Z2413 112),Z3194⟩,⟨⟨Z1000,Z4134,Z1000,Z1000⟩,Z1880,Z2636,Z3514⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3835,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1384,Z2161,(R u53 Z2808 53)⟩,⟨⟨Z542,Z3982,Z542,Z542⟩,(R u96 Z1563 96),Z2303,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z732 71),Z4061,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1763,(R u112 Z2466 112),Z3253⟩,⟨⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2656,Z3579⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3875,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1411,Z2201,(R Z2855 u117 117)⟩,⟨⟨Z575,Z4002,Z575,Z575⟩,(R u96 Z1615 96),Z2336,Z3076⟩,⟨⟨(R Z894 u81 81),(R Z4081 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1799,(R (R Z2537 u81 81) u117 117),Z3335⟩,⟨(R u121 Z1249 121),(R u71 Z1994 71),Z2676,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3749,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R Z1318 u122 122),Z2064,Z2696⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R Z1478 u85 85),Z2239,(R Z2906 u128 128)⟩,⟨⟨Z633,Z4026,Z633,Z633⟩,(R u65 Z1681 65),Z2380,(R u121 Z3150 121)⟩,⟨⟨Z979,Z4119,Z979,Z979⟩,Z1842,Z2594,Z3434⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3799,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1360,Z2121,Z2792⟩,⟨⟨Z510,Z3958,Z510,Z510⟩,(R u96 Z1519 96),Z2264,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z694 7),Z4046,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1730,(R u112 Z2418 112),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1902 u69 69) u117 117),(R Z2644 u123 123),Z3551⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3841,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1391,(R Z2167 u122 122),(R u53 Z2818 53)⟩,⟨⟨Z553,Z3986,Z553,Z553⟩,(R u96 Z1567 96),Z2315,(R u57 Z3010 57)⟩,⟨⟨(R u96 Z771 96),Z4066,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1775,(R u112 Z2474 112),(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R (R Z1187 u22 22) u23 23) u32 32),Z1952,Z2660,Z3603⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3880,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1415,Z2211,(R u64 Z2861 64)⟩,⟨⟨Z579,Z4008,Z579,Z579⟩,(R u96 Z1621 96),(R u112 Z2356 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z931,(R Z4087 u29 29),Z931,Z931⟩,Z1806,(R (R Z2564 u18 18) u49 49),Z3352⟩,⟨(R u121 Z1261 121),(R u71 Z2002 71),Z2680,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462028 ok2462028)
