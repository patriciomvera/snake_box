import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1529858 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101717107859607) (lf 123709890896033) (lf 3375433)) (node (lf 1812127763) (lf 35738356244527) (lf 136905372803273) (lf 11275378728)) (node (lf 12819112095) (lf 56630151028807) (lf 141304224522429) (lf 12885426193)) (node (lf 26940786663433) (lf 1810581) (lf 3219847) (lf 12482986042))) (node (node (lf 581639) (lf 66524279021593) (lf 129757741613220) (lf 3490139)) (node (lf 84022336846697872777953286) (lf 140200686117047) (lf 1135039063399170220) (lf 16107044869)) (node (lf 123708011454623) (lf 128107132035269) (lf 140754603065534) (lf 16643981329)) (node (lf 1342104577880981538) (lf 66526963769417) (lf 3211535) (lf 138551351017536))) (node (node (lf 1417361) (lf 136902151184553) (lf 57731273498665) (lf 3375473)) (node (lf 828750302635278472) (lf 35738222010417) (lf 1657386792259289136) (lf 12482723847)) (node (lf 11611185315) (lf 14027432133) (lf 70926889590849) (lf 131951596797976)) (node (lf 4228243495) (lf 139103322218701) (lf 3490079) (lf 16643981398))) (node (node (lf 1433735) (lf 12953559227) (lf 66527500509225) (lf 3391869)) (node (lf 6241624093) (lf 9445602264933327044768) (lf 1024101) (lf 16107044871)) (node (lf 56628540203047) (lf 1712209) (lf 141304358904001) (lf 139649252048936)) (node (lf 8855234388183685070992) (lf 69825364418591) (lf 3391803) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 855785096552431766) (lf 9445746397716005126304) (lf 3162443)) (node (lf 10537345173) (lf 69823350956087) (lf 9150666052579048063144) (lf 12885426181)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 140754468700348) (lf 704529)) (node (lf 89464347826474012186542088) (lf 1540282755513507910) (lf 3482023) (lf 131953878499386))) (node (node (lf 1630343) (lf 16711622839) (lf 196819561537574) (lf 3473761)) (node (lf 1253401) (lf 105015911309471) (lf 140203907735727) (lf 16912449541)) (node (lf 8265006124671624773776) (lf 1044945627757707400) (lf 70927023841401) (lf 17046683665)) (node (lf 4094042157) (lf 6376104027) (lf 3391763) (lf 123158724870216))) (node (node (lf 1417373) (lf 1531963) (lf 66527500755017) (lf 3506545)) (node (lf 50031738724379) (lf 96718788228421268019740704) (lf 132507192107241) (lf 13422362631)) (node (lf 125905692598437) (lf 15906611405) (lf 70926621089889) (lf 100066832859176)) (node (lf 16040452263) (lf 1135030266232406172) (lf 3162407) (lf 15301640282))) (node (node (lf 1695919) (lf 139100906021037) (lf 128108608659625) (lf 3408255)) (node (lf 12684894365) (lf 581699) (lf 13872528070709319761976) (lf 16912449543)) (node (lf 100617059377319) (lf 62128917192777) (lf 141304224751809) (lf 12214517814)) (node (lf 12416491669) (lf 123160269275294) (lf 3350935) (lf 139653278580836)))) (node (node (node (lf 565253) (lf 35737953558553) (lf 1603338648727093284) (lf 3359063)) (node (lf 30238247673875) (lf 69823216705583) (lf 139104396091621) (lf 1089622)) (node (lf 1318945) (lf 126457260597382) (lf 210015311880286) (lf 15033171985)) (node (lf 8560081976655523119240) (lf 12617996333166656798742) (lf 3178761) (lf 109964048269376))) (node (node (lf 6198790635083801870468) (lf 136901614297257) (lf 130857454854342) (lf 3424613)) (node (lf 84626873552489231146975240) (lf 140200551833775) (lf 1144046262788341934) (lf 1105937)) (node (lf 11208532131) (lf 745551) (lf 70927023808625) (lf 102264782405656)) (node (lf 15906250925) (lf 1558297154291458074) (lf 3162391) (lf 136352864600136))) (node (node (lf 253969) (lf 104466222637210) (lf 62129454227529) (lf 3408249)) (node (lf 10404368998033204142098) (lf 141300197744825) (lf 141303419347153) (lf 737287)) (node (lf 1368103) (lf 6375989319) (lf 141304359002361) (lf 11274993704)) (node (lf 62126769446959) (lf 53332690034719) (lf 3522857) (lf 16912449626))) (node (node (lf 270353) (lf 16980123837) (lf 136904835915945) (lf 3539327)) (node (lf 14832607389) (lf 13758963909) (lf 17181909176) (lf 10200743953)) (node (lf 127005875364007) (lf 123709085573321) (lf 141303956250849) (lf 126456051843126)) (node (lf 12349374612) (lf 53332555800657) (lf 3473729) (lf 139653412798566)))) (node (node (node (lf 1613957) (lf 66524279136281) (lf 130307497435301) (lf 3490135)) (node (lf 47832447000599) (lf 106115691405495) (lf 139104396091565) (lf 15301640197)) (node (lf 35736342732825) (lf 99135164195684672269221896) (lf 1720445434923302974) (lf 15435874321)) (node (lf 3959791651) (lf 53332287348761) (lf 3244301) (lf 125357211287616))) (node (node (lf 368657) (lf 16711688377) (lf 1908841) (lf 3457383)) (node (lf 84628054252200188107194376) (lf 9371810785588483047582) (lf 1974385) (lf 11274616839)) (node (lf 10773096719422698307588) (lf 663629) (lf 70927023743041) (lf 10201284632)) (node (lf 1062952877965025444) (lf 53332555816989) (lf 3490073) (lf 15033172054))) (node (node (lf 1302673) (lf 35738222026797) (lf 57731139051561) (lf 3506553)) (node (lf 6241361947) (lf 141300197728441) (lf 9445818464106941382832) (lf 15301640199)) (node (lf 56628003282983) (lf 14966972615) (lf 141304358969585) (lf 126455112319016)) (node (lf 62126769446953) (lf 52232909938767) (lf 3424567) (lf 131956428636256))) (node (node (lf 1319057) (lf 16980091037) (lf 132506789388457) (lf 1089553)) (node (lf 4228112407) (lf 1026932878649892996) (lf 2072701) (lf 12214255633)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 9482770504547611443392) (lf 139650191573046)) (node (lf 1396149973103861798) (lf 106390194929471083827036192) (lf 3195205) (lf 138555109113976))))) (node (node (node (node (lf 1335429) (lf 104465954168998) (lf 1153045214564942032) (lf 3424585)) (node (lf 1234000593027235859) (lf 35738356244511) (lf 136905372803241) (lf 12214902838)) (node (lf 14966595743) (lf 56630687899719) (lf 139104127525053) (lf 12886089792)) (node (lf 89462576903014139050622984) (lf 1613973) (lf 3227907) (lf 123157785346106))) (node (node (lf 1122439) (lf 12953526455) (lf 1062977070777794724) (lf 3375457)) (node (lf 100615985504407) (lf 140200686117039) (lf 140203907735783) (lf 16107217008)) (node (lf 123705863938201) (lf 128106595131529) (lf 140754602934462) (lf 16644186232)) (node (lf 1417261) (lf 53332287234073) (lf 3244303) (lf 139650862661696))) (node (node (lf 1679505) (lf 136902151184537) (lf 66528037642343) (lf 3441009)) (node (lf 828750302635262088) (lf 96716463925156082222497824) (lf 1657395039200477232) (lf 12483354682)) (node (lf 125905692565667) (lf 14832771277) (lf 70926889525345) (lf 136349643374616)) (node (lf 11879702695) (lf 139103322218653) (lf 3522847) (lf 16912449622))) (node (node (lf 1695879) (lf 12685107373) (lf 132506789404901) (lf 3416479)) (node (lf 10537361557) (lf 9445602263833815416992) (lf 2039929) (lf 16107233392)) (node (lf 88858040197222780681601030) (lf 62128917192783) (lf 141304358772929) (lf 102266795671606)) (node (lf 8855301943827497320592) (lf 140202833862863) (lf 3440955) (lf 131956697071716)))) (node (node (node (lf 73733) (lf 104465886920854) (lf 1153045214564843680) (lf 3178833)) (node (lf 1253525) (lf 69823350956079) (lf 8855486620552901755048) (lf 12885991488)) (node (lf 12819095703) (lf 98531217821735768159698950) (lf 139104060407996) (lf 1187926)) (node (lf 89464347826477860678582280) (lf 12617996333166656798742) (lf 3514795) (lf 136351925076026))) (node (node (lf 40134926082057) (lf 106115288719529) (lf 1612345848116068390) (lf 3490145)) (node (lf 31337759301641) (lf 140200551866551) (lf 140203773452495) (lf 16912523388)) (node (lf 1335331) (lf 1044949476249747592) (lf 70927023841393) (lf 17046839422)) (node (lf 4094009381) (lf 52233044189211) (lf 3424531) (lf 125357748158536))) (node (node (lf 1679517) (lf 4228358203) (lf 66527500754985) (lf 3539313)) (node (lf 50029859659795) (lf 96718788228420168508112928) (lf 141303419363565) (lf 13422878792)) (node (lf 15369314469) (lf 1062970472298815684) (lf 70926621089857) (lf 102265856147496)) (node (lf 16040583343) (lf 1826911) (lf 3375401) (lf 15435874394))) (node (node (lf 927837191354318982) (lf 139100906021021) (lf 136905372803303) (lf 3441023)) (node (lf 14832378013) (lf 1613893) (lf 141303956185273) (lf 16912539772)) (node (lf 127005875314855) (lf 101553310987325458780586000) (lf 141304224686305) (lf 12214550582)) (node (lf 12684927125) (lf 139653010940062) (lf 3375425) (lf 131956831289446)))) (node (node (node (lf 1122437) (lf 66524816023607) (lf 130307766132933) (lf 3408215)) (node (lf 47830433718291) (lf 69823216705567) (lf 132507057823949) (lf 1089626)) (node (lf 35736342749209) (lf 126457663250566) (lf 210015311880254) (lf 15033573472)) (node (lf 8560118005452542083208) (lf 1540282755446259734) (lf 3227913) (lf 12885606464))) (node (node (lf 7379382255801213173892) (lf 136901614297241) (lf 130857454854310) (lf 3359079)) (node (lf 84628054144109948558278664) (lf 140200551833759) (lf 1080995317645164718) (lf 1187975)) (node (lf 11141415075) (lf 745539) (lf 70927023808609) (lf 105563317338136)) (node (lf 12684992677) (lf 1810525) (lf 3375385) (lf 138551887888456))) (node (node (lf 385041) (lf 12617998490) (lf 62129454227497) (lf 3424633)) (node (lf 10604478619) (lf 141300197744817) (lf 9445818464107210014896) (lf 1106010)) (node (lf 30239321546787) (lf 14027448519) (lf 141304359002353) (lf 11275026472)) (node (lf 35737416605737) (lf 69825498701911) (lf 3162411) (lf 17046683738))) (node (node (lf 401425) (lf 139101174472877) (lf 128108608430249) (lf 1105925)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 16712007864) (lf 10201735192)) (node (lf 6715398561535624495238) (lf 123709085556937) (lf 141303956250817) (lf 131953610063926)) (node (lf 12617810068) (lf 106390194929471084095537232) (lf 3522881) (lf 136355548954736)))) (node (node (node (lf 73735) (lf 35737953443865) (lf 129757943210180) (lf 3539287)) (node (lf 47830836371475) (lf 106115691405471) (lf 139104127590605) (lf 15301910628)) (node (lf 53328528777241) (lf 99135754527523827993837576) (lf 141304358756543) (lf 15436226662)) (node (lf 483373) (lf 66526426882121) (lf 3260685) (lf 126456722931776))) (node (node (lf 630801) (lf 12416524441) (lf 62129454243941) (lf 3506535)) (node (lf 101715631349909) (lf 9371806279240076607646) (lf 62129454063665) (lf 11275395112)) (node (lf 10773348923200854310916) (lf 630853) (lf 70927023611969) (lf 123155503644696)) (node (lf 401455) (lf 15101305037) (lf 3522841) (lf 15301640278))) (node (node (lf 1433745) (lf 35738222026781) (lf 66528037642313) (lf 3539321)) (node (lf 2214830101) (lf 141300197728417) (lf 9445818463007429755056) (lf 15301927012)) (node (lf 56628540153895) (lf 16040714439) (lf 141304358969569) (lf 131952670539816)) (node (lf 132504104607919) (lf 69825364451415) (lf 3473719) (lf 136354475212896))) (node (node (lf 1450129) (lf 9298023808194401632412) (lf 136904835899593) (lf 1187973)) (node (lf 6375858207) (lf 1630279) (lf 1711438235534327868) (lf 12215001142)) (node (lf 1384489) (lf 8855378520966094717072) (lf 3162371) (lf 105565599039546)) (node (lf 1396149973103861782) (lf 106390194929469984315408416) (lf 3342661) (lf 139654620758136))))) (node (node (node (node (lf 1335431) (lf 104465954168982) (lf 1013431976714698912) (lf 3457353)) (node (lf 1220629) (lf 69823350956091) (lf 136904835670185) (lf 12482723845)) (node (lf 10671579287) (lf 56630687883331) (lf 140754468831452) (lf 13422362641)) (node (lf 89464347826477860678582308) (lf 14832672917) (lf 3326211) (lf 125356808634426))) (node (node (lf 1237127) (lf 12416639145) (lf 1892455) (lf 3408225)) (node (lf 86871620378758) (lf 140200686117023) (lf 132507192058031) (lf 16643981317)) (node (lf 7084274890716363292816) (lf 1044949476249747652) (lf 1153061708313116862) (lf 16912449553)) (node (lf 401453) (lf 66526963769369) (lf 3260687) (lf 13422477384))) (node (node (lf 1286277) (lf 136901614182553) (lf 62129454243913) (lf 3457393)) (node (lf 1269787) (lf 96718788228421268288241712) (lf 13577380161131920359472) (lf 12885426183)) (node (lf 15369281699) (lf 15906513101) (lf 70926889525313) (lf 138548666662936)) (node (lf 16040468655) (lf 16980353229) (lf 3178789) (lf 17046683734))) (node (node (lf 1433759) (lf 12685107357) (lf 136904835916005) (lf 3359103)) (node (lf 14832345243) (lf 4765294659) (lf 8658034777) (lf 16643981319)) (node (lf 100616656707747) (lf 53331750395977) (lf 141304224751857) (lf 105565330604086)) (node (lf 12685090981) (lf 140202833862815) (lf 3522875) (lf 136354743648356)))) (node (node (node (lf 172037) (lf 1515577) (lf 1153045214430625952) (lf 3211601)) (node (lf 1286293) (lf 69823350956063) (lf 9150666052579047833768) (lf 13422862408)) (node (lf 14966579351) (lf 127007486189767) (lf 1153060608667254972) (lf 737297)) (node (lf 89464347826477860678565896) (lf 1540282755513507862) (lf 3547567) (lf 138550948364346))) (node (node (lf 79791760605864921497911300) (lf 106115288719513) (lf 1612345848116068390) (lf 3514795)) (node (lf 31338296188937) (lf 140200551866543) (lf 140203773452463) (lf 17046683653)) (node (lf 303139) (lf 1044949476249731208) (lf 70927023841377) (lf 92369177608216)) (node (lf 11879686309) (lf 6241869851) (lf 3490067) (lf 126457259802696))) (node (node (lf 1679533) (lf 1414164371881811994) (lf 57731273269289) (lf 3252619)) (node (lf 50031738740763) (lf 106115691421881) (lf 132507192074449) (lf 704519)) (node (lf 15369347237) (lf 663631) (lf 70926620958785) (lf 105564391079976)) (node (lf 1450033) (lf 53332690034775) (lf 3424553) (lf 16107044954))) (node (node (lf 1187857) (lf 12953559213) (lf 132506789404873) (lf 3473791)) (node (lf 12684861589) (lf 11953832472922519257092) (lf 17181909224) (lf 17046683655)) (node (lf 127005338427555) (lf 101553901350691461298487312) (lf 141304224686273) (lf 123157516910646)) (node (lf 12617973924) (lf 139652943691934) (lf 3408193) (lf 136354877866086)))) (node (node (node (lf 1220741) (lf 31339772715033) (lf 130307766132901) (lf 3424599)) (node (lf 30238650343447) (lf 69823216672799) (lf 132507057823917) (lf 15033171973)) (node (lf 53328528793625) (lf 1646665) (lf 1720445434923302974) (lf 15301640209)) (node (lf 8560118009301034123400) (lf 53332287348809) (lf 3178765) (lf 12885639232))) (node (node (lf 7379454313395251101828) (lf 12953526441) (lf 127558852591782) (lf 3408231)) (node (lf 84628054252196339615170568) (lf 7084410014100092207262) (lf 1144046262788145326) (lf 10200743943)) (node (lf 1351717) (lf 1486237360290627650) (lf 70927023808577) (lf 109961363914776)) (node (lf 15906218149) (lf 53332555817037) (lf 3424537) (lf 139651399532616))) (node (node (lf 647185) (lf 12752216218) (lf 66527500738633) (lf 3449251)) (node (lf 12483543195) (lf 141300197744801) (lf 8892402629997261095088) (lf 15033171975)) (node (lf 56627600613411) (lf 14966989007) (lf 141304359002337) (lf 123156577386536)) (node (lf 62125695672361) (lf 53332690001951) (lf 3359031) (lf 125359358771296))) (node (node (lf 663569) (lf 139101174472861) (lf 136905372803301) (lf 1106053)) (node (lf 1302559) (lf 15369576645) (lf 140754200363192) (lf 11274616849)) (node (lf 8486285992611741450374) (lf 132505178579145) (lf 141303956119745) (lf 136351656640566)) (node (lf 103366442385556) (lf 106390194929471084095537184) (lf 3547567) (lf 138554572243056)))) (node (node (node (lf 188423) (lf 66524816023593) (lf 129757943210148) (lf 3391835)) (node (lf 47832446984211) (lf 106115691372719) (lf 139104127590573) (lf 15435874309)) (node (lf 53330676293661) (lf 99135754527527676485877768) (lf 140203773386943) (lf 16107044881)) (node (lf 483375) (lf 48934106505241) (lf 3326221) (lf 131954281152576))) (node (node (lf 9887797121271134814212) (lf 16711622825) (lf 66527500755045) (lf 3539303)) (node (lf 720660063086346376) (lf 1581121) (lf 1657395039200673872) (lf 12214255623)) (node (lf 11342749859) (lf 6241787981) (lf 70926889590897) (lf 125354526933016)) (node (lf 3288719399) (lf 16980386013) (lf 3244315) (lf 15435874390))) (node (node (lf 1695889) (lf 68723839311931) (lf 66528037642281) (lf 3187075)) (node (lf 4093911069) (lf 7121298999747529801888) (lf 1024121) (lf 15435874311)) (node (lf 30239724199971) (lf 16040845519) (lf 141304358969537) (lf 136350717116456)) (node (lf 132503030833321) (lf 52232909938719) (lf 3506487) (lf 138553498501216))) (node (node (lf 1712273) (lf 1564735) (lf 136904835899561) (lf 10200743941)) (node (lf 86441664369572614550798358) (lf 47833655337027) (lf 141304224653533) (lf 12482723857)) (node (lf 26940786663461) (lf 8855446076609906966672) (lf 3187075) (lf 109963645616186)) (node (lf 1396146674501730326) (lf 141302345490653) (lf 3162439) (lf 139654889193596))))) (node (node (node (node (lf 10872733828) (lf 101167352037526) (lf 1153045214564941984) (lf 3490121)) (node (lf 1243008891927830532) (lf 35738356211743) (lf 9150666052579048063176) (lf 12483338298)) (node (lf 12819095707) (lf 56630687948871) (lf 140754468831420) (lf 13422960712)) (node (lf 89464347790445215167578120) (lf 14765555860) (lf 3449251) (lf 126456320278586))) (node (node (lf 1368199) (lf 12416639129) (lf 196819561537606) (lf 3440993)) (node (lf 100066162565254) (lf 105015911309487) (lf 140203907735759) (lf 16644087928)) (node (lf 8264866511433774596240) (lf 936859236700815496) (lf 2105473) (lf 16912621692)) (node (lf 3288703013) (lf 66526426767385) (lf 3358995) (lf 13422510152))) (node (node (lf 1679493) (lf 9150449853405433495704) (lf 62129454243881) (lf 3482023)) (node (lf 50029859676187) (lf 96718788228421268288241696) (lf 13577380161131920359472) (lf 12886007872)) (node (lf 11611218085) (lf 15906480325) (lf 70926889394241) (lf 139648178307096)) (node (lf 12819226791) (lf 16980353181) (lf 3227941) (lf 15033172058))) (node (node (lf 1695903) (lf 16980091067) (lf 128108608659657) (lf 3383707)) (node (lf 10805813397) (lf 565315) (lf 8658034745) (lf 16644104312)) (node (lf 127004935774371) (lf 62128917192781) (lf 141304224751841) (lf 109963377180726)) (node (lf 12685090965) (lf 139653010940110) (lf 3277119) (lf 138553766936676)))) (node (node (node (lf 303109) (lf 35737953558569) (lf 1876069) (lf 3342673)) (node (lf 1237015) (lf 69823216705591) (lf 9150666052578913616040) (lf 704517)) (node (lf 14966841503) (lf 113263121064070) (lf 2089087) (lf 1187930)) (node (lf 6789194545579406164104) (lf 1540279456911376406) (lf 3383707) (lf 139650460008506))) (node (node (lf 110512261243017) (lf 136902151184567) (lf 196819494158374) (lf 3391845)) (node (lf 48930482233353) (lf 140200551866527) (lf 1144046262788341966) (lf 17046741118)) (node (lf 319523) (lf 745549) (lf 70927023841345) (lf 100065759117336)) (node (lf 12685025453) (lf 6376087579) (lf 3227925) (lf 131954818023496))) (node (node (lf 918828892453732484) (lf 12752224443) (lf 66528037642341) (lf 3375481)) (node (lf 50031738707987) (lf 141300197744829) (lf 141303419347177) (lf 1106006)) (node (lf 8412490009117514285188) (lf 647239) (lf 70926084087873) (lf 109962437656616)) (node (lf 62125695688745) (lf 69825498701915) (lf 3457321) (lf 16643981402))) (node (node (lf 139273) (lf 12953559197) (lf 136904835915977) (lf 3506559)) (node (lf 14832345237) (lf 11953940561512599404548) (lf 140754200363192) (lf 17046757502)) (node (lf 127005875298467) (lf 114912858317001) (lf 141304224555201) (lf 125356540198966)) (node (lf 12617973908) (lf 1843297) (lf 3440961) (lf 138553901154406)))) (node (node (node (lf 1351813) (lf 66524279136297) (lf 128108474179749) (lf 3473751)) (node (lf 47830836387863) (lf 96111964126363120197550110) (lf 139104396091597) (lf 15033475168)) (node (lf 53330676293663) (lf 99135754527527676485877828) (lf 1720445434923302974) (lf 15302008932)) (node (lf 8560118009301034107016) (lf 66526963769431) (lf 3195149) (lf 123158187999296))) (node (node (lf 237585) (lf 12953526425) (lf 1071984270166769830) (lf 3424615)) (node (lf 84628054252200188107210760) (lf 9371810785588751483038) (lf 1144045712428351662) (lf 10201653272)) (node (lf 55528357437477) (lf 1679437) (lf 70927023743073) (lf 10201251864)) (node (lf 15906349229) (lf 68725987057755) (lf 3473689) (lf 737366))) (node (node (lf 9961593105864873607174) (lf 1548349) (lf 66527500738601) (lf 3473785)) (node (lf 1286173) (lf 106115557171361) (lf 9445818464107209818288) (lf 15033491552)) (node (lf 30239724216359) (lf 16040730831) (lf 141304359002305) (lf 125355600674856)) (node (lf 62126769446957) (lf 69825498701903) (lf 3408183) (lf 126458870415456))) (node (node (lf 1187977) (lf 16980091053) (lf 132506789388489) (lf 1187845)) (node (lf 2080595991) (lf 15369609413) (lf 140754200363192) (lf 11275477032)) (node (lf 8486322021408760414342) (lf 132506252353741) (lf 9482770506746634698944) (lf 138550679928886)) (node (lf 1499191) (lf 106390194929471084095471648) (lf 3178821) (lf 139654083887216)))) (node (node (node (lf 319495) (lf 66524816023577) (lf 127558718357668) (lf 3440987)) (node (lf 47832447049751) (lf 106115691372703) (lf 1080994217999302828) (lf 15436128358)) (node (lf 53330676293657) (lf 99135754527527676485861384) (lf 140754603065566) (lf 16107315312)) (node (lf 483363) (lf 66526426882073) (lf 3162383) (lf 136352327729216))) (node (node (lf 1286289) (lf 16711622809) (lf 57731273498697) (lf 3285391)) (node (lf 828746454143238280) (lf 35738356162593) (lf 1657395039200673840) (lf 12214919222)) (node (lf 125905424130211) (lf 6241755205) (lf 70926889590881) (lf 126454038577176)) (node (lf 385063) (lf 15101304989) (lf 3277083) (lf 16107044950))) (node (node (lf 1302663) (lf 68723839311901) (lf 62129453998121) (lf 3219847)) (node (lf 6241394717) (lf 9445602264933595545776) (lf 991333) (lf 15436144742)) (node (lf 56628540137507) (lf 1071978771065200838) (lf 141304358904033) (lf 138549740404776)) (node (lf 132504104607913) (lf 69825364418639) (lf 3522871) (lf 139653010145376))) (node (node (lf 1543675923) (lf 35738356244535) (lf 128108474212521) (lf 10201636888)) (node (lf 10805829783) (lf 47834058006599) (lf 141304224653501) (lf 12483436602)) (node (lf 22542605918217) (lf 1810629) (lf 3195139) (lf 12482953274)) (node (lf 11437260579666835849238) (lf 141302345474257) (lf 3342663) (lf 11437260579666835849238))))))
set_option maxRecDepth 524288 in
private def p1529858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c22d89570c4e18ac32a862d0ca619bc2748515041a09f416e44d78922135a2c3c58709d115f6110857d0ded20de21c844908b61c6c41b871e92b3155c476493b85c21c0a493c26704a51746316862a8b1f0c9c383451b8ab6256a1fec3b307961c2c4b5895912761c8c4b887030b1e1bec49b86f30ba20ff428d871310f20e644b6808f124e188a2e8c58f0df624ec43e87228b1f25c449d872312b21c2c1e583b30ba20ff4389858f073224dc379458f8e0625b4311858f0c2224dc49586f2926f01e403b893692db01e403b83f5023e1bcc49bc23f12b9174638589710e0624ec391896d0e4e0f2c27087170ba213b42f3847b0de60e7438345d189da13c42f3847b08fa083437987070dee24ac015861b0ba224da4bac11f125625ce4b783f492e325ac49d88770e4524ee4b6895e9263087c49d86f3011624c24b7c5a50c4525664b6872712b625b44ac872692db017402c83bd07d1256629384ed0a4e21d4381854512b21c7a4b5c05d00b20fb24b4c36912cf14444b2c4bd12c719944b0c6670c81257e26e872692bb022c061495b89ba1c8a4acc47509c21c5a4abc54906d20e841f9458b8b1618aa42ec1d902b621742c78641097d2556045824692a7047c379495189be1c5a4a7c2510dfd135603e807b09b213f426a494d88d613624a5c11f07e9252637b894782b610a24a2c36907e5250e33585d98caa17624a0c66b127f195431b485790ae1c5a2c5c9110b16192249ec6190c5a177249dc07900ee083410f893981821bca2c3c5870ca524de21c846508ea1c6c38f815b126b07640c54933845e1c0a498c07900ee016435980a5014e089c061492f8b4a193a496c059007e034a495c099071924a602c86b30149249e2c786110719249627882cd00b60164133887d0569248e0ec84be924301ec03b823104e9237e29d88de923f08f4277457d80f601dc10682190af9247645c871a90c30a14430491b8aa6141a2f9c5530a0916362c685f29233127c282491789c21c9a48ac22903d9244e1b484bc9223153c487c369098d243611084e89217137c39149098132241e13f81fa920b022c0f845d58baa199c2d949038aa214122cbc59700ad240604c838e862f232418b48ff847a065a2c4c639013216242ed81fc906f01f403d8553106d16562ca803c8afb06540b586fa8af715f42bd48fd8336067c1d880c9019e0ccc19788168a2f0a1428b46098cba1822100c131040207c2437c56d094a09cc24b886e894b142428383c7113d09d60b5819484e709d4139416d894a05b421948fb8456080a47bc8f711f30f0424d850491ef21cc2828507078609ca47ac7b508b21fa2479c71f0a6e1caa478c439002e00643468459083e1a6a477c8ef0f5a11643ac48ef887e11043a748ed8542148a475c27103dd1006200838691d30e1419646058c8e1812473c4a30865239613f815103f1181e303842691c7054410348e1841a13ca46fc3d311bb0a2428a48db87a622ac46cc83b0711235e32a86148bcf08fc27845a58cce184214bc057052e169431f85e691ab052c23c841c91a7126413b850691a3110c45c487f846a21fa467c267049d233613081ec91970da41fc48c98c66199c30048c787a61442462c22909e5230e249804e918309c428448bf8cb606242e8c58d0ba1173632a85cc917b0bd420d489f892e227a45dc2a110bd181e303863a91730c0c21348b7860610aa45ac48310a122ce21d842891630c0c1c448af82d610ca456c2ab04a122ae1e98514915312ac28f48a78a22212431148a5838e01aa2c3c5870c4d228e23584ec91430bec213462f8cc618ba44fc499009d227640985ca913719642dcc62d0b71226624084ec912f144c33588958b0e17640fc48938baa224633385ea911f161c329488d8ca619542f7488b890a2142444c28903f1221e1448512910b14ec2894883845e15d427848818b1e199428a487f83be0b8243ec22909e121ee40e842a90f308a410245cf8b12173a43bc55d10eb08e42784873893a013a438c471048213ba437c3c50a091986331866090db1194218486b8aea13b2434c47110a1219e23284f290cb156427648638a6621861e7851490bf088c102485d8c6610a242dc14b03d9216612081df0329215e24884da84e709cc0274855844a081a429c56909e1214611e84f2909b14d4426484f8b1e1994289484d89d2144c425c64f1093199c33248478ca619543214845845e13ba421c569108308bc278483f85ea0cb241ec46509d9181e18d858b0c0d20ee30a86550cd520e611c857309dd20de25184d8906b09c417148338452081a418c46b105f15c4276482d84e2141a415c307084d20a63338632904f156c27841a183760682412c41f083a0d1c24a804e90470d6c0e5806a830b061431986670b95057e04f809d02bd20860fc881f8852176c40ec6470c71057e0af81610aff15fc000481b8c8612f240cc09903f516860ad81f88b2f16842c0c03d0b02165a2bdc57b0001205e000803d0af619742ca481583f2193c409c6670ba920462c783030c66109a407c28f0a2515fe02b857f0cbe1682406c5a100ad202e0b38434901305ac21a4807827a07c2402c21d0e91200e40187b907421e92401c39707361ea2400c8010fca1fb421d87f2900320043f084430fc5200621e844f0fd51ffe3dd83970fa9) (ReplayFast.packedGroup 6 0x83c4cbc27f03f12646241891e92db11d427649678ab2228a452c0271149254e25482ad0a41253e23a84228b3f19742cf49498556082a4a2c4b3128920d62b48834928b154428f493b83b2131a26ac71b0872111426a87068b1f01f403b82fb0606163a492c1e9083d23a611c85768c63195431845b58caa16d2425c55d09e119962b988748c0711d427945df8caa180a056c5f50bbd00fe01f8717015a242a315c5530946147a27ec81d0c2d135603e80770d660174189832a8993212c288438584ce0ad2056c0ad077a1c4c01f83fd070a1354395852309da147c27e84c9124a141a27ec05b00ba147c29184f109da12cc38f843904fa0104021846f0e0e127c1b4850704ae0b34381854f09fa12f426bc9950be1135605683bd0e261c3c1e7850f070a00fc1d984d70e3e228c38d862b0e0614ec288866b0cca195433386370c46135449d86fb11d213c226ac05b00ba12dc26a493b8872120c4a448e9846613b43798481023e1c1c1d183f48c570e1441a80ac89af135c41a870289af14dc38783cf09ae095c43e86fb0512237433286670bd613c427ec20d058e0b1408f81d90de6091437b44d789720104021849f0a0d0e1638584fd015a0ef4389870f0aa21cac1e785690e06159438f85010a4e01f403c8077076618ac498866b0cd2199432a86630cce185430e85eb0762031426b89330e0e0e1417d83930712023c1cc86f3018202f427588e8870b149c03e807900ee0c9c1958385090a1bdc0ec82c909d6030c4a94933872a2512498c9790e1d18ae1e7862a89fb02b41de87130e1e154439583cf0ad21c0c2b2871f0a02149c01f83b30e1613f44988707072a0da41f9862b8c4a18ac331862d0c3a19bc1d888ab018a135a498c20d00fa01e403b832706560e1424280c30dee086c37944fd8e2e0bec27e871b087624be21388a19282144227ec20d0d660174279846f061d02b601f89170e2d00fe1fe807d00f200fc02180ad0792102c39384fd0a37146c39544fd8e1e1c2c1fe807d00f200fc02180ad0792102c39383db0a4e13743918575126e1c0c37984fd0ca71c1c31cc47b107d13f61ce89890df608a4279846513161c6a26bc27d050a253a056c70f07fa01f403c80ad09fa1c8c26b85270c721c7c26a899108c611dc23c85530ada10e4389871b0e0e1bdc395870307420f3c10e84e90c9e199c30888b10e1518e627e87231302194c38388a10e5613f4391870f07661c4c41f843908ce18e438d48a189ae149c27e87230e1e0ff403e807900ee265c2ab87130e060bd441f8327087211fc17d86f7043a1c2c1e683970712215e49784e88ca713f439184d70a4e1c3c1fe807d00f20ecc32989970aae1c4c38183a110ad194e27e87230972135c280870f0766194c4c087128ca71cac39183ef07420f3c4b6857889af13f439180ad0e1e0ff403e80790766102c38984d70e3e1524329883f0e0e116c1b4851f0e560f3c4b3483f80fa01dc41f44d780fa01ec26b46538872228438d846708d21c1c37b807d00f2102c38983a10a9201ec28f872b079e255c313862b0caa18b4329866f09d21454106821d04fa24ea450c07d00f2102c389851f0e5618e62a4807d00ee0f3c288866b0cca195433386370c46255c38382f511420c9a27ec0ad0e1e0ff403e807909b61c7c27e843908f611f438386f712621c4c1b4899f09e2147c38f847b0e0e0da423e86f708ca1c6c21c872b11e60f3c288866b0cda195432386370c8a18e426286fb03b224ca4cfc5270aa215a43958703079e14440ec899d8cda13144cac6470c8924c62b3840a89fb13b427e837f083520de22288b88c7310e423e8948815b18e4056872300b6017425a84b30aa220f2056c6390e3e1c3c1fe807d00f201dc02d805d076624c427e840b096a12cc38980ad106e1c1c233832c906f152441b8369097a1914323862912ae0f3438540ad8a9201e403b83b305d60bd41c28707106e0e841b484bd0c86191432a86470c06194c314831f09d20fec056820d01861bca498c6390e3e1c3c4ca871b12621cac29883b3077a1c4c1e785110cca199c31189570e0e266e23388bc926324c438189998aae20b2498c07900fa0ff44cb8713132618e438f8549132a1c6c38783b306fe106c233870710af20dc03c807d132e1c4c38583cd10ae24c427449978aaa102a4cac05d0c72016c21284b293270e5c38549918ad6102a26dc49100fa01ec2b2847509b5247617a87068c731244387807d00f601e403b83b30c72118c251841b09b61cac29385650ada15ac39187030e260f3c17a83850a221c1c33586650742195433386530c460fd408f86f301860834274846104761bda31cc3fd00fa01e402d805d096e154c2058713092201f403d855309b611d439184770e0e0e8423c86f70872246c13887030a9a087427486570c8e18e448e870a931f052c234841e931b0a14289498b8606236646c851093130264108892b0512261e49e81fa925324a443c483580f601e411c88348b47168c02b491d894624724c2c303071d260e231841a930313741de872690af194c32a862712ae1c7c2a988570a3d25fe181897d8712185c3238639084d215e03e807b09461c6c18183890c2e191c31c8427087210fc42b497b88c213a24bcc3cf0a2125de1c689718c3218b4337851092db14cc03d80790ada)) (q (ReplayFast.packedGroup 6 0x6dc1aa804f068a100c20682d70207040c092435581d203b41aa4a33845220cc10182a901490bb619d82ec94631c4c0028662945f08a410140fb8042160407d43518c6612fa07dc35101f62032516c1fb038207f217ec2fd071d21162b98844945700140124a29802a00641c34a27874e0e743e0498385ee260a512c3db0f75288e2278756944315d42ff43558ace0ef41c3840d080e0d541a084ed06420782346c8b90d19287e1e18508943701d403984c490e7126c43943fd87fa286a50ec01500320ef41c343fd80f201f41fe840c943701e403e840a943311ac279430b87460c2a50bc21b023e0b2250ac2851411284e23d89c48b27164c2cc492f85fa0e22180c301125d28460ea84be86c701d41b14a0f87221694300411587f20d9408a8596941b0ee450640df872a0da449980df07f1283606483b093bf00ac18d433d87f20cf41fa430b80560c74185831e8527008400d89df0d910a4614982911019282e12e8a09823e0b1a503c0050c392816002865c9407170c126407f80fe0e32422c4751089280617a8422810302041c648d987be2362216c44d085927fe3d1827f0ef127f60378073031927ee23d84ec93f312fc25e81cf06c527de015831e93eb118c20e436786ce12f22e0c5c10ce127ce232841e93e30da41d183f286170b9418547198e321b742cb4365876a0d941f949ef83b20b12349c1d90d2527b630f88fc93d7163433849e9848613da4f3c28f03f527961ad830e93c7073c26249e185260a442cb4817846613c2067c0cf102d277e1b4831c93bb11bc27649db80ea01c41fc49d98faa1eec1e687c88e1f1c3c00285f48bff090c2784001800217fa4ebc9d713b21f1c1ed87b893b30f3c1e987b693af1f7c3e283cd0fa527563ed83b70f9d274e13f825d058927463a684530f390d8e1b383630b2d273e046826f03dd042608480d2939b230c02789cb85ee10824e4c1c90265271e3a0873f06d61cd24d3c35906251bae37786ea91ef0a1414787648ddf145437389a68dd71dec46e87628dcf0a3c28a46e386d200ac18e43eb802e00540f843e787d6019c1f346df927a07f236dc6db0dbe0e841d3873a8dbf1ea41d287348db71f6c3a183a30f611afe17883268d6f1afc35b46d788a611743f2403580ee00d2369c6cf0e92084439646cf8436083c39746cb8faa0e9439e46c78faa0edc3e446c38e7202643b546bf8d7e1ee41cf873a8d7f0e5c1d287368d77198c1cb86788d6f1f6c3e083990e851ace0f881ef0366053a358c46f09e51aae13f820f05891a4e08f821b05950fde1fb8645098d1a1e2b788f68d0314b4463467b8876109a003c6a3000d19e634886b68ceb1a2c35946738d061ac2333c6ab0ce5198e34b86668cbb1a9c33146558d5e1972326c68d0ca918fe33f864c8c5b1a7c31f46218d3618b230ec6810c411866343861c8beb1a4c30c406b8cf601aa2f4c67b0be9179633c85e88047004c01140098012179201ac013006900c600980308067004c019402d80de006c016406b8cea01aa002c00500d5001e37180068d6f1b3c00346b38d8e001a358c6bf000d19ce37580068ccf1b5c00346638dce001a32ec6ef000d195636580068c9b1adc003463f8dbe001a316c6db000d188635d80068c3b1b0c00346198da6001a2fac6b3000d17a6358800680c30184003405f80be001a014c029000d009e01380068047008c00345e58ce6001a031c063000d00960128006807b17a401e40018bd200022c2c63f0b09160e32685828b8f19342e345af8c9a16ba2c9c64d0b25174e32e85d28b9319742e445b18cba16c22d3c6550b4d020e33180828bc3198c30e45c38cc617822cdc6670b3503f62fa80fc8b8317d42f245bb8bea16ea2d4c62d0b511676316859c8b5b18b431045ab8c5a186207ec5c301f916a62e080fc810716a404145a78b56020a2cec5ad0105166e2d38082807b167401e45998b3200f22c2c59b007900062c280008b07160c00049c585ea107a0afc01d02bd0dae2a189a08277003c09d4139801e04e2050c01d0141058e00f816286130084184430b80420c2a176c01105d90bbe00882ee810f01d41b5400d801a021a1b6c07506d900b6005802c924311ec279437d88e22482189c02906250c3e014830e862300a41884035804600d21bdc07d06f9078603e837a834b01ec0f0412580f20492018c023006100ce0118032834306940d0412780f2049a411c0291045029601280a482e7009c0b940a7804a029a0f1c07b03c504a603c812882ef009c0bb4179804e05e20bac02702e90be600c82f8829f005c0a749c388fa13ca4e0c39f1255213e4278640937f00bc061459f8212094202bc59f00ad26f61f185248c8f0c7418f82e505dd191632286470c5126ee4b288c68cbf191c32284bc8bf3197c2fc49b992c612fa4dbc83b125526d61b9840489eb121427a49b3890613ba4d8c47d09dd185632a8615071926be2148961897a18ce4b08632935b228421446378cd610ec31b42f385e6106a461c495118517f632e85fc935705ac10146378caa18dc21449a988a6248a4d3c2850ec9261e0258049093d224604c898713491846108811f12560b1c4488610934b02641ce838e934718dc32a866b0a250f1e1e383c5009d0f061e083c3009d0b6616c82cf040526861b4844509790e161388384933f) (q (ReplayFast.packedGroup 6 0x1bec002867291c700443d085350ff9004629485410f45003e008800f0821232604680d28c7f1bcc002863e9187080c103889f82160292439c86f03f207ec0ad80990e7d21be2d087bc904b11f424180410086127a410c1d70b2d000e0018a368d5f000c51c46a7800628aa34fc00310e50b5e00182d68d37000c4e640618006018202fc00300bd0096001802480c7000c03140278006009a014c00300510f1e00183c68d23000c46143c180060f02252c00309491a1e001889e8cc7000c437465d80061a1a139c00304e50b760018824809f000c02742d1868e0be215dc303062e109a0d2c003004e0094168820700060b4434f855704e2017c030866305760694285838103dd0696168827103da000c168869f0ad2197434d827100c217a40da81ef09be18840a58873034a039c16e466380060b4434f85690cba09c42f481ef0cc6142c12980e30d21198e001805f01de034c12942d18d3e15bc33185570caa15a432e85270d36001c138820d046a08dc11182d10c3a18fc339845d074a13a43278849101e093c30c469f80061a6c13880610d3e1a9c11a81a50362141a353c69f04e2230400185e903da06b41e3469f84e2142400182710d5e0b8c2f486a70d36017c28388730692127c0da81f501161a7a357c00304e217a435382390cba1a4428346a7800617a402483c711811a8e13880eb0a111a6e138856d0d361264283469f877a049a34dc56d04e2142400185e9078d1a5e075812681cb0394069469190e61a3626f86208d170f8414685188d071554282467f82b210a2082c10501490fae1ed8510802b0f341c44013812e0f741c6400380060fac00a869b002608a45294503811e238a116c3db071901ae1ed851480330f341c640178ad213ba00ac0030a06197452880030a06197400a8019002e01ac3518491084101ae29380130006152c29885490cea1abc34b8959054201ac1f285210392080c105822d0149140e00a8013000619fc00386830a0608bc3454503800619fc00385030d060054346868b8d16153c52f468d8006001c0098527143a1a5c29b86af12b20a84290820303920d742594683800619fc0038013002a149c3338545108219d233fc019002e11d420f438f8606109c27e838e8c57071c0ba45038032005c4f943799192109a14ac303147d005614a86a70026005400b822903e10a5600183790c3a0a5452e862b0cae2654532868b0a06248c003462b800613a453386ba8a07000c00c80170842124452843798026005400b8047844a07c2022c26703e5004e52d868b0d0600540018017002609fc30c804503e6099c02340458006004c539868314b61a2c14486af0ab60112009ca5d14b61a2c34180150006005c009852703e2140c353823d0c3a18ac33385470a8a1a5c35188a306f219fa035c3e300d518ae0018015002e297400981f10a061a9c11f863f03e6095c52d868b0d06287434b853b0a9e1abc35188650d2218ac1e5868c8cff2084316450394ba004c52d868b0a9a29d2009ca5b0d16005400180170026176c2ec881d0bde140c35381f103e608f411f82570c3a18fc16382c503b2047c35186970d3e15c41bc8003114618b42158003114618b4348830309da1204326450380320054001801703e6137426f86670d3628a4281842080271a0c00181fb03f2004c2f7888f14f219743418019002a000c00b81f109ba199c53b867f0476187453d84e909be298434d864d148e107a53dc457052a1a6a53bc683000629da53cc68303f60054001801703e208fc31f8a77813219e2504c5651145004e34181f914b61a2c00a8003002e004c353869f03e207cc34b823f04ae282431f40138d0607ec0478a5b0d1600540098003002e07cc12b82c7022202f431f811f14eb1a5c533c00314cd29ce32e8a6789ba299a34fca5b0d161a0c00a8003002e07c40f9823d04ae1874162815b03b21a7c41886a294e307644874a6f811e29ba0d3c1a7058904260e582b8808b296c3458683008a000c13e827f0a46042430c43df87be0bfc1c44a6f822202f2536c0ff014d23c623884f28213042412a4047808a011c1e48a288bab02d42ea81fc89ef15cc24084f6852b006400b8439083d025614a809503f509461e78515076209f4062825086f30064009843906f223c219ac2e7066929ae05681fc8d1b0e643464a5b8006296c532865c94d3204c0fe4a5b802a005c52d4a6580061374532866694cf2874333482182b629744104a65802a005c531c27103e529861d08a5f943a1a5a52ec20d07d5296e11c81f094b30f3449940dd859203741624a578aaa147a52ac3cd1489294e26f865c948f000c233847f148e18b2528c4dd0ccd0de61bc832c80d70f940354a4f8aea21d2526c24509e11aae0ec86aa9497030c05f80ff02512926193836107e6197e32f8628948f056c30e468d813207ec2ee85ab125518ae08f82110872000c04c81fb0bb6176440e85ef058e153c351862b09021a343164a458a9e24ca521c23f1483022c0f74a3f871e28f627e842a9193232418e42bf82b60264181844d0056269430b861b0b9e16ec056818b016e0afc0ff4a3b860a0c1c2bf4a3984ee09e40274a3784d209ac1e3804f068e141251ac37906550d560a5841c84bf076422e84c48233097c08c82ca850f07ec516828700ad0b5e1de85050a12) (ReplayFast.packedGroup 6 0x166053871700f21c4c21c870b072a02ac39184650e360c0c02c83890c2e207445c405980f21c4c02d805900ba0f3438740ab8872029c38b80ab08d2118c47f871e9237029c38b81450bd123fe37b80790e261c2c1ca86fb80f21c4c2a4806d0e4e1bec321888f10f713a4106821d04421c0c379827114811bee03c89130e2502ae38584e308720c5438d86fb0e3e123443d881100f21c4c2a483690e160c0c1ca807b00ee193c30084e9063a08340c78151120a28fc05586f290f71bec2718315091a029c0a58716906b0aac10146fb8e161c6c18180790e260e5421c80a70e2e11e440586f7106a1bec10b88ff0e5621ec274853f0a9a1c9c3818271123521ee0ad887b0cad20d621c870b0e3601e438983950606029c38b8479101620d447f872b007e17cc4af48ff80f21c4c1ca853307a613a44c0864e906b1bdc38580a70e2e016c106821d0e0610840a2817500f21c4c101820704fa0a84047872b0a660f4c1c8883b1155202e05387170922180a33bc703106a180e03687268b1f0f5c52d44d988ea20e225bc45f122501f612e86aa80db1374391806d014e1c5c23e807b00ee01f219fc08b047607c20e0c0a70e2e11a402e85e9061e202a03ec14b11fd01b64ad86f700da070438d80a70e2e18e4383845f0e3e10e4433823f00f90706053871708961134329872280db01b44ad411991ae19ac34040fb94d618f2036c0a70e2e1bdc03688670e3603ec301871e81f701e438980a70e2e18e438389370de60e8c015836901f6177c4fb831d05d6163c38540fb80f21c4c1b48543103501b637b89370de6029c38b86390e0e083408c84750e3e01b411c870280db01e438983690a860e8c015806d0cee03ea08cc20d00f21c4c05387170c721c1c37b89370de60e8c015806d0cee01f438f854306d208e438180fb823e076449d86430c92192c2e685df0ba216340c5818d13ee0c741fd83f905960b2408c81c103560cfc07d407d814e1c5c03e807b00b6017443289bf0e0615cc41e84b709b126fe39580790e26083437b80a70e2e18e438386f30056016c02c805d023e08a437d89bf0b66212428d870e937f01e438980a70e2e18e438383a3016e026438549938ae627a2496c55d0bfd24664ca893a922f099c285490b80f2264c38948258476022c4df40a7814e1bcc26f89370e45029e48b88250e3e029c395803f0aa61424485840f0086137c391892d03ce13c2485c919014e1cac432890a923312044854825922e029c395803f09be1c8c4a6870300f21c4c2a7811f014e1cac01f85510a0a1424412825712321c6c21d82670dfe21f437d827f058e17c44ca89a9097a1bdc1b4823d09ea1c1a412c551041a13bc13887030436209437b494d8aae230248cc91709be1c8c4a6840f007e029c39580410086154448c494d814e1cac4858559129923ee15088fa814f242c053870309c220d4393492d85f20e1a494c1fd113a062228cc459023e07641b4858b07f10ade11486b0814f029c15b843900f601dc1be872308ae10f437b871b044a09d21bec43911890ade15b82850dfe09f44968254856f029c03c87130a76016415b871b09be1c8c38583d30a3219ac49f842902a224dc0528832856f029c15b86f706fa242a15bc2b7122d2216101884f8262053a15bc0790e2614ec42784df0e4619b44ca803f056e1bfc13385090aca299a15bc0a700b2016c28782bd04920adc26f8723126e24a2427c079110a1c4a053c6fb014e1bdc4b5871b109e242a533c9a90e3d25ae107844102b610a448ec63d015a2222427c9170df6029c37b820f051201e4389853b126e144c3798671023e163416481d914121c7a30ac6150cd515f642789a88a3714ec1e788dc814f242c053871f123a2642053c90b0df601e4389888b0e0e0da438583950a361bcc12280a68a370f4c144853b023e22041fec62307f101e61fe857d0e4e146c03c803f00fa1014287896a94cb117437b4821846613ca0e8c1d11041253603e807b0946253252ec46509dd0f8604b83e1071925de11589aa8afb0ff42b385550afa1c8a4a8c2891031202623488088afb1cac2be870a92731554284491d8aca245a41fc4451455029e03c807700b2029a2bec91d0e3615f41cd8707107e25422bec57d087229744bb808f123a1c6c4a884690dee24e453284e8927301e403b893894c316941ef457d94c21c1c52e891d0e3625dc047857d14ce2996327884914ba00fc532851094cf137427484df0e4e116c23087170e3e1bdc24883548afb01e403b857c814f029c060497794ba00fc532897694c329844a84939841a088449c4a6580fa01e41e583d3080a1c4a530c91d0e3620fe233883e8afb0834060857d0de526062d288b0923b143c03e807900b2017448e83970e260fb401f8404923b260453084df0e2e25f4181891d0b1d2986212807d00ee017421c844914be1c1a4c0c3d30e2601e41e5807d1302101252fc31306552976293853307fa1c4a52dc5310a21294e4a387628c57081c315820493a715144e94a3983e207b40768a3894a307b4132c26304ca013a523c1f103da107420f80ed068e28e60db804e946f08f411f80308b5b16b43374a2b873a25fa514c34901e2013a50eca1d07860f0434382690a0d2876284850504d61a1a152c2a50a4527ce25682a30a4127362ae887092b3)))) (q (q (ReplayFast.packedGroup 6 0x1a3c288866b0cd224fc2f0842f141a0d3c197819b13c126ce28989bb0f8626cc3c989810f8219e4335893f0bb213843dd8145026605444f484f310ce10e421487bc93d3083411488890ed126ee4f489b30f26143c4c087c109e2159c4eb85150cd619c4318858d13021f0427884f3087219e43db89bb0e6e290c045850103e20e1c09a814505d610443dd49bb89e2159c3dc85650f7e02a44dd8769118605943a88a0583b2285a4ddc21113760b9c3a88257027a07b24f4c9b30f2626043e087b7041a08fc114823d0e6e1da43a889bb0f72159c1de823f05ae279628485051397125c35749bb8a3619ac33885d90b1a21bc50b8a0903b21efa4d9c9810f8226cc52787b893671edc4c087c10cf20f3c28a86690cc226ec3e18239136607b40a284e10f7526ee4c087c1047226ea4dfc43313ca10d24ddc98110a61f024d9c2570f6e0edc27d4981930213743e1498d877a1a0a4c2c14104ee07ca4c1c4ad0a41260633c84df0f76051449dc98104ee09e449d498183e6256c1c0869f0a15257e12980d3820e034a4adc08d03e525561358269009d254619785969277013c34f89ca926307b44aa81f291a315ac46841ab87b628aa0d3c1ab034d246e10781531111242e10681f088af115c3ab844b0fc1115e21e84570eb100fe01f8a28920700fc51b48ff807e28e2471c03f14a1234601f8a1c918f00fc5234003807e000a357c03f0d5d1a7e01f869e85af00fc16b469b807e1a6a002c03f00090f1e01f83c68d2300fc34843c1807e0f02252c03f09491a1e01f86868cc700fc331465d807e1972139c03f04e50b7601f82dc806300fc0184033807e00ca411c03f1045013e01f804e81cb094c127810701c9229601f805b000a00a421b487b879a22c2436c1f1027a009242dc0e91481202e10f839f09d11cae1cd89848e4f06d40f94723807e281238fc52109aa082a38dc03f078e12821aac03f02960d5420f834714710d0e3fb82890f390786203840b06860782132c03f04c91c66078827a83eb06dc0da81f48e2f00fc50344db807e081c21a84db08651c4e389853d0a7e1f62389c7db0a861fca385c53d0a821e722cfc10f0b3d0efe01f83bb077e013a383c39511611c0e29c88dc8dff075c25f46fb91c61fe237bc77b0a6a1e2a379c63b0b560e541e988b0885b056c21646a7848215cc4d9467786060e7441b84fd072119d620384d10809194e23184328c73119c219462d87c6129c28f461183c2100a301c11706c517a601f86a68af3072c259456d807e001433344db8216208a26ac1c900b700fc02d42bf873a0afa258c21112a112be29b88c6882712bc03484b0862f0e6430842bf841e0afa176c02114750b9e29d8a148577151c505425f8d3a1c6203ec54500f9070624989828157152c12f40a785ce0bb203dc03f000a18b203cc03f000a19d203bc03f1149016e0028026808308cc490403f80b61c8c020803f0dee0884379820d014e1c5c2f48145120900fe020820d007e1c1c053871700f601dc0a5847f032d010602080ab0ced0106055870300821c8c21c81c100f21c4c0538717007e1c1c23b871f0a9213a432788490576216c30142cd84460a8410142bb8e46029c38b803f0e0e01e438984770e3e1524498872a80831c8c01f8707014e1c5c020872b05ea01e4389870b07a614cc0e082cd00871324274404181561c0c05387170082010c15d841b1016216c25042cd814e1c5c20d841f1016052c532871e857700fc38380a705ea1c5a055c05b0156070601f8707014e1c5c48586390e4502ae0538717007e1c1c17a87230156246c21040ab814e1c5c01f870705ea01e4389854d10161c7c2f48145083e10e423f84e90dee01b632b805d83b2265425f405b814e1c5c01f865280b316d42e680b70a06062201fc60300b2202c02d872b007e17ca02dc0790e2615b438180a70e2e016426d87230a9a202c02e805b0c9e212401f850b04ce263437f405d814e1c5c02c84db0e46202c21c846106aa1bda02dc0790e2615b4381854d0742016440580a70e2e13a410e88d50ded0166053871700ba016c2b6831500f2180c01f85050af2016423282cd0839016603c87130e3e0da402c82eb0e36111438583950575017602d806d0e4e02ac02e8722815700fc481405d80ba1c7a02dc71f00b61c8c02ec05908b601e438983a106d20bac385805d0e362344181831680bb116c03c871307420c5437d81c10ded016e02d805d0082010c25084130aa212d403c87130e3e0da418a80a70e2e1c2c18780ab10da1352209c0a70e2e016420984ec8adb016405387170082010c2b6887b1016104c25088f38ad213b243dc56d007e01b439385690a0915b6301856d10b700fc4a6456d814e1c5c39180590082010c2b6841910161c7c250845b04e223cc10681ec8adb1c8c39580790e2614cc0538717074213743938271007e14342b6871f08b623fc335888f10f613a437b820d10b524de1e783b707e523fe03c89310e2523ce03c87130742202c38f83690a9212f442384e880b3016438540ab8e3e01e4389872b11e626ea02cc05901561c6c18a80a70e2e107c166c05d061e17a409884348157109402c80a70e2e01e4389805b00820174021841b10161c7c25084b306d2111445c893f0c8612f429385490a9e23cc3918703007e13bc29082cd0a11) (q (ReplayFast.packedGroup 6 0x2d760a288c696b708fc4904b598e6609fc3974b57828a04ca484c21112112d560ad8a3e96a72b9c3ee4b51848a13ca5a7c76113ce1d225a6c44d0ead2d2e2b3887c964f00a40318b26969300140034b47906621e40a8827d134610a25a2c893133d29b6045823f14d9236e18188da96870c0c1ca897c96831f8459fc4e10fdd2cc63c687b30ebe1e845988776967b152c2a687d895fb2bf43cb4b3b829a108259cc7890e96248c3bd4b378fd61e743b9899f0eb52c063c38b010ef92cd60a580469563019c5584147828e2b72594c56311d90a962b182a48397148c0e58b289667040408580c0916310ac31d85ab11612cbe59787ec96630c0c4ed4b2f933e1dd2596c0050c412cae158852096530acc2b641bd903a265421481bd097d06be33585d90961063e0d981af031d2c9e1bd8326964b039c07481ee964713843e14b218a12133c2854b1f84761d0a58ec6af0a110b9e10d82e6963701c403982c896330dd41a54b178d5e142a58ac56b0a1926e60ec89b8943b013450e43a58e8a0e945854b13932a0daa579caf30ff52c463d983030f852c3e15482a70009247648e8946880b100c16d8404961b001433c839b0c992c2e27484dd0ebe08843a248f791ee27fa584c7510f7a251c3b44b0780ce01942594b058eb61fac3b9815b15052c0e54487f4960322e43bf4aff8efa1d3c3d68767133e1e4257ec5490f392bee11c81ec95f31f542a187e2956f2adc3fe87df0a8e1e8a57bc4e10f312b1e5638784947328e43fd87f30a721e7a51cca7d14712bd657a87fb0f3e14ec3ed4af595ea14d4299879695eb1f7c2a687a295e71dd4144879e95e31e6446e876e95df150c0034aed8ab2254a575c9b90a212ba63f887610f6a1f143bc87a3057e1d1a1a1c3430ee52a7e3b7879905122a7a573c4e10fa92b96030806300be2ad2571c76f051e2a7a570c4e10f0919de3be87870f121dfc39886770ec52aa653a8aa8903f056c40f899e94f71f6c3d887fb10061f0453d88ab107622c24edc99f13b6176a4cfc15b133d2b365668a27073e1e924ffc9ff0f1d2b7e144877a94f729ec3fd4add844a07b256dc7d711721ea2540c7af0e821dcc54089a495b313742b649db903a10b2437c77f0ed21e4c13f886e8b8f276c38841398b8e04e2552caa50ead2b5e0a381ec95ab13843b74ad38ef60a243b14ad192d62562567c7c30fde22c43d94acd8e6e0e6c39a4a6d818629b405f43218642100a565c785050a1e62564c4df0f092b1e13f87988a7f14fc3ee87f90a9a1e8229fc53f0f3e151c3ed453f8a7e15043cb4ac395862b143ec85390f2d2b1629b853b0f392b0e3ef87f70a9e1e8a53ec5350a621e72294ca7d0a5103be07780f103e52b063bf80990e612afe0e5851e957b20744a34abb8fb61fcc2a7879e8e172aec38587f30a8a1e7a55dc7a10ff2152c3fa4ab9844e07c255bcab70fba14ec3d04ab78a5e14b43cb4ab58ada299e0028a6693df09940f9488d911a27ba1a8c1d90a8a0d42303c02b0c0d294e3c38a530e95069e0d387fd0ff214c43fa486f8ed221bc3a84aa184da07ca53eca7d154215143d14ab38f261e443cd88370f392ac603482b4955f15cc4204aad8ae221f253aca750f3a151c3ec4aab847607ba0d3c1a70ff614ac3f94aa98fea1e842a787dc94ff29fc3fe87f50a6e1f72553c04b009a09ea294c7fd0fea14e43d041a78a52069a33bc0990ced2a960ec879895470ab41578004954314ac53e4a9f8eae1f843b785131282251a54ec74913661cba54dc2b305620012549ca97011a0504027480390061ec43e083950fb52a3654687fb15261ff245bc7c50fe222dc3da4a998ffa26b43f74a9784da2a5611181ec952714fc3ef4a9195161ff2535ca9109ba29aa546ca93151a1fe2549c5290a661f7237dc2371481004600886fa95231f9427087f8951f1fec26e87fc83a7074c3fd4a8d8a5a1f6a545c4e10fd12a2627087e2950f1ff43e183d30fb929de53b87ba8de71bcc41b4a858f7e1fac540897c95071fdc4d687ea938f271c39d4a818fd60c0c3d74a7f94fe1fdc29687d894ff14ac2a187de94fb1fdc297879c94f71f041e987da94f3059c09e813294ef0f4c3ea4a758a8a150c3cb4a738e261fd43fc85490fb929ae26f87e694cf138431041c7838e0ae250fc477117919762b78a1f0cb929960028654802300443cf852f0ff529461e683970711180e175898e819f180c16440c98192033a4f7c54b043a27ba423c553139502ae1b484e9108e02aa523c3e314ad074e26f87e8834f14f43fb418d834e074c0c64a3b853e01dc111829d0bd2081a51cc7a30a961fda2e3c5c70b3126ae11289aa946f03a40924679800a19e250ac225142926f62a6807882e305c402d84ab137928ae12d836284df09bc09341e38b2200b20d6c195032606b40f1489b844200ac274889b016922fe110802b117e13a2514c14503e128760a688ff084128560b5820684db09bc136804e94170d1c0274939877a24e2503c485046213ca18bc7c10e861f3c3f9879f0f161dd43ed827f079a153c18b4103881a040c20149cb894a272c4f44a05890221924f4c5070a0a0f1435749e18472209a4ddc46f002d26ce2a78a04827f04fc20f468f8cf226cc147876904fa0a143c989810f8208bc101816f0f7a0544287888313ae1ee43db87090d9a) (ReplayFast.packedGroup 6 0x27dc185809105ca0002084c253049e041c084424993fe09245694adf8ef614bc3c646c38ed60a243ca42e7914615c4574814513ea124c248846b16ba08fc114820d05ba20e429385590996194c0a88197011a03c40f989ef13ae095c375866b0cd219c42ec86610b1a2ee417384fb076e1dac3db86c315bd2c963e1852f0f252ba62358b7085cf1d143af87a105ce1e3247dc4ed0ae228245a9416982d223ea562c3710805000e1de8002943f2b5c0274a13847a13c2493c09907320062408c8d7102120ae30085a50d45208e0a6804e8d432cf43bc42698922287a0aac5731131046e1dc811a826f141c2828269078103f6521808b0a021abc1788386819708cc1e684f30872032c3ad8b6f11e21ebc1ca8a84819705542f382330c5e13cc21c84e10fea032c20882eb1486022c2808386819705542f38527046613cc21c84e10fea15442b485e101fa04d409b81ed01960cdc357415582aa1fdc5c18551102d055633483cd07de143c0aa8a7f0a2105560aa82710df50556562815481fb0ee41e680fc82ab0f34334851081fb28341d88789018a249a065c7f70f3a08a41e686a10e3a05ec2ca859901962e844b8882281971fdc1e686a10dc21c742888a830fd619ac338815102aa056449f8203040e20ac5bb827d011e015c2c18117019603f2411c22907de00d43d783950032023c43c80c116662c92404c8af10120a7c41142f3809e1a7c179485b811602fa32ac4290fd905e60e48178881b14141a2840c87570d5c1ae840a81e303c41d58a1281e3023407881f30757051432a40f190b61d1c5de87a301e21de410887b50096095c35782650ffa1e3c4ff87c5032e2ba43e98819073a20f42eb8b3d0a4e19842e1824d075613ea078c08d045223140f881ef082e03c41c34bbd8472273a42dcae3006a030e046823f10b6030a0c2c20f02b606144a348e383de238c04681b5009d2eee1f787d313ae0edc4ba44a5894a132c28540ed92721a0c076869e975f15bc4604b618f1a1e242a2877a95df0aac2914ac7895a147a452c00514622294577856c944700140d249bd8e4626f4518443188c610c206ecb610fad033e06e80ce8daf2b1c3b744558dae288c3ae444f889e1fcc3f184550f5d113e2278baf0f612ec63c1876d04fe1e5a227c44f17612016109880495fb2c6c0e8858104b20b12551c2590b0127462328aa2922327443cc42ff86d20bfc4888afd07f12ee65d58782963f1e2c58f879e8e4f00fc3934bb7884e1fba09fc47f027d06e60e681b8976b24fc5af49c189ba1f0c3a289c10eed2ece3be87850cba1dfa408c30313490c6e015831b1022180258fc775165e242458f875c8287050c20e4afd822e074255dcafd1575000e00185089763116c3d54baf88a21f925d6c7f50ebe248c3d04bab8eda265c3cb4ba989be1c8a0d6c16b03592e9e082820a960324fc5804b818fde1fd45c087e6974b1f5c2a3879a93cb27943f74ba3890a13b2371c399088e1b8a2c4c3030b11229623588a48b1310b40ad82150b1112d62b384ec886f1df43c4845f0e95009e014802700c212d421b48a5894622925d0c23f0d61260e1568982964b2c94094416d82da00125cfc7a105121dda1acc35906ba10c25b8c027005210d2551c43509aa10c21adc43306b610d24a4c2af055a2a8c5b88949165a01ec2b68717000e15143194b9d847e209a5cdc2670a11098e1318252973314a43fe87e70fea1e842be875e957b176c2238abc969b0dcc08148ef91de1eac5a687e084ab041412a4b9397261e425cbc4e10f192e56270873c970b107c0da841a857f1f0c3f787b30e8a1d7c15f877695c709144e1429d95c61e120edc1db053a2e1254cc7ef0ebe1ddc0ad8a988b2f1a6436c87150b2d0aee15d878e96c31e0c5b0879697271eac3d6874f12d61d9a1bdc151112d0cae195832906820dea59bcb370f112b7e0fd89e715bd2e4623e823d03252e365c68832971f1df4538874a971b01dc43c4b8b80b606b25c4c289112d26c611889b0970f26b43cd4b8585c20b7c0748126932315644c84b8389c21fd25c0c7a10eee18cc3af4b7f809601242504b7d8092053416e4b7b888e2172487c445121d252602d85e9129225625bcc5110ff92dde18284268dc70c0c37141e383c602da5bac2af0a452dce223892289af12fc26b82ca8237046c1fa496186d220dc222896096e30ab4157807896df12145a84b6d890213ca591cb230f752dae56a877696d32b843c6419788fa21420c9c14b16ba065c0c981c302f12c2649f8b0896cf1d345af876496cb1cf43b78b3d925624f44844b278bd2016c41949e596621f0a47cc151145d18ce21d89a90c66251a27ac24109e91936002864c91a70d141bd45198746146216bc56705ad226e1d3889a917f118445f465d887e22e22b5c56b11a60f044f242738ade197447c827293f3286c4fc48db872a236a49bc023164d14662a7851891b30c1c46c41bd887606f244dc461113522fe1d388be896f14dc25b48f7888219fa43dc52d126d0a961f282a48e370d2438d46a3872a21ea16ac2d50d45092612488f695fb2cf457e48eb844623aa566c4e315990cd619d8334807f06dc01f4b6380e201cc16543d587aa045c1fa416182c210a25a2c9b7095d0aee3d187df0e8e27fc3bc8761168a0aea5b0c76d133e1d525afc447128d))) (q (ReplayFast.packedGroup 6 0xbce004872305e62b621f6c15b0cae2074225842885e70bcc1c2871700121c8c22580c1004e01e410e84e90c9e169400280ed0c9a1c3c1f6855514621a8c33c43ed870a1c5c00487230896030403c821d09d2195c4ca83ed13962d221f6c44b12450bce179838f804e01e2091c20d042e048c33942f380121c8c00282bd0a82152c4de866716920ef41794385800a0e14596814b01ce24ec333438580122ea215ac28511a106961e9867881cf002426e8722817b1524465402780121c8c00284dd034a199a011c0090e460014014805b0872110c21a807a8013001405e80070012009c0118a64804f009c0048527000a02f400385e9171a039c03c85450cce12cc29082b5070a0cae072850881cf002400280bd000e06942b6854313c228c2013c009000a009c53280e700f206944f088a481cf039c0138a65000a002405e80070a8a199c2a78a31173a0b5a073c005001202f4003854f1462009c4138a64804f001400480bd000e008e29c852b00f2288c3334009800a0024532832b00f217a45c68959051219e4011870f00d619ac2ec84b10c7e08fc42d4009801228c42ad8005004e18740738a4d0c7d039e33c80c109e213b41188439090a11c44ac864d00f602641c74027800a17a402d80e70cf20024518855b004e02642f3863e804f0fb403d815b065601e41078005017a001c223802687db0cac03c8005017a001c0ec8679001228c42ad80c109360fb41078b9d13ba18fc32680990056101c32484be880f16e42d580b7071a04441e581e087db001402d85e901cd0cae0048a4f14610c8611683db12e1009e07d8428801302f4002802900460fbc190864d001201ec237832a80130c8432683ef017a0014014802306560014190864d08f6109400483ef07d202f453389450ccd002600280bd06421934013807b000e002421d83ed1659009e2378026801319e453283d30a2219ac49f867916ee0f4c00280c10bca00242f4805b0a22236433588d7071a10a40af80e687db0fbc05e80050052008c23d832a8643001405e8007064201ec33c870f0d46185c40e88368643001405e800706d219e4014802313a2188422883210c3a11c401389cd0e1e12f45c586430462091446b8959124e18fa190c005017a001c01489d10c4211441b4867907da0c84532870f079a146403c881b0e1e19e400285e911ae249c45d867287db0fb431f4321800a00a44e88679017a001c2578005017a001c310845106d22592104c3cf114e21ea091c2a1041102f600285f5000a0c843268023005202f4518812300f228145328679164e256428d866b11ae249c536863e86432c9c4ac80050cf20fb431f83210e2e162403d846b0052016c21a432189060c84532812300f22c9c4ac8515146210062b8891e87db0014593802314d90c8600285590642272c333432189c22cb40aac47510c9048e02d80050046048c241885882471c5c59389590ae617fc33c863f02aa1934451858900f5030620080c10c7e08fc19080c181822d2400284010cf200a4011839d0732193405e8a30818319e4060864d02460e74190c63f000a008c2f4885a824703043268679073a18fc11f8400818312e420080050052008c060812309d60ca419584b505ea2ad2091c401000a27ec57280050052008c09183210c321abc49c43218802030433c8a31073208fc31f41238802277403d84b901822e8c38b800513f61884276867914ca0fb40918a31073218fc2ff881715a201e2091c3bd080e0c841c380bb05ad030620080051242030403c81a51569030600284010bd2016c06080e7906619ca060c0050802248431086b100f613cc2428717041e07640ad80c10c7e039c4b58a6481cf10044138a31073219e2060c2bd0802001401185e9018202fc08880e70252209c53288890a720a242ec85ef059102f62408a348113022409180bc88031c8c00286bb0cf20e7c31f802300522c342f4862b064e022c20080bc8d7f24e41de81b70d0518ae00282f50d1918661b986be893710e4002802909da27443108023000e009c228855b06561932179c05f00c6018429a854114ca199c24885f281db0bd4014805f00c6018401182f3077a1c3c1948327070e19e421c847708fe11ec1b080ed04e6001c38b872314ca01e453e81d907b6267452d42f385ea00a401182f308ee0ca2179c06300be018417a80071462009457489370096013424d82f31336108421c847f08f601ec38b8723034a245c2a486bb00f2186410e84e90c9e204c4cf850b0ce60794315493785ea24da574c2f5078e127459d48d191a21862361c7c3156e1b0a4dac3bb136923e613e88f895a700c41964aa38a761dfc0fc85d90cd622aa504c403081627fe0758124931708c44e1491b879a1daa415c82b0dc523ee1ed898a84b7096c55148df8ffa0f3c3e846c38d861d1246ec7970eda1cec48487828d871e84361877683ff11ac462846b10a207fa440c4e10eed1b0e3fe8a8705c914560d788de85cb06bc46e41ff88d62194504883108d620e455b8a19041a08fc17285150e8a1d7c3d087770ffa047c1448a870f8622041cc8099115617ac2d9866b059202dc2ec818103fd14561728a19047e11ac41c883114122adc1db89d70fa61dac3db87390f2a1b0c0d7851485cb11ac17388fa800300ac08f85b50bb2177c05b891b063a) (q (ReplayFast.packedGroup 6 0x76437b89790cda265426285bf06c211ec02082f515a50c1e183897c90ff09bc3c5849d159109be2aa8b9d05ad08ae2a88b9683bf1e2437b874b08a60af4288866d132a2ce207fc1df0ac20a8445d822b10fe03fc137422b854208ac16f493b927627360a2805e92ef0f4c3bf480988d220244bb49c58c9a148a37bc2bd15be1bdc29c89bd8aca1e22250c1b7094125a61e789689377154429049b782de017a4d0c7dd06d21fd2067c54f019d1bce37987fc8b7f153c5c741c78732071a29dc53b0b7d1aee2b286ba8b0b153c2c2462b8a2a18aa430c53b10c102f61d080bc933f1d7c45f87b2933b1d143af889b0f6504962aa812514ad25d63e887dd079a1f0a4b8c8df16f125ae3e687cb0f8e26843d34965879a0da452c83f9076e25024afc3b7001125663fe87ef0fa21ecc3a287c312a30e7447d4007800e1d024a2cb9f0ff925063ee87a1023e1d1249ec55d10810afe15f87a0926f1ea43d387350ece1e441db85bd873216f2492c6d30e661d3410a8764923f1fac3c387cb0eb21cfc3cd87d703b216fa48dc39d167923663fe878d0eee1f0c3af87230e8921ee43d877c8de71f743e186f30f65070e10181c3033117ee1e687cc83eb022c4a6823713d207d41e340078bf6001c46c80ca91db030c02748d98116201e403805e819700d453640078bf6032c11984f3011623440038145100e122a468c08b157105de09881769197156c3e683b70fb117ee5ad8a890bf5135641a82ab0ab6148c29083e507c613522fdc7f50ba703f42f340cb8196179c2b385d281971f6411f8ba10f7e199c43380350f9a1f8c0658a6c8ba708fc4338b0287a3154427641a18bee17ec2e98057007a06841e88a0c9163022c52548a9890620ba1abc3570fed0b4e13a82d31355229e3b6891b0ed11a5e17182df02021a5a387c7830f121dec3a5877d0a26258c38748a58096261c58b4807847a201a1abc7b512c21fc20f0c52311522b1c1578004838f0fe44b7892a8213159c084412587560d5c0e340eb81d604040f040eb83c203ac09248a38f9a0f3c582488d8662254216bc56505ae13c243dc73107461e0a42dc303116121661ce89888acb15944e54819935a1ef2350c78f0e8e1a843d1428f851e2062087c521021e147a426ca250f9118460e481c309a515f629c857c81c7099c022802784a6038c01340eb83c2012c075861083b701940ed419991da0a940cc4827877a2c5240dc2810506096451546df8702142a125c1d9023e2dcc26b864b0b1a092c4d945bf850a21844f58a168b17162c00445bd879a1b7a2c2ca550c8a1c3a2b6c2790ad906661f1800481a3093404080d10b7a16fc2c181990b091c8e04c8215125624f44f3471781320c822d6c5ad07611b7e2a789748d3f08e44dd468381321b7c4934507911a13a224ec49d04ee09e434f8506893b155424e450787821a0a24ec5070a1212741e0464d87c61932387c45f14e11b9e11f8866896f12bc4b184b68d7715442918521160e0d761ae83e88d1b0f3c57546798012047c1d483f8835f06bc2894673879a2cf2333c47116a119361f280048c7f22e44a083ea8c5b13cc27884810aed18ae2a38399177518862b388168c3b040407f820a8beb12e41f787a3158629c22f4c66b0a3517963d7854f0f2115b64c385068013153c1b480088a831fc43d187790ec2267c3c744b38abe18b209fc05f05ea04fa24dcacd0f821d0c1ce87b08807100c3a1805f144e05143d884671389100e20184671599106e20e841b029a0bdc027440380be2b340a289c487ff0f042018505068a127a1fdc64509850f0e53b87e8801f003c34c429b8536093a1c7c7fb0f820c843e7438594f2017a030c13d00bf017c0304063846a273c1368a1e80c3018c030800486571fec3a187cf0eea1e2c3e083db136e1b9a179c3db0fa10ae63c3879b0ee2242439f42b58e7a114c396426b8faa114c3aa422d8fce114c3af41c793fe100a0b9c13102e501ae035883b0459069600e801f03fa1af209bc3bd0a11048e1cb83f4821304dc34f83c304d61422076c3db12f9039e23d892105ea27ec481832d07fe24941c340e58ab613b2060c2b3000901ee3dd879916ca1e1203ccab10a420d74291406d878e0e044c240698472214a02dc22903dd010e1cc89748053010c48b80290d3e02340228419070d00a60148043122e15942a885690ace099c4678253020e016c46481ee80b7094c0838229120613ac08482b9038e01a4469843314be232416883868087099c072402984ce0caa013c26712be233a011c5e1076203141294009823e0e8c1fd4005800a002439183850e2e016c53281230052001c01180e70cce009c03c854b00da0302014c05b14ca0014014804300f6002439184a308621a3202dc0090e46016c29a838e80b700243918ad9071e016c00285e900121c8c1c28717043a03043278849034903061c2871700121c8c060800509be25ec59680ed0c990696289827d0512082c3394043870a1c5c00487230182001422582f314ca009c03c821d0a6a13a432b89950936010c0d28a3101ce199c15a8b73000d010e0048723070a1c5c0138079043a112c06082f314ca14d4021449b80121c8c1c28717004e01e410e844b01820bcc4268a6485e70024391800505e61a32091c3850e2e002439185e9000a016c10e812300f1) (ReplayFast.packedGroup 6 0x8cc1f283e30ae910361de855b026e18cc2788003017725541c380bb081907862ad8a4f10fa13c43cc876f047a1d5c13787e70b7e1f8c2a2861103c22dec3f0461184de1f9c52787990b7e1f8c2ad84f1047a1d5c43e876f173a1cf4000807d0bde176448487ba8b7f156c278823d0eae21f43b78b9d0e7a20c444c87e10f5616243dd458b95021efa2bac2550e3d15862ad8aed138907862ad81e113061932242c48501c912de23888ae895f248c21bc96307d510765578ad4883308cc55784f316da120c0b9c03502e50ff61138a4087af157c4a9864d0a3d0be61148a1882e7022c40b80c30ae2292a094c64d0a490106251846313ea1584329861102e5000602081290002199c00bcba10195000602080010472005c41882f916c20f5a17cc041002e20c43c4800104721dec11e874b025218cc2b3878f049220f417c43d78082005c4188789000208e43bd823d0e9604a43c68ae108ca039c07284370f1e09244dc851285b707a40a68419045f0efc1c3414f939a107200bc00104721dec09487630082005c3c4856505ce2da200bc7310f06005c3bf85bd0f0100062788041000221a43a5400180821ac40a7887b0f061df450c87890e62005c22f80010aba1dec0efc1d90b15000609480410d621df450c8789000215a44338b6880031e3c3b1821508be1e0c1b48041084a1a14360877b049214544d981df000217ba0a7c04110ce08bc278412987ae0e0c02080a3045207c40f781b310d2219c194814e814708a43588667102e022c4688a43006a02fc0d980c312ba028c02782db0252159c55343d7845201041fe881701160f5c1c34329845205bc19443fd868201021ebc05f070226dc0f781f105b214040a08718868308a44db83298406082644f8832802f005c104887d0ace1e3402088c508ca2b82117c56716d10826020801710d21d2c104855b0f1e15d43bd824910621e2411780e705f315f43c2422f8efe1d8c00b8209008221a42ad878f0a4e1df4065873115820e74190878084131d8c020801710621e241d989dd09da20f4278877d087211c4106874b0196293c398877b00561dfc560839d04120e1c042808d05ae02d40818b610b6e0d8448c420985f2012c1a08102802f005c3c481ff0081005e10480170f1d082602087830f020edc3c6855113ba1df43bf83cd107a13b43c284710e9621dc3bd85190bce1cc200bc04104121dec194878d0ad227743c180170e9608bc3be43298f060edc3c042d384721ac2117c4b70efd005e104877b0082090423888710cce1ac401982d3008211c412086b10cce005c3c6877f10f61e0c3b18ac107a61854340420984121df411787830e620104358877f0a2a264a117cba1008108263c184b900820c5410483290cce08ba194c78306d20c5429b873110f6047c3bf83d307f2188c42484ae845f10dc2df42098f060da429b84b90c921744104822f0e62047c4bb83f8845f0c543c180410cce00d4117823312ee0fe4088895c845f010433382bd0a1e092438742098f060e543bf41df862a12e43c1804107ae077c10484370b7e1e1432088490e061d8c117887b0466219a117ca610efd082618a84510b7e19043bf839514c1077e3c183d706d20c5429b80410cce1cc443d877f023e29841fe404183be0ca40208883045e21143c189210f1223ec3be887b06d224f442088530f1e149c10440418f0e077c02086770f1220bc293877b0d461d2c0ec8447097e039c5808642905f21f4194467788ea20ba020c77b0652077c020835388ea2312020c7890f060d4c351877d10fe0ca43a581df0f0e01043c7877f072a0c0c3c0882b002a1cc446b88170c4e154452c83b70f190d4e19481df08f62312194c6a303be1e1c496896d0cee248417a847b12060cb4194835311a622f233bc74b0ec61df406586770e6125b649687890d461d2c4b6877b0ec6083c3c3844702b6077c073877d01961cc401589350b9620a45af496d949e077c11c89210efa24b43c4878306d225b443d88770f1e14dc42982098f1a08243c0496d83be23ec5108782925b077c23a88650d461d2c3b1892d0ae61dec10785710f0609243c7878702b62a8a496c96d03bd1a8e11e89c303bd13d61db86f6845725bc35141df83be1e141158a1309e918ce2ad82d689eb13d431946f7879a25cc35146338f0a077c115892d0f121bdc3c3863309e124b643b81de8def149c37b887d0ec521fe2a3854f12591bde3c286f70f0627840ef87890a9e21dc3bd46f783be1bdc43f887716c11bde0fb81df140a032c0ef8a050e961cc43be87870cef16243bf44f593c21e120efc78513c21e043c78ae10f1a077c3c18a4f0ace13b4278877b0dee1e243c38633048a1214118877f07b619da0efc78f0f0e2b843c687890f0a10ec1e785370a2219ac336893f132a077c2b489130efa210427a8a5283bf1e3c1e787870f1214dc288866b127e17643c2877b137a1cc40ef877f176612c45038762937b1e143c487870f1e0f3c29b85110cda265421d89d1167118ce3bd87850e9618cc4c9c2290ec524b64de878c91f723ec23a899291f71e241218787125a24843c785370efa1dfc1ca88fb0f0127862b28b9693a31dec3c786f713a21e0c3c0878712f219ac46b877f0d462dbc3be49d193a21e342b38a4c93a32b8c57040418f021e1c3c4874b088e))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c4d14243964621341ed84e10fa108c63a0879d0ee624243df41c98eb61d043b987230f7d03f623d84b481e3005c11880fd08f60bd449080f112061a44196894f06ea208a07ec23101fa072434f8a90839303f40e482f9002d072611880fd1742090c13a40fd849e1e8c3f8823104861f7c3b081c90ef2083c07e8747053e150415d82490bb21ff42f7856513661fda14fc029152103f611f85e701fa18b213ac7470f8a1de43d187df13ae18ac1ee80290ff907261278231048608a40e4862c802b0e6422088d7127e005400c83050cfe0452127c239046213dc00b42318ec21ed416a8747049e09d447a82df0fe208c41718601105222dc0a88833145e0a7c05242e38ec21ed412182d5049e09d447a874705be1fc411887df03ee1f1437187f70aca10743fe42df8472286400b42758e8e1ed413a87f1089a08c44228016849f0b543a382430fbe1ed43e283950f46047c0e487fd156e093c13a87f109ea1f4a16ac2d501950aa61548ab685ab106400b42a98aca2b0a153c11f043602da13ac2e7002d093e00b85651521090e12187f70aca19dc54842438972005a118c7c5073a1f143bc809906062d520e4c565002d071621b84c4835b093c15482a70009049e2b88898802f049c54880170ace179c00b856705ad049e49d87f70ffa005c07880e70f6a293c3d18233032e1d84093845f1246119443386e70c86106c10687470b9a0b6c015893502a216fa093c01701ce1ed43fb87f1088a1ff452787a30ec207243e240178fbe005c53f81ad0e8e049c11882430f6a1fdc3b0845f06d200ac1d189130c86177c18f82eb049611940e2424b939a107a121ca7f0fbe1f141c28356846327ec4748920835b005c3fe8a8b047e06b400b8a7f0fbe219c0e2c3570f8906b600b812713f611ec1218576824f2a4400bc7df0fee005c3f88127035a1d8444587b50f8a275c2228b42835b1fc43ef87f7088e1f144eb85d316861ed2093c0170fe21fdc3a381270fe21fdc3b084470fbe00a403480010f462b0c10d824a824f222c3da87c513ae20fa00bc069002d045604b80930afd04062b4823904e20b7c171810105aa049a00bc7df0fee005c23787b506d211c401a876108721f4c39486ad0dda2b0c2fa86490ba200a406180010e8e066c0ce8331022a1f1200bc8f315861e8c3ef87f7002e222c33387b500661f144eb874706d2047c0e38779046212dc13a81c50359005e46287df0f8a275c014801707b90f861ec863887bb1d1c1cc86a087b30bd402f8131083d03ae3ee87b30eee25d43a2894101d50eae1ca89648487090c2794043879a010a1bcc68b10760f821b8c89d126902ee1ce87228007159c27883bd000604dc05d82d686a30f1c01f81b10d2d04561d183cd01be0452061c23f018622c2157c56313e62712119c2330e150ab626e84df0f4224ec3cc426f879a1e52119c4f90a52019453a41e187b20f742d141298c6e0faa092c89b0a0622fa084c64d16ea0012075c369038d039649a8a690b9501962ad85e7149e156c07584f1041a039423e847b087220f433b80650f7a1eb43f5873f0f361d640ec802b073a04243b8849d01320afc2a28129055a049425f41298ee21e6c00082b91126274a084c55b10f9019607580e508fa11ec21c855b107a19dc08487910f262acc399874d060618ec015839d12fa16ac1bc83cb134a0d843b28a0900ca2c1c1598128821303ac072847d08f6156c278867702121d6c3a8874f0e5a20dc181863b0b5626941148748821303ac072847d0872156c41e867702121efc0ec85250a8a12fc43e8b090c85042607580e508f610e42ad867702121ebc0f086330f6507860ec8545097e21f43218bb50ecd042607580e508fa11ec21c855b107a19dc0f080010466042415f88b9039218ec2d5858a83c30c0c07580e508fa11ec21c855b107a19dc4ed81e110fa127415f41e1839221f43b941c986a220da092c6430c9216d420380b702220eaa075c55b04de0724256864d173a049452784ab106203ac29141c98ab613c411e80e510fa293c092826f03c2122c2b284a9094e13343268005081604042b08574824b0724000855b01ca10e42428a4f04de049432684ad03c22e7443e84e10c6613520e4c26f024a19340e4851d0ab613c412781e50b7d0496527826f0c22156c44c89dd055e0dc42ad8579160e2ac440b812486e31034157c4850ab6277444c86110ca6252415783710bce2822329c55b13ba226413786110af2185643e8ab08c23156c29144d58f421ddc3f7881f0ebd09be2ad887d03c21354137888089ab2e7452781e109aa138431987a089ab2e7432984d50a4b18cc3e144d5973a194c2ad82ad000221f42928a4f03c20394278823d0c22185441884d5079618cc3d9891b0e89194e27081e08c2b122c2b28b3e8c23109424585650aeb13844f245258ab613c411e820d01ca21f45ce8a4f055a00040f0889908de13842ba89bb0f421fbc3af87f50eee09fc29245758ab621f45ce81e109c215d431987768aeb03942378b9d03c213842ba86330fdd15d62ad8b9d113213842ba86330fe915d62ad80e509e208f42378b9d041a138413e85748b7f04cc02f45758a4a18cc3af4525957a21ca26ac525156203aa156c5210a3e0ab432643e58a3e2cac32643e3948e043c59580048467156c15584d515de) (ReplayFast.packedGroup 6 0x52435c8447089a05ce3708a050d910526277820d1362069207ec6e501fa01cc21e86d908961ae422486c908861b8402a86ed00ea154c2488505140205241e340558da2007c00e802100a901ce368801f003a008403986e502d628f41c9416b87b60f3400b80650da901561ed8055072503f626e86e880ab015430b40b189c21ba203ac021003e10e4215863b0b5601d4372801d01fa1b5403280b10dd903f6010801f087210ac31d85ab003a0e4c1e686d081631b441ed839280eb10e4039c01f003a008451f807309be1b62039c39f0d6a0e5c36a839b0d920bd44e6807181160e1c2108727077d015640e842e80a705ac4d5822509b501463dd873d12021dba01dc7cd0aca1f3a01cc2f30f8500de40788a70a21002e012800b0b2600b2012c70d016205cc392870903160144029803900aa00dc01d818304be0be439080250dea01c403a80730e2203f40e383b707321be437b8a070e0901ce17c872100ca1ca403980250dea08ac200871c84570be43908065048a1ca2039c2f90e42009437a8439090601ca058c0b10de101ce039871c82e71c34384818b00a2014c01c8055006e00ec0c1825f05f21c8401286f5047a1bc412e872900ca15443888ba307321c14115817284bb0be439085650e3a091602880530072015401b803b0306097c01286f500e610ec0cb8714847b0be439085650e3a009437a8245047a1ca40398241887213ca11ec2f90e42009437a8551149901ce384818b00e601d40e2418b85f21c8401286f503161c942b2871d081a1c04120885283170be439080250dea09d414587010d4e1c720c1c18305f21c84012823d0de9060e17c8721004a23c437a41098abe0f5c4a984a7021105ce38883cd0b8d03f61e6870c81e3089423f83548163009437a806180c20cfa012c0250e420d5c01282e30e4101be1388a94804b01bc3888a4f004a1c94037871104d21c3402880530072015401b803b04be159438e80650e52111c03980750e0210340e2870880df1c341f7806f0e0a0144029803900aa00dc01d826904be009439285650e3a05ec05886f110561c22058c0350186210c065406f804a1c942b2871d00de1c44058872901e2153c43b870081e3009439280b10e52154402880530072015401b803b04d2097c2b2871d088e286c321893f128e21f437c40b180de1c4402880530072015401b803b04d2097c01287250aca1c7422385371436190442489790e1901be01287250aca1c7402a805300a200ec01b803900ca03f43948597005201a45a58701049215f2012c05100a600e402a8037007609a412f80250e3a111c384806f01621384073871481631c74388870d051601cc0388075076e0f341fb406f8e12009438e828b00a2014c01c8055006e00ec134825f088e01c438280b10e2201bc27a870c816301cc03a80650e520714386406f85761c12012c0250e02136416a402582f60af4012820d0436083c37886f916da05ca012c27500de2d8c58d825704ba09f437e80250df20a2439480650ab2148c290859f06b9009648a8a2f10f204c4012406f84ea0144029803900aa00dc01d826904be01cc03785ef0bd6173442480b10872110438a88650e5203c446281350df2056c0c140f181e2221c37c40f18452231a058c5cd0b6a0144029803900aa00dc01d826904be01cc037807113fa062c09a815102b61be4114883303e2023c04280b101e109a601c803b00a2014c02a803704d2165c13984df0e4109ce01c803b00a2014c02a803704d2165c16f813504e60c14229871d0aca1384392430580e601d44fe85cd0c861384392856509821c72139c03900aa00ec029803700a209a42cb820d11c210e4235871d09c21c9438684f100e6149c2a885670e521a34388426985be04d4134870504e61c8423283050e3a117c18688e113f90c3603980750b9a190c260430584e60b9c390427389ba24ec392426984d2119c1ec843484d309a423382df05ea266c5c2871b04e61c8435881e9070d09ce134871d061a0b7c09a807300ea117418285cd0c86131c29e854b0a9209cc392430580e601bc4fe8187041a085c10e81510df21c0451d820284d309a4390846713ba0f84265899a84d309a41ab42738e0209cc38842d5807200ec028805300aa00dc16a42758a8e14bc13a42df85f21c8420383dd03e207cc1068239047e095c38086f116c60c142f88725132a0b7c1ba871c87bb0be43908407010a022c37883dd060a102c11c8a4f09e60aec237870488171c9416f871d06ea192c2c686430b6a01bc0388701043602c45b18257122a1be404c8708860b0be439084070aca00a4205871d0dfa1c041ba821b0c96163458d830504fe245437c4407880e1c74145872508161c04206c5390a9e09d2205c27115f5101e2b2846b106220e439287110a8e1c021eec2f90e420f741ba871d0aca0b7c39243dd81161bc404282f90e4200e402a803b00a600dc028806f00e2190c2da80b90166083410a821b011e07b437c870110be09c4167872514ba0b521bac07300ea130a1abc4dd0e490c1612b827116c61c0217cc4dd0e4a0b8e26f893b0e290b7e02a805300a200ec01b803905ce0b56270859685771c441ca870881e3022c3784017802e22d407842a38dca1a942bf429f8a42147c151864c8517150c29582758e520194388424f91ee)) (q (ReplayFast.packedGroup 6 0x214045833906d21cf410f811f04be186c2d585bb0cb202e4405819b08ba002a03dc4df0fc61e643dd888f056e1cf403d821f05a90ade27182bb00c2115427440e189be1eec3f1801b0f321e1434c82b309c617bc30f86270c8628340af833901c2193c2d2825f0e7a01843ab84551245097e009821f023e0744164825f0595057e3f1869907e60fe41da8111023e045c39e81d1098e113c412845481c3137c3c282b30c3e283432186270bc61eec3f1801b0f321a6427180e10672057c25f8439100211540298aab00f5057e25d81d109d20a0c06682c1049903861f983f909860ed408b81d08037137c3cc834f069a0e2430b88d7132a189c00d84c307f21eac5528111023e209439e400d8a1e137c3c287bb00e61a6415984e306660cc4197800d0d0e198c2b580d715ea1e6456582e30ffe096404d806a801b0acc19783310666137c3c287bb0d321f8c29885110cd619a42f0819b020e06740cf83ad05da02a4070811902be026c0b985af001a169a070c3b901c21f545d782b685db1eec34c873d052e0454190409b823206740cf8057013605ca171c4df0f0a1e6429a85170cd2178434c82b3056e09de1d6810680e7137c2718073109a27644c681d280e7137c28582710f3209dc2828527162e245c15984e300e609f436b8acb03a615542f987d50fc61eec3ff82bb05aa189c17187ab017a047c39e806111a2089c44242e385e20d2c1b083f9023e1cf416fc08b070d0b5627188d7111e0064274808f1002285422a40738566137c28582710f32095c2828527122e1e1434c80730fd2145c15b8669075a0b4e2f0810680e7137c28582710f32095c2828527122e15542f987e300be1ffc15d82d300c201ec112816500e50b4e271875708aa141a15dc21f043a1cf40308756856f1e143cc8acb049a170428b42b38566137c49d87c8856713743e842a386760bba14dc49308450a5e39e839f0f750a4e3ed87c1079a1f3a148c7c10d4a1d0c35b8115071d01de03b8b5685171e6428a87d4850f1f8c2b287e683c31d440f087530eb21cb44a8874e84eb1d5c270875e84e71fbc01c8b1111422eda0f0c75b0a561d7a012c0250545000e001802503c104560018025022900560018025002906860018025034109be0128003111909a60018025052d096e012825a84bf000c40d40d1800600940684139804a04e212ec00315f9033e00180ce848b009400182fe83a3000c01281d08193000c01280c8847b009400182868457009417641ab800627e20d2c003004a0a420c5c00306c5061e012800313d9060e001858282e7000c2bd416b800600944064057804a000c02b403d804a00f20afc0250b3105260128580823300942ca41078006009447e40e5804a057a06ac79704de1e4a058c4750d22106a02ac2610535007e08380d4803b007c00e8141077e01540588a391272263435781eb068e0e1a039c20700e6080a058c0550ad6007202ac01f028a29aa00fc1450a4e007400f8065027a050402a8529024e005c09880b101962c9447782bf0a5e2e4c3ca879b03561cca058c833145e205c44f40558a4e0f042b285e709e212d40f2848b0a1a261c5a6849e803f007403285270282051441885e70a520f0427881e50a1a261c24f83450205007609880550552007400f8aa901ca02c45d2401f80aa149c0a0801e81fb001c3df86730fb1039e2f287a881cb0aa455487ef016311ac473401d80aa0aa42128527028204c40a2813d003e2aa45028035018601d400e82be80eb20cc51780738566029202ac5271576272c29f40219536080a00fc3c70a120794278401d95ee151c573401b88b6244a001c0030dca137c36c84dd12761ba2001c0030b4a1b3400e80210da205ac1c9400380361b1402a86dd00060b4c364401b8b66000c36486cd00aa1b7403986bd003e1b5400d8ba10d69006e00d801d023e08441cc80b6803f01cc2e580550dba000c364801f00362e84418888b0da61b8435c893501ce114c36c407380aa1b7400182b70d91000e36680550dba007c00d80fd00060e541ce86d50d6a288403a86670d8a1ae40ec80730b9624d40c3820f026a234435e40738d9a04643768149109203f408c86ed0d9a000c1ce86b5072a1b5451086c50a721442001c6cd02321bb407e831500aa1b7400e802100e61ad433386b908be000c36a83d3141e0a4a001c0fd00aa1b7403986b50cce1ae422f801f0036007451086c5000611944338821041a039435e4003816203f408c86ed00e61ad451086c50a721b3400e86210006092403586d080e7046437686cd00e605261ed86d080eb03f422f80750d7101ce36680fd062a007401083910c2e173c302814900e61b520a4c0fd00aa1b7400f801b149e1b1443486b90436117c49a411981fa0c54366801d0042019436886d502d60e541c586170c0a01ce149845100e61b6207ec0550dba1b8407e89670dd903f636680550dba1b8441886d5072a1594374801d00420f4c08c8390816302c436c407580aa21a436e407380aa1b7400d802105ce1b8422f83690d72180c18c40558d9a007401086d100e6015437680fd02d601941c986d511ae189c03a85270aa2156437486e1076e24cc22386c911161ae203ac0fd00aa1bb403980750db210ec21f817280eb1b4400e802101fa05ac1c9861b015a0154376807300ea) (q (ReplayFast.packedGroup 6 0x12a4253864d039501260a6849511a227d43f780b905d60122031c2b1018101263a287b30f862c4418d403d8a4e137426f800d0fce138c01e822506aa11e40d3870b02d2066201ec4e3001a137426f87e70296139401f87b305661ddc01e80610e8a012403882f7009e018c04687a103e627bc12b87c30f1a034c59e827f0bae0ebc501404989ba137c3f384e30fea1c2c03182f7131e26043f78099106e13f4395403d809201340a5852700c60184385803308f21a440ee89f5028606440bc84d28007003426e803f0f66137c3f3803d01520bdc03187a100c21d141d3821f09d2194432788130b4a1f0c00684dd00c61e843a2821f007e00cc26f87e70296034c042808d00be013c095800315ba08940b2818e8007003426e803f0f661d141d386a905661ddc4e08099075e28b417e80830306000a069c14b166a27bc3bb89090f1902a600684dd09be1f9c01e80710fea263c3f7803f0f66034c0a58981106e18ec40e85ab0cae13a4106890509ba1ecc3f7872b011e0c0c3a28959134a202c3bb88bb055901c623c824a807b003426e84df0fce01c401e80a10152125411740a989ba137c05c87e68123124c1dd8090814302343488421029a0efc027809186ee0d2a01ec38300e2024400684dd09be1f9c17b82eb097200fc01a875f07de1ecc15980a90e8a2c2c01582210cae193c32d85cf0c0a16942c689f713be0ce41a6836d0c16183c05089ef15421e343d0803d092a27d458887ee807b1aa402787c301ae004c01e805705020632054c4dd09be1f9c4e684dd0ebe23444f781f315421ddc485878d04ae1e844bd827f0c9e196c409858d120e29bc1634091801a137401f80db0f6501c600684dd09be1f9c4e68091001a137401f87b300e2137426f87e705ee02a408e877711a21d141d38b0a8153195c0548995009e2eb40468aa0823b13743af821712f6036e1cd898081531fd432b8995175a12fc13681b881230acc1988333007e137426f800d0fce1aa45bf807105ee013c0d181b703e60214045805f133a1d14054812b16ae1ddc0a88091133e05cc2e2813a80e31374006803f0f66034c159833106661fd405480710eed034e1cd87c280e31374006875f042e0acc01f87b309be1f9c4bd8657132a12fc50881bb00e226043af87b30e8a00ac10b897b0cb216e432785a50d52004c04c826f133a036c05b40a989ba1fd43af87b30d5223443a283a7044225ec32b8995175a12fc0dd822303e22334042878d133a067c08a8980807f137426f800d0fce0bd405480d3007e044421c841508ee119c23f80710fde1d7c3a2803113020e7c585865707da265440e8777175a109c54b82fb0c3100fe06980a909ba137c00687e705ea1f740888439082a11dc233847f023a0e94045803e823b1d7c3f787f50cae193c4ca881d10922eb45af842912e21ddc0a882cc82230bd412540f782961d7a069c0a909ba137c00687e709c6034c17a805f028a00fe0f9803f070d034e293808d0d22069c3858a7300be0e0414f82a5028a27243268ac5000902e64e684208153137426f800d0fce0bd421080a189ba137c4e687e681370544040cb5700bd003649d800c80df0cbc0cd809a801b0acc26f84e30d3200341d983c5078e0ef435781a30faa1eec4ec87ff00de1e642a680d301721f8c040861f0c4e0ec4522812307aa0fcc06287ab022204740c5882507fa1d5c22a880504c61dbc0ab84e90dae2052040c4df01721f8c069800d077a1f5403787990a9a1ffc4ec87bb078a1abc1d984e3111e02042f08625148a048c3d58111104a0ff422a880509d1020626f87bb001a0ef43ff82b313b2235c1c6838905d20d3c2ec80d301521f540378799078e068c1d983b1018a02041318785141a0cbc07b86990192165c08c85b10142084c0ae899681a7137c00683bd0faa01bc3cc854d0ffe0acc4ec87bb078a1abc1d9873d01a6087c02186270c4a188c3b785e1109206b442387e904a221843c241ad85aa1f8a037c00d077a137c3ff82b313b21eec3ea83c7078a1abc27186630fc615240e9873d00de1fa426481ac80df1cf43ea854909c6155c41681b1036a1a5c037820d046a1dbc22a8857124d074e00683c50d5e1bea0d6c0630eae1154486415f8a92255c1d085868173137c00683bd078e0ecc42387e90786198c05c40d381a61f5205cc4df0faa14cc15980b90a2219a4070c5e10762031413140d38e7a1b2c4a540b98566137c3cc86990f0a01ce28b82d30cd1003626f84e3001a0f2c42689d903a61afc2b5801b8aaa0ffa006c4df0f760acc00682670a12149c00d856f129a1bec3ff87e90e7a01cc38b876e80e70a64467401b801a01cc159801b04ce233c129898701a501ee1a3849e8037099c284852709be1eec24c84970d0e154c252856b099e1344471808d0fd21ffc1f389ef00361cf4145876f044a213c0d6835f06b60bec3f0845701d9006e26f8aab07fa213c2198457153d003626f84e3001a074c4a687990036149c2a589cb0fc5006e271800d03a6253403982b3003614244e58b1d0ada095c19b8347068a0cc416f84df0fc61e643c286990e7a0a5c10f81030faa01ec30f85ef023e283416382cb0506074200dc4df09c600340e9894d0f321e143dd80730d320acc27f85550aa61f543ff87e3003601ec2f7861f0c4e190c0708a0d02be) (ReplayFast.packedGroup 6 0x17441c4824d07ea0ba41d680d901a1014e001800d002200f43cf87c100a6013400187c1001a1d0c055c0030156209c3ed85150eea089456b83c70a1502ae343805f027a256a029c0110f3e143c21c88011472014c3ba8af3009a06bc3a1404d81162aaa01ec00d0006004401e84550cc61fca01ec011070a198c4004011802200a4000843911e612d42b283d109e621444628017047e2444026803d056a001a026c75108a61efa01ec03d0fb217ec1cc81c8807b114c13585150e91004621c88f3096a13e414387bb07a213cc42888c50fd208fc15a828b0edd003621c800d002229ac428803c8087149c021403d89c200f43b78a6b048208e411f873d009a08cc591809f00ca010e3638042813f2c8c11984e10f321dbc3f484b10bb219ac4268af0809b1384535824104721e641068757007a1dbc02487e111de056c0938a050fd20aa45c4404989c208fc39e82390f321dbc0ff88310faa151c3dd80438faa1e6402187c8807b0df45354011887200f4024804d007a10e4001875d00221ec422687ed0103017c0b789be807b10e401e809d0222020204ec08b0476052c0f8408180060134006803d139a0202044c1f903f6054c0ab809d013e0092040c7b10eba11343f6845f0fe6070421c8b7d009e00d4045877513ea27bc0f8878b041a08dc3cf893101de09fc07480810111026e0a88b5681131a944df87cf13aa0a4c0a88895030d02060e0804f011219d402f810d06b205b201ec003009a10e401e875d00221ec422f844d0fe61fb40e08b7d009e02344e681f11542091a01ec439022201340018743087200cc040803d00bd0206001804d0f62052c3ba84390fda064c222820d046a1fcc3cf8081013627bc3c5827f0f8202a618188908137023416e408185ee0a6a026c197087204440268065002e10e443584f3041a13b429388c5029e0b6c05480810e9a1d24144809b112d020621c84f3029e0b6c4628065002e19dc435820d09da149c22f834301021dca054c7670f220a24040c05f06f604ca026c43909e613b4293800d00220134462823f047215dc04080a9015624dc3d240ab88be1d3439687530e920edc02187508153149c3a087cd0f3a1dcc46580430f7d02063d4875508be1f62026c011009a0bdc21c84ed0a4e15cc43288c509e608fc04082e7002e05dc058808d13de00044eb868f0dde19ac2ec88d715fe037438382b88123146c4a18888809b10e4125401188720442006c43900061fe400887ef009a02443af844d001902463f78197009900fe2768571007d020e0258b90809b1f9c21d8441160622d43af401180061fe4008843910d22314279822d047e08e45818831007d004600180110ff100fe43286c2807b059c4df401188720b9c3fa88690ebe117c006c1110f65000e26e800d007e1ecc001846108921d7c1c287ee80070acc00684dd00061f740268745007a1ddc01f87b30742004410c84e90c9e1694493898080e30d3c1a6831c809b1374006803d0eee137c3f3808b009a083410b80f703e1013600684dd0116137c3f3804d055a08dc020404d801a137401f87b300061f741d0801109d2193c2d28849056600f43bb84df0fce138c28d8a8f00e2003426e80030fea25d400684dd00061f74159803f0f660e8400884e90c9e19642e885a50cae2654354815f06ca0ee43e1824514a100f6008800d09ba00fc3d980030fba0e8426f87e7056600f43d0804d0fea020c0458b350ebe087405540838f421f741d087451282087c27486590ba200241d480bc809b003426e82b3007e000c008803d0f421ecc3ee83a109be1f9c025875f043a13a432785a5009a01c63d987dd07421f0c4ba8acf14a2128c17d8430809b003426e803f0f66000c3ee83a100220acc01e87a109c6137c3f3804b0ebe0874274864f10922a3c46f8510809711e4024c22506a900f626e84df0fce088c4e78049007a0102024c823152d00f626e808b010a1f743d98337007a268402488bb059a023c4ce816500bd012626e87f509be1f9c271808b057a07dc547804910122562024c4dd01161d1404287b307421aa426f875f133a0e9401586570c9e2654302884913c6191c2c788630bf203e40d28268807b013426e808b0e8a137c3f380850446273c348869b11aa04d4092875e8023000c26e84df001a1f9c271852714e62a3429f801104460b344e786910092022c0ed80ff0836118c0ba8145007a2a4a024c223008328a402f40118006138c006853f14e6137426f87e70022017c0a28aa1009600f6026869a8023137400687770006138c29f8a8d14e600fc3d984df0fce022c04687450d222354020875f0fde16244c04003801a137401f84df0fce138c00184e7007a0124038838305ee1ddc3af87b30f860044550826d026a105c37d87450056162404c87ef125205444df401180221c2c2598109061e2794251843080ef0efc1c08727017101c626e800d007a00fc26f87e709c6260402f80b904960514038849308c602843f789ef15422cc2038c527034e1c2c03882af053e0a94255807680e31234125404980061394293800d09ba00fc3d984e30092069c385822311760b34150808f02a2070c170812102e2260414a87ee8093003426e8003007a1d7c272803f09be1f9c02480710446273c02782f7012101c627184dd001a000c293801107ca)))) (q (q (ReplayFast.packedGroup 6 0x186c05683c703461a9410a8080808b000c01c80250f9e1e2c02d8743136e007c1d983bd0fb60a4c00c88d70c4e19ac022820304461e7c08f886107ea1fec4238aba803f00944db801f008a082c10180a50c3a017c09981e903ca05041c3850b01e6282a022c89f007e26dc0228024803f041400f820a80b7000c01c8743004a00fc04780990eea26dc022c2071276017c09981e903ca05041e38b210a1601ec1c34025807200fc0018a6b08d201143a1840300be0514012805503e22a8402d8246804b000c3e087cf14d6017c095803f08ce1ec4234875d005602141998331004a1dd402dc9b716ad00960018215013202d42ea85b302ae16944958013075e166c0124045800600e401f8a6b08c61fcc23487f901160114020820d046e1d743cf877500be0514498805504ca1e2c03e85ef0bb223945ab405585ee0e1c024c349017101060458040808b022c1138040807300fc006846508de11c4235803909e2149c0228b030092022c065805b014626dc16c8203106a09f400b8b990a261384336875700ba1e62024c4f10682012452780d280930d0427880d3068221dc024826103de094c02a88c88093005c5918001009213843a287b3150e0e7446c40498e7a1d5c3b787ab14ee02ea022c03909e2149c01f847108ca11bc01a846b00d2159c0618341006a01a40618029000224940224039807e11ac238846f08ca08342758239045208fc01c802900020b5c0018049008a039c1548079000a03d403980890fb21e741d180c48113039c00680890eaa1e5c3e380bf0d2a1ee446e8bb1065e0cc40ab839d167a175c0b583af0b86096c12640898a9e1e5434480d50f26249c04c86130c3617840568a0d03360206516826e80e71cec399854f000d0116024800d008a1cec33e873316b2001c39c872d0e6a1cdc1ca836912260f342c281d9065e0cc40ce864b00e60ee42c6811704ba05aa022c0450fb21efc064879d0f5e0e5459e4045808a1e943d387ab0e9e1e443d48927010226a2022c00d007a01143dc87b70f261d4428c83a903bd0126057876c808b0e7404c80450f2e1e5448980810031011648485db132a244c4918754807b1dbc01e87ba807308fc1148239007e11ac2378465160600e4270873d0ede1e643d58b23073a00f40328017109a262201ec7d506d200f201cc03f08de1ecc11c87a104521ddc11f874508d6010c2328b0316460e740758065002e00e44c440438a520194554403f808a022406884ed09e62314434820d0472240c11f803f0a4e2c8c069804909c2027c39e876f00ca010a024cb230fce1d143bb87a10ebe0124032801700720b92024c7450eee02643d087d1001a1f744ba89410732249c0e386130c360d8431785bb015a0cb415381fd05d605fc208403f847e08e44628049007d034e59180d300ca005c04f87b30e8a1ddc01c88590f41027e270809f0e79034e5818b230a4e03ac270873d00861dba068c0450222053c173808900be26fc125813105ee0e0c25081f2819f0a2c39e40c58aca0312064c5fb0f7d0226022805f0112208419440c58a9e03f401d40c18e661e543418792817f24943ec87a917561cec3cb875500560dc2057c76f0eca1dcc3978749114e14643b34089808a12d42b2800d07a213b4279801713ae149c2b4820d10a200a411f800104921bac347866b0ce217642c688dd0462022454e876481130a3c0fc867d0e661ce439681570d56076412c80cf038902064ca8616808b02fc001805f0102011435781f3070204cc0b3816f126225345d78088808b020402280030f821f3c02f80bf001a0f14060815102ce05bc3ae80e30eea1e2c1c3808b0e86026410a81fd0bae176c2ee85d90b86173c2d585ef124e1f6c2b58baf0fe61e7c49881d9126a09fc12b82c3015e09341d7892a8183017c0998081808a017c05f813d026205044df83c7070e022c04681eb0062013c36f83450659011602f80bf12760e0c1bf8985008a04c421989bf05e21abc58b84a5093d01161c180030f9e017c09580bf0d4a298c0f9804503e21e7c12b86af0f16083419b82f1010226fc3ba815104fe265c2eb85c303360ccc064824c817f000c3528a6b017e1e7c02f824b070605145ae87cf05ea0bdc0f989ef041a02044df82570f161dd40a8827f132e175c2e185e1049a0ebc13b40bf94d6017c1258383028a0bdc55040898fb61dd43e087fb0cc61bec3f987430d6e14dc04c838e802327a429387750ff6142c48b82710dd61e7c579866b041e176446b83df125e0222006c01112760032002c3e9000a2afc291407387f60fe201ec7d50f32153c08f89d9038d00460068003002200f43fd88470fe620041c2845480a7000c3e0874301321e7c10887db05262aec35b811f124e071c30d834d0b7602b411e81e2805f022c11d802f10da02fa01ec003001a004402983bd052600f42878af50fb60f1c3e783b30f3e1f0435280730f16233c131827d018a16b44554053801a000c008805308aa1fcc3f2875d08b21ec405e86af08821fb421c850b09321a1c04681f3109e129421940bd878a125c1788b1880a7000c0068011007a014c12b82670d5e09e43c58337078a018405e80c1089e0bc41b9810309fe0d2a060c56b001902f600187430f3e0a1428787c10d4a1f6c57a82930d6e047c45583790cd619a433788d70b86) (q (ReplayFast.packedGroup 6 0x2cc009808f03a2215425f81510c8624fc32a404b80061fb4352800d132a20740de86ff0caa046409785c902c5012600187ed0d4a003431386290b6a24fc0de80b30caa04bc08a404780061d0c00e87db00421f3c00687b10db60da432f804586d219e200ec03f002a008c53583bd127215544c680470d5e09e400e403f8042000c3e780110fda00343fd803f0c7e1f0201fc003004629ac01f80470f3e0fbc00887ed0ff6008400a87e50f9e1a9400687b1005e1d0c3e083db07d619ac336866f127e19ec174834f132a12fc0de84bd03ae0ce4043860b0c1a17f402b81490612031c089828d012e16a201fc00300221fb43fd8021002a05ec01187e514d61f3c352800d0fb60f3c288866b0cd219b4318893f0bc22654459867b06ce0d3c01f879f15d61bfc48981bd025e06840538411026a04e40718a0d0f1500fe00a802314d609c40268023000600443f687fb0fca00843e787db079e1444335893f0cf60ba41a788b30cda06f40978290804312e40118a6b000600843fd8a390a6e011c3ed4021804629ac29389e9002a000c010879f046a011c460802783ea0d42010c02314d6149c25c856d13d2005415e8abb077a2c7400ec34500c2040a00ac02314d6000c008875d00be0124025879f007e211c3f980150a4e007455d89e90a122c741a2802707c6234458389c9146e193420440158006008c535803f108e1fcc025879f0f821d743f280110fda005401087b10cba24fc32189a8802b000c025879f0eba008c535803f108e1fcc0ec80490f82017c09587e50f9e00443f686a5001a1abc49c87db0526009c25f83fd0c861d0c35b830700290086178800300961e7c3ae802314d600fc42387f303b2004424487ed001a00841a284bf0c8624fc21382fb06490086001875d004629ac01f88470fe60124025879f004e0bc40ec805f00221fb4006850b131a0d2c12b87db06c20dbc26286430c9624fc2c684290d2605443a18227004100fe001804b0f3e1f043ae87cf001a1fec01f800300961e7c3fd802314d60114133878b050a1abc00887ed0ad602f457a8a7a808b000c3fd804b0f3e008c53580490f82017c095875d0fca1f3c00887ed001a1424293824f095e1fcc2b587db008a0ccc19882908097008c535804900061f0402f812b0eba1f943e780110fda1a94006866304e21bec02387f30e861adc14988c1129a149c3fd8129064225f40ac8097012608aa024c06d00bd011e1de8bae808b0ff45208775041a056c048403f8fe628e42574039804629ac2b580030ff600443f68b17122e02f43c5828514f5009e0018775004629ac00887ed001a251c31e893f015a190c5b98b2f0a4e2e6c3c540238006004401380230eea00e43d887ed001a017c3e08303007e1d7404e87430936026404d8a3e807f1fb43e0830300be05143ba8589085a1d0c31e808b008202b40f98055046e099458f403980061fb400682f5027e1f041c3875d0116056c3a18215013203ec32a4023804e000c49d87f900221fb401189d5139a234401c838701721adc00182930f821d0c3ed800d011a1a443f98713107e25f43d882fb01e200c4524403991a21d0c3fc89d50fb61f3c3f682f505ee1ec436d8a970f3e14fc08f86f70f81008e4e680271276000c00887ed001a234401182f501e21d740188111070e017c05c84770fe600e454a879f0e162dcc321893f013610a201cc1e711fe18641a289a7062626d42028067146d008e468893b00462b74025825700061fcc3d887430ff21f3c00887ed001a1f0424d8303107e20dc07683cb075218d45478b290cc21c2c27d40238006009c008875d0046107c24680a1070d008e00187b111a21d0c17580230f81009e49d837f139a01dc077804907910096015815b042a00340c485cb1052251a004c36b0c8a0022011c00300221fb40068303073a181a00fc101118206c41e3401b827a011a008c03f0072009449d801b003e000c045805f00c226141e38387002211b417888a5009d00463ae87c10f620b4424788470ad6275c4018010803f022c11383fd11d61abc13c8061078a0e1c1788035091e15ac525401b8072000c3e0800300721d0c012803f00361adc24d83bd0ad62ebc23987f30f3e1d7410d81d9003e1dd412380230f1609fc48487cf0bb217bc335802704ae1abc13c82c506e6149c0814027800600e401281371272149c1f587fa8047099c01381ee803f000c01c803f0036126c239875d004a1adc1de8baf0f3e15ac3f9800d003e099c3e781371272149c25787fa8037016c01280390006006c1338045136e1f3c01185090a4e0e3c1558ba71159008e13383b3077a1f6c14980190046184a022c0250036000c01c87430eea01141d983c7077a1f3c3ed8293124e03843094045800600e43ba80250036099c02d874312761f9401f8b210fe601144a68baf0ff61f6c1498b44808b142429380030eea01143fd8af300d61f3a022c0030e861e7c10887f3001a24e43e787db0526249c08f86130c36071c31785bb015a0d341b480b7047a07f4029817f0bee029c208401b80b6000c01c8743004a24ec3c587cf008a1dd402e80730f3e2cf41e5829307b615ac3fd86bf003501ce460894d00e5017600187750f9e1e2c3a1805d070a1d72039c527065501761d98003077a0a4c3ed89270c2617841d880cd141a) (ReplayFast.packedGroup 6 0x17c4628481160621f4293803104522d0400680a500ce042c189820302a208041c1832706c226ba000c00b0032003c00c800b000e000c0098043000207dc002801100662e443968759124a1d343a7875b0ea2204405486270512005c032875307561d5200cc00b000e000c0098001000a00445818b4104ea222c00c84e10e7a1eac3cc821103ee00f4591806501520a2400b40198016000c0008275111600445a0801303ee00143a287a10f66084400c8065128a02a45914019800600140038b030016010c0fb80eb0f85004e003800103ee0014001800b0022293c11c801316062d0413a888b00321bcc425800a80332d045818a4f09c22be439e87d50f560e8c591830300a2235c31389d90d8e27c200ac7ab12d21f22009c00b0472293c003800103ee00140018011124200cc5c8875f0eaa1d6c3a787590e5a1d4418189a51626185a003c0010006002c00386a709b209d2003c001000a000c0058011000e11d433b81110066020c396875f0eb21d343a887550e9e151c08f839909ea1d4a003c1f7164609d44548991002e1b0c27080ce800307dc0028003001600440bd8001000e004c27086650f3224943cd867702b603043cb40138cca1e82003c0030016001c021852710e9001e005800102f607dc008800d000e1e7452787d910ee228c00b4007801a001c4a3863d015a056c002800300260054270873d042a07f404c8b228027003400389470c7a02b40ad80050006004c00ac745042a07f404c87c2802700340058007128e24fc3218001000a00440098733149e003c4e34013801a251c31e80ad042a16840ad81fd01f224fc3218a11097a12fc1a681cf00ae17140ad800d128e18f4056821503fa02642078013004a003c3d24013825a04ea003c00b000200140018011001a1fbc3cd87eb0e7e2d042708a4f001e1f5c3d6836900560e8c48986430bbe235c18e831f00e20ba415185f70bfa182418589270669000600280030016004400682bd0002010c00380130fde1fac39f89230c82192442485d1002a221c00b40158fd601943e5800f0fae257c3d64013801a0044001800100160af40218007000a07dc4a3863b0b56003c42e858a801f11ec0884007960621745a04001800a07dc3678003001600440068001000e28145a0815b03ee1b3c15e817b001e18f405681fd16460afc04c8b94801f251c5a040079682056c48e80168003002c23a8677029e02c4249808d000e05540004007939a27ba000c00b002e0a2415e82a9002207dc00286cf000221cc2ec866b006d0016001800b00220034002823f008100160458807047e179c0028b030ae219945b680350185001611f84f30bce149c04584b9091629040f886b3026a06cc0988005070e0efc003855d0e3220d45c084e10fc21e643b78aa5030a1d5a003c4b90a4e005c121857705b2098454c84e10539001611f84f305e20c8c4764003801e00440058003000a001c35d855100521852007c0690015000e0058003000f159c2f382d68007002c00b856512760044006800313ae004c0348ac30a2219ac31885d9127e00a444580010ba6247c2138429069e0ba400787d9000e1efc3ce803b166e1d6c08f853b073208a410d817d03020162007c1510002005c00a8a9f049224945b3857d001e2d3c43780e50e9100565a3889f145d004e00580130ad220b42b485ff003d004e00589d7002e159449d8011001a2b0c288866b127e2acc00980150052000400689d70a2219ac49f80130cda26541b386690bc2235c318866f12d6003c25f8913097a0ccc1988a0d0dfe04640e881070f4a067c0b980cd07e201bc03f859c802b001c3d783a31509004e56d87b8800b019435d85510aca00142bc810e8017000c0118a6b002a002c3f988470cc61fec3cf8013017a1abc026874301561f02009c003004629ac00587f3108e198c3cf89cb0a4e004c28084ff0071004e00a804d001a000c3e7802314d6002c3f988470ff615ac3ed83cf1396149c00887ed0f620c04331879f002a1d0c36d80190eea004c2f44019844a051c0f783c7011a1a1c2854013927e1764001879f023e1fec1e786a5001a1dd4579851b042205843378671012a17442c6816b067a046c16382c903520522005c015004629ac00187cf007e00743ed800b13d226643cf80130e8600641d983c70a02051c3ba85bd0f810066001802314d600fc00589990f3e00743ed80130e86047c01084b9002a1f3c2858b17122e095c00d87b105e20d2c3e082930d6e0c5c1b0836f044a018c1fc82050c4e023c46b80188037002c0118a6b0a16000c0098743007e26643cf801d0fb6008425c80150f9e00443f6800d062a0e8c2438033008a189c314893f132a10a44878151039a06440f281948027000c00e801500221fb400687c1052600bc3d8880312fd002e00e803f002a008c535800b046a25342ab80268017000c00e87db0042005400887ed00161f0401789610f61002e001879f008e0074010801500461f943e78011062a000c3a1879f0fb612e40bd87c105261adc02987750016006c02f400b80061fb4006830702f60214024802d0b22002c08d86270c52235c0de801300ad002e016859100060cbc006800b00961bfc30b8643002624fc02b81bf0ca9012600187ed065e0ccc3ba800d060e047c0bd86a50092046c02585b70c2e))) (q (ReplayFast.packedGroup 4 0x18fc3e4400996062d0400a83ef09c21b1c3d5887700121e6200acb030a86138400a80168033138439e8b410032005c55687d507462c8c29683d311b623e442d40198452156427840138002004c0088005000e00cc0058b910e921d9c3b8872f001a1dac3b48303073a03b400b815500ca1dcc415876c8027002c02f8007000a000c008800d1316004c1148145145207b4046838309e2108450e852711fe0d1400d8019127a0b64167801713ae054443c81e10a222a0c40c80a5135a2bac336866f01ea1a743d687d703aa26542e880df0355006613d85770556006200dc00b045213c4293808d0022001c1888005000600340328a4f002e104c13d81e11466054400c827d161e144c1af866d079626545418923170d006612a887880270d4c005400f8fde1ecc3e1897510b5001e005800f00be002c0008003000e1ddc0028013041228ba009c003001600040038777118a1204581887d0a4e1f9c503875f00221fbc0028745001a0544098891504ae1f445918129002e01942ae89410f42086c0ec84d6800f002c000800500060034270800f0ede1cf4445887d118a09d4293848116062c8c02f87c9000e20cc43c813104fa245412b82cf0f322a9410d84af058a005c2f680650cc21b1c27d40078022002c00280030002003c270876f1116) (q (ReplayFast.packedGroup 2 0x4003801316d6002400a87b30e8a1f741d1822916822c8c0078a8710b60544461400f8f661d143ee83a3001e054403a40158026000c004800700022dac008800b001a01945278aad002e010c13940098006004c0008b6b001600445a08007000a0034270873d0f56006400487d500ca293c00b8b230086) (ReplayFast.packedGroup 0 0x1a00440058003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1529858 : (runProg 6 (evenMask 217) (s1529858,get4 s1529858 0) p1529858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h90 h105 h106 h108 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1529858 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1356,Z2476,Z3652⟩,⟨(R u1 Z379 1),Z1536,Z2690,Z3906⟩,⟨(R u71 Z720 71),Z1752,Z3200,Z3989⟩,⟨Z957,(R u106 (R u105 Z2150 105) 106),Z3320,(R Z4081 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1395,(R (R Z2592 u113 113) u122 122),Z3739⟩,⟨Z495,Z1567,(R Z2803 u117 117),Z3931⟩,⟨Z775,Z1837,(R (R Z3259 u123 123) u125 125),Z4009⟩,⟨(R u21 (R Z1025 u5 5) 21),Z2240,Z3384,Z4100⟩⟩,⟨⟨(R u70 Z272 70),Z1419,Z2651,Z3826⟩,⟨(R Z578 u108 108),Z1598,(R (R Z2882 u54 54) u55 55),Z3951⟩,⟨(R u90 Z876 90),(R u70 Z1944 70),Z3277,Z4028⟩,⟨(R u7 Z1127 7),Z2369,Z3465,(R Z4129 u107 107)⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1508 90),Z2667,Z3874⟩,⟨(R u6 Z653 6),Z1638,(R u58 (R u57 Z2951 57) 58),Z3971⟩,⟨Z916,Z2011,Z3299,Z4047⟩,⟨Z1212,Z2401,Z3591,Z4147⟩⟩⟩,⟨⟨⟨Z35,(R Z1373 u123 123),Z2485,Z3661⟩,⟨(R u106 Z460 106),Z1541,Z2695,Z3913⟩,⟨(R u71 Z727 71),Z1768,(R (R Z3207 u122 122) u125 125),(R Z3995 u107 107)⟩,⟨Z975,(R (R Z2191 u41 41) u59 59),Z3335,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1405 90),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3761⟩,⟨Z527,Z1572,Z2841,Z3935⟩,⟨Z789,(R Z1849 u108 108),Z3265,Z4013⟩,⟨(R u6 Z1071 6),(R u37 Z2278 37),Z3403,Z4105⟩⟩,⟨⟨(R u70 Z277 70),Z1428,Z2655,Z3831⟩,⟨Z590,Z1612,Z2886,Z3955⟩,⟨Z884,(R u70 Z1951 70),Z3281,Z4033⟩,⟨(R u71 Z1155 71),(R Z2379 u109 109),Z3498,(R Z4133 u109 109)⟩⟩,⟨⟨(R u71 Z313 71),Z1516,Z2677,Z3882⟩,⟨(R u70 Z673 70),(R u37 (R u1 Z1653 1) 37),(R Z3077 u59 59),Z3975⟩,⟨Z929,Z2028,Z3303,(R Z4067 u107 107)⟩,⟨(R u90 Z1309 90),(R (R Z2430 u107 107) u109 109),Z3613,Z4152⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1381,(R (R Z2564 u49 49) u54 54),Z3716⟩,⟨Z477,Z1549,Z2790,(R Z3920 u107 107)⟩,⟨Z739,(R (R Z1796 u97 97) u107 107),(R (R (R Z3232 u55 55) u59 59) u61 61),Z3999⟩,⟨Z1000,(R Z2195 u59 59),Z3351,Z4090⟩⟩,⟨⟨Z188,Z1410,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z548,Z1578,(R Z2854 u117 117),Z3941⟩,⟨(R u65 Z821 65),(R u53 (R u37 Z1866 37) 53),Z3269,Z4018⟩,⟨(R u70 Z1099 70),(R (R Z2299 u41 41) u61 61),Z3422,Z4110⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1477 u89 89) u125 125),Z2659,Z3859⟩,⟨(R Z602 u5 5),Z1620,Z2899,(R Z3961 u109 109)⟩,⟨Z898,(R u7 Z1976 7),Z3291,(R Z4038 u107 107)⟩,⟨Z1172,Z2386,Z3515,(R Z4138 u109 109)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u90 Z1520 90),Z2682,Z3886⟩,⟨(R u70 Z679 70),(R u106 Z1730 106),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3979⟩,⟨Z942,Z2042,Z3307,Z4071⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2446,Z3617,Z4157⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1385,Z2586,Z3722⟩,⟨Z484,Z1561,Z2794,Z3925⟩,⟨Z751,Z1821,(R (R Z3236 u55 55) u59 59),Z4003⟩,⟨(R u21 Z1009 21),Z2230,Z3375,Z4095⟩⟩,⟨⟨(R u6 Z256 6),(R u90 Z1414 90),Z2647,Z3789⟩,⟨Z553,Z1585,Z2859,Z3945⟩,⟨(R Z866 u26 26),(R u37 (R u6 Z1909 6) 37),Z3273,(R Z4023 u109 109)⟩,⟨(R Z1105 u85 85),Z2333,Z3437,(R Z4124 u107 107)⟩⟩,⟨⟨(R u71 Z301 71),Z1483,Z2663,Z3863⟩,⟨(R u6 Z642 6),Z1626,Z2910,Z3965⟩,⟨Z905,(R u71 Z2002 71),Z3295,Z4042⟩,⟨Z1181,Z2393,Z3575,Z4143⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u90 Z1526 90),Z2686,Z3901⟩,⟨(R u7 Z703 7),(R Z1742 u97 97),Z3158,Z3985⟩,⟨Z950,Z2054,Z3315,Z4076⟩,⟨(R (R Z1344 u25 25) u59 59),Z2460,Z3633,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1370 u89 89) u123 123),(R Z2482 u108 108),Z3654⟩,⟨(R (R Z391 u25 25) u41 41),Z1537,Z2691,Z3910⟩,⟨(R u71 Z721 71),Z1754,Z3204,Z3990⟩,⟨Z972,(R u106 (R u105 Z2152 105) 106),Z3321,Z4082⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u90 Z1402 90),(R Z2593 u122 122),Z3758⟩,⟨Z506,Z1569,Z2837,Z3932⟩,⟨Z778,Z1841,(R (R Z3260 u123 123) u125 125),Z4010⟩,⟨Z1057,Z2241,Z3385,Z4101⟩⟩,⟨⟨(R u70 Z273 70),Z1420,Z2652,Z3828⟩,⟨(R Z579 u108 108),Z1608,(R (R Z2883 u54 54) u55 55),Z3952⟩,⟨Z878,(R u70 Z1946 70),Z3278,Z4029⟩,⟨(R u71 Z1142 71),Z2371,Z3467,(R Z4130 u107 107)⟩⟩,⟨⟨(R u71 Z310 71),(R u90 Z1512 90),Z2674,Z3875⟩,⟨(R u70 Z664 70),Z1639,Z3052,Z3972⟩,⟨Z919,Z2019,Z3300,Z4063⟩,⟨Z1213,Z2416,Z3593,Z4149⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1374 u89 89) u123 123),(R Z2486 u108 108),Z3689⟩,⟨(R u106 (R u90 Z463 90) 106),Z1543,Z2696,Z3914⟩,⟨(R u71 Z729 71),Z1772,(R (R Z3209 u122 122) u125 125),(R Z3996 u107 107)⟩,⟨Z976,(R Z2192 u41 41),Z3337,Z4087⟩⟩,⟨⟨Z161,Z1406,(R (R Z2618 u49 49) u59 59),Z3762⟩,⟨Z535,Z1573,Z2849,Z3936⟩,⟨Z792,(R Z1850 u108 108),Z3266,Z4014⟩,⟨(R u6 Z1074 6),Z2280,Z3405,Z4106⟩⟩,⟨⟨(R u70 Z278 70),(R u21 Z1430 21),Z2656,Z3832⟩,⟨Z593,Z1613,Z2887,Z3956⟩,⟨(R u90 Z886 90),(R Z1952 u101 101),Z3282,Z4034⟩,⟨(R u71 Z1156 71),Z2382,Z3508,(R Z4134 u109 109)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1517,Z2678,Z3883⟩,⟨(R u70 Z674 70),Z1693,Z3096,Z3976⟩,⟨Z933,Z2033,Z3304,(R Z4068 u109 109)⟩,⟨(R u90 Z1312 90),(R (R Z2431 u107 107) u109 109),Z3614,Z4154⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1382,Z2579,Z3718⟩,⟨Z478,Z1550,Z2791,(R Z3922 u109 109)⟩,⟨Z745,(R (R Z1798 u97 97) u107 107),(R (R (R Z3233 u55 55) u59 59) u61 61),Z4000⟩,⟨Z1001,(R (R Z2196 u41 41) u59 59),Z3353,(R Z4092 u107 107)⟩⟩,⟨⟨Z189,Z1411,(R (R Z2642 u113 113) u123 123),Z3784⟩,⟨Z549,Z1579,(R Z2855 u117 117),Z3942⟩,⟨(R (R (R Z840 u85 85) u89 89) u113 113),(R u53 (R u37 Z1869 37) 53),Z3270,Z4019⟩,⟨(R u70 Z1100 70),Z2329,Z3432,Z4111⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R Z1479 u85 85) u89 89) u125 125),Z2660,Z3860⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1622,Z2907,(R Z3962 u109 109)⟩,⟨Z900,(R u71 Z1991 71),Z3292,(R Z4039 u109 109)⟩,⟨Z1174,Z2388,Z3517,(R Z4139 u109 109)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1522,Z2683,Z3896⟩,⟨Z682,Z1731,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3980⟩,⟨Z945,Z2048,Z3308,Z4073⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2456,Z3619,Z4162⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1392,(R (R Z2588 u113 113) u122 122),Z3724⟩,⟨Z487,Z1563,Z2796,Z3926⟩,⟨Z752,Z1823,Z3247,Z4004⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2231,Z3376,Z4096⟩⟩,⟨⟨(R u6 Z257 6),(R u90 Z1415 90),Z2648,Z3791⟩,⟨Z565,Z1586,Z2878,Z3946⟩,⟨(R Z870 u26 26),(R u37 (R u6 Z1912 6) 37),Z3274,Z4024⟩,⟨(R u21 (R u7 Z1113 7) 21),(R u106 Z2366 106),Z3439,(R Z4125 u107 107)⟩⟩,⟨⟨(R u71 Z302 71),Z1484,Z2664,Z3864⟩,⟨(R u6 Z644 6),Z1629,Z2911,Z3966⟩,⟨Z907,(R u71 Z2003 71),Z3296,Z4044⟩,⟨Z1198,Z2394,Z3577,Z4144⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1531,Z2687,Z3902⟩,⟨(R u7 Z706 7),Z1746,(R (R Z3182 u54 54) u61 61),Z3986⟩,⟨Z951,Z2060,Z3317,Z4077⟩,⟨(R (R Z1345 u25 25) u59 59),Z2461,Z3641,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1371 u89 89) u123 123),(R Z2483 u108 108),Z3656⟩,⟨Z421,Z1538,Z2693,Z3911⟩,⟨(R u71 Z723 71),Z1760,(R (R Z3205 u122 122) u125 125),Z3991⟩,⟨Z973,(R u106 Z2161 106),Z3327,Z4083⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u90 Z1403 90),Z2594,Z3759⟩,⟨(R (R Z522 u73 73) u107 107),Z1570,Z2839,Z3933⟩,⟨Z786,(R Z1846 u108 108),(R Z3262 u123 123),Z4011⟩,⟨(R u21 (R u6 Z1060 6) 21),Z2242,Z3386,(R Z4103 u107 107)⟩⟩,⟨⟨(R u70 Z274 70),Z1421,Z2653,Z3829⟩,⟨Z580,Z1609,(R Z2884 u55 55),Z3953⟩,⟨(R u90 Z880 90),(R u70 Z1947 70),Z3279,Z4030⟩,⟨(R u71 Z1146 71),(R u106 Z2372 106),Z3488,(R Z4131 u107 107)⟩⟩,⟨⟨(R u71 Z311 71),(R u90 Z1513 90),Z2675,Z3880⟩,⟨(R u70 Z668 70),(R u1 Z1644 1),(R u58 Z3064 58),Z3973⟩,⟨Z926,Z2022,Z3301,Z4064⟩,⟨(R u90 Z1306 90),Z2418,Z3596,Z4150⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1375,(R Z2487 u108 108),Z3690⟩,⟨(R u106 (R u90 Z466 90) 106),Z1544,Z2698,Z3916⟩,⟨(R u71 Z730 71),Z1778,(R Z3210 u122 122),(R Z3997 u109 109)⟩,⟨Z977,(R (R Z2193 u41 41) u59 59),Z3339,Z4088⟩⟩,⟨⟨Z164,Z1407,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z544,Z1575,Z2850,Z3937⟩,⟨(R u21 (R u1 Z798 1) 21),(R Z1851 u108 108),Z3267,Z4015⟩,⟨(R u70 Z1095 70),(R u37 Z2285 37),Z3408,Z4107⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1451 u25 25) u61 61),Z2657,Z3854⟩,⟨Z596,Z1614,Z2891,(R Z3959 u107 107)⟩,⟨(R u90 Z889 90),(R u37 (R u7 Z1962 7) 37),Z3283,Z4035⟩,⟨Z1163,Z2383,Z3510,(R Z4136 u109 109)⟩⟩,⟨⟨Z315,(R u90 Z1518 90),Z2679,Z3884⟩,⟨(R u70 Z676 70),(R Z1715 u42 42),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3977⟩,⟨Z937,Z2035,Z3305,Z4069⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2434 u107 107) u109 109),Z3615,Z4155⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1383,Z2580,Z3719⟩,⟨Z480,Z1553,Z2792,Z3923⟩,⟨Z746,Z1799,(R (R Z3234 u59 59) u61 61),Z4001⟩,⟨Z1002,Z2228,Z3372,(R Z4093 u109 109)⟩⟩,⟨⟨Z190,(R u90 Z1412 90),(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z551,Z1581,(R Z2856 u117 117),Z3943⟩,⟨Z845,(R u37 (R Z1874 u5 5) 37),Z3271,Z4020⟩,⟨(R u70 Z1102 70),Z2331,Z3434,Z4112⟩⟩,⟨⟨(R u7 Z287 7),(R (R (R Z1480 u85 85) u89 89) u125 125),Z2661,Z3861⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1623,Z2908,Z3963⟩,⟨Z902,(R u71 Z1993 71),Z3293,Z4040⟩,⟨Z1176,Z2389,Z3572,Z4140⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1523,Z2684,Z3898⟩,⟨Z686,(R u106 Z1733 106),(R (R Z3103 u108 108) u123 123),Z3981⟩,⟨Z947,Z2049,Z3309,Z4074⟩,⟨(R (R u90 Z1321 90) u122 122),Z2458,Z3620,Z4163⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1393,(R (R Z2589 u113 113) u122 122),Z3735⟩,⟨Z490,Z1565,Z2797,Z3927⟩,⟨Z755,Z1824,Z3257,Z4007⟩,⟨(R u53 (R u21 Z1019 21) 53),Z2232,Z3380,Z4098⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1416 90),Z2649,Z3792⟩,⟨(R Z575 u108 108),Z1587,(R (R Z2880 u54 54) u55 55),Z3949⟩,⟨(R u90 Z873 90),(R u6 Z1920 6),Z3275,Z4025⟩,⟨(R u7 Z1116 7),(R u106 Z2367 106),Z3445,(R Z4126 u107 107)⟩⟩,⟨⟨(R u71 Z303 71),Z1485,Z2665,Z3866⟩,⟨(R u6 Z647 6),Z1634,(R u58 (R u57 Z2947 57) 58),Z3967⟩,⟨Z909,(R u71 Z2004 71),Z3297,Z4045⟩,⟨Z1202,Z2395,Z3578,Z4145⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1534,Z2688,Z3903⟩,⟨Z709,Z1748,Z3198,Z3987⟩,⟨Z952,Z2061,Z3318,Z4078⟩,⟨(R (R Z1346 u25 25) u59 59),Z2464,Z3642,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z1372 u89 89) u123 123),(R Z2484 u108 108),Z3658⟩,⟨(R (R Z447 u26 26) u42 42),Z1540,Z2694,Z3912⟩,⟨(R u71 Z726 71),Z1763,(R (R Z3206 u122 122) u125 125),Z3992⟩,⟨Z974,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3333,Z4084⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1404 90),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3760⟩,⟨(R (R Z526 u73 73) u107 107),Z1571,Z2840,Z3934⟩,⟨Z787,(R Z1847 u108 108),Z3264,Z4012⟩,⟨(R u6 Z1069 6),Z2243,Z3401,(R Z4104 u109 109)⟩⟩,⟨⟨(R u70 Z276 70),Z1426,Z2654,Z3830⟩,⟨Z584,Z1610,(R Z2885 u54 54),Z3954⟩,⟨(R u90 Z882 90),(R u70 Z1950 70),Z3280,Z4031⟩,⟨(R u71 Z1153 71),(R u106 Z2374 106),Z3491,(R Z4132 u109 109)⟩⟩,⟨⟨(R u71 Z312 71),(R u90 Z1514 90),Z2676,Z3881⟩,⟨(R u70 Z670 70),(R u37 (R u1 Z1647 1) 37),(R u58 Z3065 58),Z3974⟩,⟨Z928,Z2025,Z3302,Z4065⟩,⟨(R u90 Z1307 90),(R (R Z2429 u107 107) u109 109),Z3610,Z4151⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1380,Z2541,Z3696⟩,⟨Z474,Z1547,Z2699,(R Z3919 u107 107)⟩,⟨(R u71 Z732 71),(R (R Z1794 u97 97) u107 107),Z3211,(R Z3998 u109 109)⟩,⟨Z998,(R (R Z2194 u41 41) u59 59),Z3341,Z4089⟩⟩,⟨⟨Z187,Z1408,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3776⟩,⟨Z545,Z1576,(R Z2853 u117 117),Z3938⟩,⟨(R u21 (R u1 Z804 1) 21),(R u53 (R u37 Z1860 37) 53),Z3268,Z4017⟩,⟨(R u70 Z1097 70),(R u37 Z2291 37),Z3415,Z4109⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z1476 u85 85) u89 89) u125 125),Z2658,Z3858⟩,⟨Z599,Z1617,Z2896,(R Z3960 u107 107)⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),Z3284,Z4036⟩,⟨Z1170,Z2385,Z3512,(R Z4137 u109 109)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1519 90),Z2681,Z3885⟩,⟨(R u70 Z677 70),(R Z1718 u42 42),(R (R Z3100 u122 122) u123 123),Z3978⟩,⟨Z939,Z2038,Z3306,Z4070⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2435,Z3616,Z4156⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1384,Z2583,Z3721⟩,⟨Z481,Z1555,Z2793,Z3924⟩,⟨Z749,Z1820,(R (R Z3235 u55 55) u61 61),Z4002⟩,⟨Z1003,Z2229,Z3373,Z4094⟩⟩,⟨⟨(R u6 Z255 6),(R u90 Z1413 90),(R Z2645 u123 123),Z3787⟩,⟨Z552,Z1584,(R Z2858 u117 117),Z3944⟩,⟨Z858,Z1905,Z3272,(R Z4022 u107 107)⟩,⟨(R u70 Z1103 70),Z2332,Z3436,(R (R Z4123 u107 107) u109 109)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1481,Z2662,Z3862⟩,⟨Z633,Z1625,Z2909,Z3964⟩,⟨Z903,(R u71 Z1994 71),Z3294,Z4041⟩,⟨Z1178,Z2390,Z3574,Z4141⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1525 90),Z2685,Z3900⟩,⟨(R u7 Z697 7),(R u106 Z1736 106),(R (R Z3104 u108 108) u122 122),Z3982⟩,⟨Z948,Z2051,Z3314,Z4075⟩,⟨Z1322,Z2459,Z3632,Z4164⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1394,(R (R Z2591 u113 113) u122 122),Z3737⟩,⟨Z493,Z1566,(R Z2802 u117 117),Z3928⟩,⟨Z758,Z1825,(R (R Z3258 u123 123) u125 125),Z4008⟩,⟨(R u53 (R u21 Z1022 21) 53),Z2233,Z3382,Z4099⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1417 90),Z2650,Z3823⟩,⟨(R Z577 u108 108),Z1595,(R (R Z2881 u54 54) u55 55),Z3950⟩,⟨Z875,(R u6 Z1923 6),Z3276,Z4026⟩,⟨(R u21 (R u7 Z1122 7) 21),(R u106 Z2368 106),Z3446,(R Z4128 u107 107)⟩⟩,⟨⟨(R u71 Z308 71),Z1497,Z2666,Z3868⟩,⟨(R u6 Z648 6),Z1635,(R u58 (R u57 Z2948 57) 58),Z3968⟩,⟨Z913,(R Z2005 u101 101),Z3298,Z4046⟩,⟨Z1207,Z2399,Z3579,Z4146⟩⟩,⟨⟨(R u1 Z370 1),Z1535,Z2689,Z3904⟩,⟨(R u71 Z717 71),Z1751,Z3199,Z3988⟩,⟨Z954,(R u106 (R u105 Z2148 105) 106),Z3319,(R Z4080 u107 107)⟩,⟨(R Z1347 u59 59),Z2475,Z3651,(R Z1347 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1529858 ok1529858)
