import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 126458870415456) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 105784551419033653416149022)) (node (node (lf 1695903) (lf 15704342533) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 128107668906181) (lf 130857387475110)) (node (node (lf 3246879172297385738248) (lf 15033573472) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 30790016876566) (lf 14966972619) (lf 69826438324327)) (node (node (lf 14966595743) (lf 15302311990) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 123709622509781) (lf 1153060608667254972))) (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 2066251531580122365960) (lf 139653681234026) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 101553901283135817486237712) (lf 131407411994831)) (node (node (lf 87046200935750735069642768) (lf 16912957498) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705591) (lf 52232909840411) (lf 141304358772929))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123428) (lf 113812943986883) (lf 141302345441489)) (node (node (lf 6641530511650192507012) (lf 1867911) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695672361) (lf 6241787981) (lf 16040960235)) (node (node (lf 981886983818403986) (lf 105564391079976) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 2886000675) (lf 123158724870216) (lf 2886000675) (lf 2886000675)) (lf 140200551866551) (lf 121510733455565) (lf 3285391))) (node (node (node (lf 1679505) (lf 12483338298) (lf 1679505) (lf 1679505)) (lf 1053944579064430763) (lf 44535120453641) (lf 1892455)) (node (node (lf 118207768879251) (lf 1474705) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 5436465227) (lf 139104396091597)) (node (node (lf 14832345237) (lf 14362771542) (lf 14832345237) (lf 14832345237)) (lf 35738222026797) (lf 122060287959238) (lf 2072795)) (node (node (lf 125906229502117) (lf 119861129461846) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421857) (lf 53332690034775) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 139273) (lf 2064389) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 7047274569)) (node (node (lf 84122774184073) (lf 15436226662) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 16040845519) (lf 69826438324271)) (node (node (lf 12819095703) (lf 16912924726) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 123709622509721) (lf 8523726910))) (node (node (node (lf 1220741) (lf 3260747) (lf 1220741) (lf 1220741)) (lf 3837174995301750325256) (lf 8412670172895966150788) (lf 53332689952801)) (node (node (lf 1220629) (lf 12885426183) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 129207314800843) (lf 132506789159081)) (node (node (lf 50031738707987) (lf 117657945423896) (lf 50031738707987) (lf 50031738707987)) (lf 4362543145) (lf 132506252353743) (lf 9372026984762366017710)) (node (node (lf 123705863954585) (lf 117660629778496) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 14967087323) (lf 141303419248833))) (node (node (node (lf 7379454313395251101828) (lf 1105925) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 14027432139) (lf 62129722712141)) (node (node (lf 4093911069) (lf 119858042454056) (lf 4093911069) (lf 4093911069)) (lf 864792845361676440) (lf 120960776315028) (lf 132507057660081)) (node (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751548590) (lf 139103053766813) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 1736709) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 3837319128084159971336) (lf 60480119693350)) (node (node (lf 100615985488019) (lf 12483436602) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 5302214727) (lf 8855504637150434525356)) (node (node (lf 2214846487) (lf 15436513382) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 122060220711062) (lf 2089147)) (node (node (lf 8412526040113757855876) (lf 128657222615126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557105825) (lf 53332690001999) (lf 3162391)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 2064612) (lf 127005875298467) (lf 127005875298467)) (lf 112713432342723) (lf 140202833862815)) (node (node (lf 1187977) (lf 139271) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 58829979623499) (lf 7584161833)) (node (node (lf 119307280507017) (lf 16107315312) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 53331750412361) (lf 110621361574202983892762670)) (node (node (lf 35736342749209) (lf 14228602938) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 119311307448473) (lf 17249067199))) (node (node (node (lf 188423) (lf 3293521) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 56629748359235) (lf 436899747296051232)) (node (node (lf 117108257235091) (lf 1736839) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 1053962173263995074) (lf 1080992019110232232)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 132506252353737) (lf 1974385)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 14698504347) (lf 1157564758318907584))) (node (node (node (lf 237573) (lf 10200743941) (lf 237573) (lf 237573)) (lf 10994520702001000833058) (lf 127008023044291) (lf 130307766132901)) (node (node (lf 47830836387863) (lf 2064519) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 14027432133) (lf 139104127639781)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 34088887476250) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 99517145063587) (lf 14631469146) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 139103322218701) (lf 3293453))) (node (node (node (lf 9961593105864873607174) (lf 14630469637) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315365933) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 6715326495144419672198) (lf 13422960712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 7449731143) (lf 62129856929895)) (node (node (lf 4228112411) (lf 17047126142) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 53332287348761) (lf 1144052859522465978)) (node (node (lf 56627600613411) (lf 123159932829786) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 69825498701855) (lf 3162395)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 16913317990) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 1204243) (lf 11274616839) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 12175328513094859710530) (lf 128108608659657)) (node (node (lf 6789122479188201341064) (lf 17046839422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 53328528777241) (lf 15302344762) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 1008925627771322520) (lf 141304359002337))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (lf 128104984289445) (lf 56630687883331) (lf 141302345490649)) (node (node (lf 99516339658901) (lf 14630838362) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 5167996997) (lf 59930564976683)) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 8855446076609906933904) (lf 508967238281003056)) (node (node (lf 8265006124671624773776) (lf 139650862661696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 53332555816989) (lf 3195139))) (node (node (node (lf 630813) (lf 1474693) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 8486466154191170060422) (lf 129757943210148)) (node (node (lf 84022336846697872777953286) (lf 10201735192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607917) (lf 15906480325) (lf 139104127639725)) (node (node (lf 10805813397) (lf 12483723322) (lf 10805813397) (lf 10805813397)) (lf 12819325099) (lf 122610110881991) (lf 9445818463007429755056)) (node (node (lf 125906229436579) (lf 15705210986) (lf 125906229436579) (lf 125906229436579)) (lf 292768064666533920) (lf 8265136760400524181660) (lf 3244303))) (node (node (node (lf 1302663) (lf 1867781) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 128107668906183) (lf 130857454854310)) (node (node (lf 1253401) (lf 14362484822) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 14027448519) (lf 69826572574823)) (node (node (lf 3468267126628559306774) (lf 14228570166) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115557138589) (lf 6510288969) (lf 16980484317)) (node (node (lf 56628540137507) (lf 131956025983066) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933327044768) (lf 69825364451407) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 128657893703776) (lf 100616656707747) (lf 100616656707747)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 1695919) (lf 15704563818) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 128106595131529) (lf 1908841)) (node (node (lf 3246879176145877778440) (lf 1867793) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 279253966913847318) (lf 16040714443) (lf 61030076833871)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 119311441764553) (lf 2089087))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 3837174995301750325284) (lf 16913399920) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 120410282221763) (lf 132506789388489)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 101553901350691461298487312) (lf 140203773452495)) (node (node (lf 87046201075363972919820304) (lf 139650460008506) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216705583) (lf 51683221266506) (lf 141304224686305))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 118210990497987) (lf 9445746397716005191888)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446957) (lf 7315529805) (lf 15906726059)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 864792845495992488) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 11208532131) (lf 15302459464) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 139103053766869) (lf 3326211))) (node (node (node (lf 1417373) (lf 12885426181) (lf 1417373) (lf 1417373)) (lf 1053944578930204834) (lf 3837319128084159971396) (lf 61029942616103)) (node (node (lf 100615985504407) (lf 12214255633) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497287824) (lf 5436465223) (lf 139104396091565)) (node (node (lf 14832607389) (lf 14631207002) (lf 14832607389) (lf 14832607389)) (lf 35738222026781) (lf 122060287959190) (lf 2072763)) (node (node (lf 6641602578041397330052) (lf 123159664394326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744829) (lf 53332690034767) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 15436906598) (lf 127005875314855) (lf 127005875314855)) (lf 111063963566275) (lf 140202833862871)) (node (node (lf 270353) (lf 2064517) (lf 270353) (lf 270353)) (lf 1433647) (lf 8560262142083443769480) (lf 7047274537)) (node (node (lf 101715094462613) (lf 15704342545) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 14966579351) (lf 139650191573046) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 119311441666201) (lf 8523595838))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (lf 3837174995301750308872) (lf 8412670172896167501956) (lf 436900847076180048)) (node (node (lf 1243008891726479364) (lf 12886007872) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819226795) (lf 981897982156300482) (lf 1080992019110461640)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543129) (lf 123709085556937) (lf 8855513644349823500462)) (node (node (lf 123708011454623) (lf 119859653066816) (lf 123708011454623) (lf 123708011454623)) (lf 96111964126363120197550110) (lf 14832853195) (lf 1157564759124345056))) (node (node (node (lf 237585) (lf 139269) (lf 237585) (lf 237585)) (lf 1400875) (lf 127008023060679) (lf 9445746397715736690848)) (node (node (lf 30238247673875) (lf 16107044871) (lf 30238247673875) (lf 30238247673875)) (lf 91882494649641645491191824) (lf 13758980293) (lf 62129722712109)) (node (node (lf 6241394717) (lf 123156577386536) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 118761551593620) (lf 141303419314385)) (node (node (lf 1351717) (lf 16913072200) (lf 1351717) (lf 1351717)) (lf 9371810785588751548574) (lf 123709890928845) (lf 3195149))) (node (node (node (lf 253969) (lf 1736837) (lf 253969) (lf 253969)) (lf 7315267629) (lf 3837319128084159954952) (lf 57181517430822)) (node (node (lf 118208171532435) (lf 12885426193) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524836) (lf 6375989323) (lf 9298240007368015970476)) (node (node (lf 4228128799) (lf 15704948842) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 1777753) (lf 1925339)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 69825498701911) (lf 3211543)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 17047519358) (lf 127005875364007) (lf 127005875364007)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 1319057) (lf 1187847) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 58829979639883) (lf 62129453998121)) (node (node (lf 101715631349909) (lf 2064401) (lf 101715631349909) (lf 101715631349909)) (lf 101167352037526) (lf 62127843434569) (lf 132507192090855)) (node (node (lf 53328528793625) (lf 117660227125306) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 123709622395033) (lf 17114718399))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 99516339626131) (lf 14362001415) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 1053962173398212802) (lf 1080992018976014504)) (node (node (lf 102814874558611) (lf 128653061865496) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 123708011454617) (lf 128655746220096) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372719) (lf 999920078253801626) (lf 1157563658807279808))) (node (node (node (lf 368645) (lf 11274616837) (lf 368645) (lf 368645)) (lf 10994736874783114616866) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 47832447000599) (lf 17046683655) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 14832771277) (lf 130307900350669)) (node (node (lf 10537361557) (lf 16912810024) (lf 10537361557) (lf 10537361557)) (lf 32989308600346) (lf 51682952798278) (lf 8892402629997261095088)) (node (node (lf 125905424130211) (lf 15034122336) (lf 125905424130211) (lf 125905424130211)) (lf 35738356162593) (lf 139103322218653) (lf 3326221))) (node (node (node (lf 1302673) (lf 14630821978) (lf 1302673) (lf 1302673)) (lf 3984766962290204688420) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 7895918115861830975622) (lf 1736721) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 7449862223) (lf 69826572574827)) (node (node (lf 4228112407) (lf 102266795671606) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 5973401673) (lf 17249050861)) (node (node (lf 30239724216359) (lf 15302606938) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545776) (lf 52232909938767) (lf 3195163)))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 1543675923) (lf 11275395112) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 12175328519691929477186) (lf 128108608659625)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 62128917192781) (lf 140203907735759)) (node (node (lf 53330676293661) (lf 126456320278586) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 1794139) (lf 141304359002305))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 128105521160357) (lf 56630687948871) (lf 123710025179297)) (node (node (lf 117108525703317) (lf 15033171975) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 6241755211) (lf 61030076604459)) (node (node (lf 837756402579759250) (lf 12080971816) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 8855446076609772716176) (lf 508967238012370992)) (node (node (lf 8265006124671624741008) (lf 14228717640) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117023) (lf 123709890978005) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 12214255621) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082649251) (lf 8486466157489704943750) (lf 1062977070777794724)) (node (node (lf 84023517546408279781031942) (lf 11274616849) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607913) (lf 15906611405) (lf 139104396091621)) (node (node (lf 12684894365) (lf 12886376512) (lf 12684894365) (lf 12684894365)) (lf 12819325083) (lf 122610110881943) (lf 860217)) (node (node (lf 99517413531813) (lf 16107864176) (lf 99517413531813) (lf 99517413531813)) (lf 292768064398032928) (lf 9298167940976811278492) (lf 3260687))) (node (node (node (lf 1433735) (lf 1867909) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 119311039013061) (lf 1071984270166769830)) (node (node (lf 31338296188951) (lf 14630469649) (lf 31338296188951) (lf 31338296188951)) (lf 34638307581975) (lf 14966989007) (lf 62129856897103)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 53332287234073) (lf 16980484285)) (node (node (lf 56628540203047) (lf 16913219674) (lf 56628540203047) (lf 56628540203047)) (lf 9445602263833815416992) (lf 69825364451359) (lf 3277089))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 131956428636256) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 927837191354318982) (lf 16107044869) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 7969930299079227113608) (lf 7584161895)) (node (node (lf 3246879176145877762056) (lf 1867921) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015777091751) (lf 14966972615) (lf 61030076833839)) (node (node (lf 12819095707) (lf 128655075131446) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 119311441764505) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 3837138962656239321096) (lf 139654083887216) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 129206375243971) (lf 132506789388457)) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (lf 3825655833) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 106113677910173) (lf 109964048269376) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705567) (lf 51683221266458) (lf 141304224686273))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446953) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 14228455464) (lf 6241361947) (lf 6241361947)) (lf 833265998702641304) (lf 120960776315076) (lf 141303419363537)) (node (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 1679517) (lf 12885991488) (lf 1679517) (lf 1679517)) (lf 1053944579064422562) (lf 3246987285079943315464) (lf 61029808136231)) (node (node (lf 118208171548823) (lf 12215001142) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 6376005711) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 15033860192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 118761685827734) (lf 2089195)) (node (node (lf 8412490009117514285188) (lf 15302574166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389089) (lf 69825498701915) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 15705342058) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 123710025162911)) (node (node (lf 401425) (lf 17046683653) (lf 401425) (lf 401425)) (lf 3288719403) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 119307280507029) (lf 15704662122) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 1712209) (lf 69826438291503)) (node (node (lf 14966841503) (lf 105565599039546) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 123709622493385) (lf 69826371108926))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (lf 97318121824421) (lf 1630279) (lf 436900847076180000)) (node (node (lf 86321931657363) (lf 13422362631) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 1053955576194228418) (lf 1080992019110461608)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825541145) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 106113677893785) (lf 123158187999296) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 14832853147) (lf 1157564759124345024))) (node (node (node (lf 368657) (lf 1187845) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 118211393151171) (lf 9445746396616225063072)) (node (node (lf 47830433718291) (lf 16107233392) (lf 47830433718291) (lf 47830433718291)) (lf 91882494649641645356941328) (lf 14832738507) (lf 132507057873125)) (node (node (lf 4093878293) (lf 15302197288) (lf 4093878293) (lf 4093878293)) (lf 34638576050203) (lf 120960574849172) (lf 132506789224625)) (node (node (lf 1315075282931302404) (lf 139651399532616) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 9371810785588751483038) (lf 139103322218709) (lf 3244301))) (node (node (node (lf 385041) (lf 14362001413) (lf 385041) (lf 385041)) (lf 4094009381) (lf 114912455614661) (lf 60480052314150)) (node (node (lf 118209782145171) (lf 12886089792) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524820) (lf 7449731147) (lf 9298226494919463764140)) (node (node (lf 6375612447) (lf 16107602032) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 53332287348809) (lf 1925307)) (node (node (lf 25841275035683) (lf 16913186902) (lf 25841275035683) (lf 25841275035683)) (lf 141300197728417) (lf 53332690001951) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 128658296356966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 1450129) (lf 1187975) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 58829979607107) (lf 7047028777)) (node (node (lf 119307817394325) (lf 2064529) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552431766) (lf 62128917192783) (lf 140203907735783)) (node (node (lf 53330676293663) (lf 119859250413626) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 1008925627905638552) (lf 17114587327))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 117108525670547) (lf 14362402902) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 1679437) (lf 1925227)) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 7084274890716363292816) (lf 131954281152576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372703) (lf 1810525) (lf 3162371))) (node (node (node (lf 630789) (lf 11275378728) (lf 630789) (lf 630789)) (lf 96218878664867) (lf 7896134315035445444742) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 17046757502) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 15906513101) (lf 130307900350637)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 34088820228122) (lf 51682952798230) (lf 9445818464107209818288)) (node (node (lf 99517413499043) (lf 1867988) (lf 99517413499043) (lf 99517413499043)) (lf 35738221944865) (lf 139103053717709) (lf 3162383))) (node (node (node (lf 1433745) (lf 15033171973) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 119311039013063) (lf 131407143297191)) (node (node (lf 7896026205551489900678) (lf 1736849) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 4058707078566841499718) (lf 62129856929871)) (node (node (lf 6375596055) (lf 105565330604086) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 48934106505241) (lf 17249050845)) (node (node (lf 56628003282983) (lf 126458467762266) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 69825364451415) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 1812127763) (lf 1474567) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 7969822186296669536392) (lf 12080840728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 53330676293657) (lf 128655343566906) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148527) (lf 52233044189259) (lf 141304358904033))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (lf 128105521225897) (lf 98531217821732469624815622) (lf 123710025113761)) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446959) (lf 7315497035) (lf 60480388161610)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 121510599237829) (lf 508966138500743216)) (node (node (lf 1335331) (lf 117661166649416) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 123709890977997) (lf 3227907))) (node (node (node (lf 1286289) (lf 12214902838) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 1646665) (lf 127558718357668)) (node (node (lf 87421443301523) (lf 11275477032) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 132507057823949)) (node (node (lf 14832378013) (lf 13423247432) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 119311441649815) (lf 2089213)) (node (node (lf 125905692598437) (lf 2064596) (lf 125905692598437) (lf 125905692598437)) (lf 292766964886405152) (lf 9298167940976408625308) (lf 3293455))) (node (node (node (lf 1695879) (lf 15435874309) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 48930482233367) (lf 14630920282) (lf 48930482233367) (lf 48930482233367)) (lf 34088619008038) (lf 16040730831) (lf 69826572574799)) (node (node (lf 10805829783) (lf 119858981978166) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 6510288921) (lf 16980353213)) (node (node (lf 88858040197222780681601030) (lf 139652607492186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 69825364418639) (lf 3178789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 16913268832) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 1187857) (lf 16107217008) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 15435874321) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091735) (lf 16040714439) (lf 69826438324303)) (node (node (lf 14966579355) (lf 131953610063926) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 123709622509769) (lf 8523726942))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 3837174991453258285064) (lf 17047715966) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 84672462880915) (lf 12483354682) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 50031738740763) (lf 14228324376) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 123709085573325) (lf 9372026984762366017742)) (node (node (lf 106113677910169) (lf 14228652096) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672815) (lf 51683154018330) (lf 141304224555201))) (node (node (node (lf 7379382255801213173892) (lf 57349) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 7822230220957885309060) (lf 15704342535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91880723694654925561987088) (lf 7315628109) (lf 1941613)) (node (node (lf 2214830101) (lf 117659019165736) (lf 2214830101) (lf 2214830101)) (lf 864792845495894168) (lf 990910679573102740) (lf 132507191877809)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 139103053766861) (lf 3227913))) (node (node (node (lf 1679533) (lf 13422362629) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 3837319124235667931144) (lf 60480119693382)) (node (node (lf 118209782161559) (lf 12482723857) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 7449747535) (lf 139104127590573)) (node (node (lf 1302559) (lf 1867956) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 999917878962077846) (lf 2089179)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744801) (lf 53332690034719) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 16107995248) (lf 127005338427555) (lf 127005338427555)) (lf 1459208065340948484) (lf 140202833862863)) (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 3288719399) (lf 1663051) (lf 7584161865)) (node (node (lf 119307817394327) (lf 16107044881) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 53331750412365) (lf 110621361578709332567638062)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 123709622493337) (lf 17249067247))) (node (node (node (lf 73735) (lf 3211601) (lf 73735) (lf 73735)) (lf 101716168335525) (lf 47833655337027) (lf 436900846807679008)) (node (node (lf 99516071190675) (lf 1736711) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 1053962173398221003) (lf 1049465172316979368)) (node (node (lf 87421711769747) (lf 15302066200) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 123705863938201) (lf 15302393920) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 14967070875) (lf 1157564759124213952))) (node (node (node (lf 630801) (lf 1187973) (lf 630801) (lf 630801)) (lf 58827831894059) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 30238650343447) (lf 2064391) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 15906480331) (lf 139104396091627)) (node (node (lf 6241361941) (lf 128654135607336) (lf 6241361941) (lf 6241361941)) (lf 34088887476266) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 95119098552483) (lf 14363033686) (lf 95119098552483) (lf 95119098552483)) (lf 9371806279240076607646) (lf 123709890928797) (lf 3260685))) (node (node (node (lf 647185) (lf 14362386518) (lf 647185) (lf 647185)) (lf 7315234853) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 118209782210711) (lf 13422362641) (lf 118209782210711) (lf 118209782210711)) (lf 101167217803412) (lf 6375989319) (lf 1957999)) (node (node (lf 2080595991) (lf 2064564) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 6510288983) (lf 1794235)) (node (node (lf 30239321546787) (lf 139652339056726) (lf 30239321546787) (lf 30239321546787)) (lf 141300197695649) (lf 69825498701903) (lf 3277079)))) (node (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 131956831289446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 1712273) (lf 10200743943) (lf 1712273) (lf 1712273)) (lf 4228243499) (lf 12175256455500821782594) (lf 132506789404901)) (node (node (lf 119309428007061) (lf 17046683665) (lf 119309428007061) (lf 119309428007061)) (lf 104465886920854) (lf 53331750395977) (lf 132507192058063)) (node (node (lf 35736342732825) (lf 123157785346106) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956087) (lf 1008925627905540248) (lf 1153061708313116862))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 128105521160359) (lf 56630687899719) (lf 123710025179345)) (node (node (lf 117110136283283) (lf 14630469639) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 5436448843) (lf 61030211084363)) (node (node (lf 102815008776339) (lf 16912678936) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 8855446076609906966672) (lf 508967238281003088)) (node (node (lf 8264866511433774596240) (lf 16913006656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117047) (lf 53332555817037) (lf 3187075))) (node (node (node (lf 368669) (lf 1474565) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 8486430125394151096454) (lf 129757943210180)) (node (node (lf 47832447049751) (lf 10200743953) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 14832738501) (lf 139104127639757)) (node (node (lf 14832345243) (lf 12215287862) (lf 14832345243) (lf 14832345243)) (lf 12819341499) (lf 48384350666774) (lf 9445818464106941382832)) (node (node (lf 125905692565667) (lf 15436775526) (lf 125905692565667) (lf 125905692565667)) (lf 292768064666533936) (lf 139103053717661) (lf 3211535))) (node (node (node (lf 1695889) (lf 15033475168) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 128107132035271) (lf 130857454854342)) (node (node (lf 7896026205551422750854) (lf 14362001425) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 14027448523) (lf 62129856929839)) (node (node (lf 6375858207) (lf 109963377180726) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 5973401625) (lf 17249050813)) (node (node (lf 56628540153895) (lf 128657491050586) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 52232909938719) (lf 3178785)))) (node (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 16913350762) (lf 57727649128487) (lf 57727649128487)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 14295127719955) (lf 1474695) (lf 14295127719955) (lf 14295127719955)) (lf 4058562945784431853606) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543159) (lf 101553310987325458780586000) (lf 140203773485287)) (node (node (lf 87045020344130017658339344) (lf 131953878499386) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576148511) (lf 51133398212635) (lf 141304358904001))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 98531217821735768159698950) (lf 123709890896033)) (node (node (lf 117110136348821) (lf 1867783) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 5436448837) (lf 60480388161578)) (node (node (lf 981886983952629915) (lf 102265856147496) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973658265) (lf 121510599237781) (lf 141303419363565)) (node (node (lf 2617548835) (lf 119860189937736) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 123709890977949) (lf 3252619))) (node (node (node (lf 1417361) (lf 12482723845) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 48933703852103) (lf 129757741613220)) (node (node (lf 100615582834835) (lf 1474577) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 1695823) (lf 132507057823917)) (node (node (lf 12684861589) (lf 1736884) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 122609976533143) (lf 2072811)) (node (node (lf 125906229469349) (lf 17047388286) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 1826911) (lf 3326223))) (node (node (node (lf 1433759) (lf 15436128358) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 114912455598217) (lf 1071984270166769830)) (node (node (lf 3246879176145877778452) (lf 15033171985) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 34088619008022) (lf 13893198023) (lf 69826572574767)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 5973286937) (lf 139104127525053)) (node (node (lf 88859811120685952352403462) (lf 15302656096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4765294659) (lf 69825364418591) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c03484230dca197a14ac6170ad1014e16d83fa8007000c02980d310b6214c0f580c90879014e001885303d60324407805310da000c17d8853052a21f434181eb0cfa19e422586ef10ce1a3c442871510410a5634181eb01f2198c3428689110a219c414829510c528ce1be80689053063c0ce88750b0e14c4414864b0c162082414c79d10431e2444640538006214c0f580c900a6203e42d843d90ae03f6198831280a7000c07e816f01920bec0294253885a1592029c85310da014c0ce887504a607ac4258847087a21f40fd880f10ce20845338a3c9043014400087f3104204aa411c41b0a892086012801f08ce10b43328a43111a182c2b4480f90da21e40ce87f510e9202636d8658900f182c2b147f58b0e21a444487c1884217342a24253804a007c129887d10f21a9c3528867110a1bec446860b08ce10b42b446fb8df21e2233fc33b06ca126e0ef82ea852b2134424801d052a21e4434885700aa011a21ec025003e20844338467087710b433e429590f2215c0ef833b0489094e34d887880ab077c210865c80a7218c4298857067621e444481df06f60baa002c4350ccd000e07e816f000a014c069868303d61a44345888510fa19e43778715111a015400182990f11000e4258003108e01c40ff87d9043f210440340558d1621f434888850d0607ac33c8715111a17f44074053800a07ac436868b087a21f2002c0fb0046007c115825301a603f40b780511096000c0008847051e001442f812b0fe61eec3eb880500e207fc21d876f10e10016147825301a6216c10f80fd02de0324028884b00060004423800500e21f543eb87d90f6e1eec3df87f70fe6201c09681ff104607ac028884b10c6068c2f085530cca1e1c14a888c800b05bc064867f10460a3c0b7805500a601444258005000210ec09687f10fe61fd43db87bb0f821fdc40887eb100a20a40d182cb14c61bec24d8a328cff0a3c42d81eb00a2000c000884710fa07fc40287bb0fe604b42f9855314ce10b427888670f0e223440482c5110a1a7438a867e9013218c14ac3b7062d094e10f80fd01f605bc06480510002211c12980db0fd21fac3f687ef0f6e1eec3df87c10fe61f64404812b052a04b2537c86709eb112c38f429590da212c011801f108e0a540fa8071045620443fb8a6710ce13d4411c3d3104513d602980511096068c16585e30df61454315859f09ea21a4216871e90470f541a7480d8842123214ac023003e000c42381ff051e08aa129c0c902de03f40f981f710fa21b4410886714ce212c012801f000a211c03887d90f7e208c21f8466843f087c14a868b01f6094a14ac21f02de0a540f580fd01f6014442580030002211c43e880d03fe201440388090f761efc3e087f30fb21fbc096807101b617cc129880f8d0619f42168552901b21f40f580fb01a621b4129843d8d061a54433834d889619f2129c023003e08aa128c8411045087e0b7829504a20d340f580fd01920144000821f101e04b421e885b04a621b4406843b1096211c03887d50f6e20b442b887910d22224537831294e31c043c44a6f80aa212c012801f065e218c0ce82c510ea221429185cd0db61e8c235878110ce0b94536c4210cbd10ee2f9843b0aa529961978a6e901b216c14a81eb1096000c42381ff100e1efc3ec807109be17cc4268849062e1e2c532425390b60a540f580c900a6212c0018001108e154406d87eb0fda1fbc3dd87bf0f8220343ec880904a601c40ff84df0e06213442483170f12299644683c50786021221ec05102de000414a8251101e04b410f834d01fa03244258025003e001442380d303ee21b443e843d00e21f643df8823087e119c4338821889621a438fc5830ac910f6069886d03ee21f410f829503d603f4064843d1102299c433844b14e21a043c5871f111910f606981f7043e07ac07e80c914da1edc410849310da21f415b818f000a211c5338867087a112c538878b111a29cc27a8a7514ca218a53ac50d14ea21d428a88850f3e1a7438a875694eb1e842c3860b0c9529ce37786f50cfe1a744424a718bbe178c2b3858710e9299e012801f14cd29be1bd83fa901f087c14a80531096000c42387f10fe61fd43db87bb0f821f5c3f58805101e01c41298a6314db087c0f580fd0192009400f80d303ee21b443e8a6d14ce219a536c811089629b41628a65110a1bbc34e867e94db014c42582cb0dea290c535c88d14d31d744444a6788ce138c2354a65833a21d45218587111a182c2b34a638006000442380db03fe10ec381866684a3014c0288003000204ac12887f51076203a530c0b70a91297e211854105e20de452ec37700d1296e32e865909b21b7c0344a598cba196426c842494ab141c52a4a578e4a141c0424a558566021206ac0d701aa07e2529c6f10e6d294606982fe949f07dc17e45c78b8e01a2526c58b0ac9292e3eb8a4980b61f2e3dd87ca948f1bc433447b58f6a001a522c00700b61ed442187c88db310dc33346d78db21b5c0344a4387421e22520c44b0ac107e60fc81fb147f001c03887b9108a1f5a51ec7bb14771f5c0384a3981ce159251bc20b0cf928d605e854a946710ec2f4851509e928c60ef865c927b25d4194893c945f275c34289da945b28b44f18579137928b62b78573138128ae4ab831f12b528a64e7856f13a5) (q (ReplayFast.packedGroup 6 0xfea569c0bd05e12b460698aca959f1e8c3c04acd8ce20c5a565c38f05fd2b2605482ee958f0e3418b47b9908a1ee2562c19d07b9292e525807095871d7448c4ac1819215a255fc1eb0cd11f263e4805a8f6f21343ab47b58f6e1ed255ec4370aa52aee1db83f8949b039c5264389880e132c21443878712018c1c34ab983860c241774a9f8a5e2a7a55bc3350416091a519c37f14652ad626a84d10cad2ace38c820f0cf12ac619a830e90a7114c42946ed89b601a42e986ec826304c42d94aaf89ae1092556c7190ead2aae01f81049553158c23a85688b9305f40c483f68b8f17242e34aa78b26192a552c37b05d92a662248676952716142b24a918c12190a545c4210b2228d2542c69d0cf129be225856494d7077c1774a6985b60fca100c20104892216101831290d3082c189485f8dde1e2242dc609088e159a429c7170ced21363778786909707ac3404849885a1a0240bc1e10cb1153e210854e901f0e5c3c447bb83d619e2293c4210a9510f60f5831287ab0e5c3c543ab858a08aa00ec07107561f6c41d881680030004069885b01920f54431801d111a0edc425401d90c62134424801d10f221a442b8889100e0cbc1bd838d07660ed418982ed05d6021405f80b703860784541801b00d221d420c86e50baa127429384dc87ab00044448a6b0ec21d8c438885f05f317d4096c3950f1503ee34286d8800321b4064884d1092007442b812d10b600044318807065e0ecc1da808510f221a4444837b05da0bac05f80b703c2076400d8069089a10643f8400383be1a943668658800304b442d886d0002000c06480230042007c195843d10d2214c17c822b044e04141e983d503d6203c1a880fb062d0be6345869505f1139e27284e6825b215c00080c9109a007409687bb10c621e4434888906f6221437386e500d2175c05f85490a9a195452f4885909a00743c085d50bae01a40f0865f0a860bc2433c33b0441014e19d80528f7721b45358869072e203c548412d90da000406487bb10c622243cd87a7111a21d4192812c85f329bc43e412d8042007c08282f90f160e84096483986ca0baa17cc025003e177c31488690ac615a42c1842d05f11eee43680c910d21eec534888d072e203a3ddc32500021eea3efc8390f8b01c43e287de9053147431747bf880a115a000c57710da15ac064857d0afe2a14434887510ce2234000886310521efc54548478dba01a23dfc84d1092032443685630e3e14143068085089621f42ef842d071a218c3df88850a62211c42d884b900e215a423c2d305f61e1c37787570d0619aa414c0c9150a22342be88750afe219c434856b0f5222143dfc71f1052112c37c887c800303244368a85111a15fc43388690ad62a2443680c9109600044238173072e0e6406d87ed0f7e1c7c2b187d90896177c038887d02df1c2c3c34003800603240b780d310b615dc54c838d0f760cac5494aa18842195a54cca9910c61eec196885310ae201c07e83b704162234550887c95471b843ac4aa18f121e2c38085f511021dac4384a9f8dba1d6254ac6e115292a761db88069533008400f832b02091fce1d683108f1b082c33c42f988ca219a0b7c78d02de000442382f905ea036c3f687bf0fb2000c0648a99071a1fcc18c83109537112c33b4a99909a212442588470f760cb4195885310ae218c07e820b040e201c43e83b7076a223404284df00e21c343c447eb841603f23c6c00102de211c17c82f501b61fb43df87d910da03244268849109615ac2be857f150a21a443a8867111a1c7c22585630a0a21f43068085051601c4385878d071a1fac549c31110c60cbc42b478d8ad6158c2ef8a850f1a22323fac2af01090be643680030042007c42d8a9305f21fd408244e789ce1e1a3fac57d0afe21d43fa8866905320a42b14a978c06158a3fac7f510f12a5637180689527000c5458a91864a1eea545c0c9151519b6380866c951f172c546c41d0a892a2e542856b111a2a262b18a878bbe1e2a542c57d10d2198c43a47f380061eee010801f02090c363c584f30f11014642287f2800705bc06487bb01a6000c431885b031e014443a830d071a0edc4468a838bd61e2a53dc41b0fe31274205430d90b6218c444884d10ae0dec19783c107e20bac18687a5054609f411682de825b1d8c42f405190c6216c0c780511096000431281a30fee1edc3f8812d14f60edc44685f5076e22341c6878a94f729ec4444a818aa613c43c34a7f8dfa1e1a53ec5f50f1529ee431885b0f4e215c1e0c37b065e0fd2110c2db07f103ee42f83c11119000e3dd80d310b6000c07d819d10ea213400e887910d2215c44485cd044222143d186db0f020e041c1806914f3108c2a68a7785d2197a110c221087a214a53ac6850cd129ce21180688443008c00f82c50441298e20b85448f771eec1c680c910d2215c4448a6310c61d74446876310be0e84403885a94cf1b9c0344a6390da03240ce87eb10ea198c4464a3d838a097a3f5c16f00a200044238395072e04ac06d87f3108a1faa414c5df0f0d1eee436800301f605bc06480511096000442382fd01b61fa43f587b70f761fdc3f9812d10d222243ae888d101e068c410c5e50f15203e0ce88750f1616042ef8562900f0cbc18846638b02201a21ec84d003a21e4434885711120cc40ef82eb0702) (ReplayFast.packedGroup 6 0x211241dc883108520de42c8840906321fc41d482790f620da40cc855106120064308826810b21cc40c4037909e2002013c027006d01160138044808f009c0234041811200bc020401380260212008c0110109003e00780848037233400d48ab916a006a453c8b10035228e455801a913f228c00d489b91a2006a44ac8bd0035211646a801a9087232400d4841913e006a41dc8c5003520de460801a9063226c00d4827914e006a40cc8b90035200644a801a80f701ec00d407980f2006a01ec03d003500ee01d801a80fb01f400d40398072006a02dc81900b5001e40c800680e320dc03847ff906e20c23e7c83b0f9d1f0e41d87c28f7b21043de47ed908220023f4c8410fd91f9642087e48f8f21043e347e3908a209a3eec8450ffd1f6e42287e28fa7210c3f440718fba01c23e7c7db00e1016e3e9805a8f9b1f3402d47c38f9e016a003c7c3000d1ef63de800694bf00b452f41f9806607e252bc37b14c903ee37880fa887f0cdc59a42cd807a295a165c08d05950b2604682c8858f0234166419f8116067a0d1c08b0345068604581a08157008405541cd811a0b1a011c0230399036e01880da83fb00cc0fe41ff806607fa207c035087d0096012840e8a3f023c28f4041803e0102291c08f0a45148604785208f7f025c599453b807a1efa29cc02d155d116e04b853888b300f422d4455807a115222bc03d08b1012601e8456806f00dc0244537812e14ea299c0970a6514d604b853685bf025c29a40c180520302061c0290185031601480c4812b025416f42dd812a0b72171c09505c506d604981b48377024c0dd4045806e0112023c037008d06de04981b694ab00f452a40f1807203c2079c03901e503d601c80f4843300ec10c42158076085207bc03901ed10960168424818f00a406342e1812a0b820f4c02b03d106e604981b8843700ec10d42178076085a214c02d0851109e0168426885700b421541e78056079a0f2c02b03c9078e01581e29653132c5944389805a0e225c2c57715d52e0e021811e970329444e74b7f8de61e225bec4530d012dee21b8b5e96f306b41fd4b778ea213f43ac4b75871a1e225b9c231090d2dc61d3878896df010c090443b83d610ea5b6c5f50f0d2dae20a840a96d3107c32d4b678a5e19223eac7d500e12d96307879696c711a423583ff081d2d8614e829b05f91f4602d88370fa12d7e2fa855296bb27444ec88138bca2b8a3dcc7b9000d1f2e163805b0f96204a5adc291051e0bf240ec84510392d66021811896af10b433b4b558bca2c525a9c76313b92d46216850d09092d3e3048560894f129c2054b4d8f5214c43ab4b4b883e195a423c6df108d2d26105830e968f290c3c48b45872a25d25a1c211062d0f2e03280630dd10f261e5807f07912d0606985750aad2cfe08080ff033a252c01f89c0967b175c2ea80688bd317442e9806889c717a431784e30aa52cee032806707092ce60c683cc966f0bbc175815f01852cd61da80e30621296652c802d0cb92cce26a853296630e3c17e4b2f83a619623fac03b0fe92cb613f8384965706242b447d590861f52594c40709592c9e162873c964b08bc33e4a418b062902591c70115ed2c862168ac0963f077c32f4b1d83be08fa58dc34107e12c4e1c683da95eb15b457a405d920a017448a4b01807e089a406c03f08cd01763ba805c810f17842b7855280bb2c0404388fd0c2a025c049805d00c216d432589010bb22c4c4888b1b101a2c74478480d812e02444064b13812e02545894b1b9636242434c88f1012e024c3258901163b1d7448c85e516092c6e04b80930c9624043ae89190df22b0a58cc51d08c52c0637788fd0eba246447a85cd16012c3e3518aa096032404561c5e50f0d23e62c088f491b3077c34d865c91270e543c447ef9602197a06ac2ff01aa0bf23ecc7d900e1036621b8556810f036404347b78d2e195a3bfc3b70f2d036648a809d8b9a23d2043c8fd00ba018448085d90bb61dfc561858511f217842c888f101f216d458c8b0f0b6a15ac2f08a8302e61e1c14e8893010e168c2d2855309d2027421b807112121f6c3db883b0f4a1fbc47683d501b11ede3db869712091ede04b80950f6d1f5e2f08aea8eff2b0c46c89010ad616d42f287d70b0623c404b8095012616d4582862d0f0e1e2c488819d0dde0e3447687a50efd1f5e48088d90ad623e42cb845d150617943c3829d1126021c316862b0326139c03887d70faa21144218827105a168c2a984b7080614845718498963317942b585850aaa23e258bc6ef0ea91dfe3bf8754962b1c043c34b138db61d52588c3a10f152c3e5828910961b17842aa4b0b85da0bc40ef83468c2b245430a88f500ee01cc2e185cd0c392c2605e81208c2b185448a88f500ee01cc2e185cd0c3d2c1e3788666960b14742bc862a960702dc1784b0183be1ac230ac05d00c2182c30a875d0bb52bfe0738a9295fb15f45774343868602f41a34afb881a152a57cc6f90f0d2bde0fb866895eb14743154af3866e047a532c095012601d40398a65079e0fda578c0e7023d299604a809314c91dfe3bf83f695df06743164aed858a08a2575c0d30aa92ba6162873895cf08443404ae5842219f2571c6f30f0d2b861ca882095bf1c043334add8a3a1cda56dc51d0e792b6621b866a95af1c043344ad5865e))) (q (q (ReplayFast.packedGroup 6 0x31cc16d82d919c61e04672cb3d10b1338e36d81e505d531ce3d2837b0ec631cc1f94ce182b20bb2639c75d06260f3a58ec33b163913962728c72999b21cc6664cdf8bd618aa66ec55709de155266dc335062921ee06980fe8013002443d4cd98bea2b8a66bc69f0f19335621b85e10aa5334e0648316999300fc6644cd18bf61e2a667c0ef062d333637d883097e72fcc2b0443d819210f2665c5f50aa933262188466994b082c5a48ca5047d331e0b5816d0f15329615282e0805b06d4325402b855e085a014c2b1042d0026016802b0cbe00a4652877b05e20022662c1ab0c89330e19882ee99830a6414783d6997f1a5c32e4cbd819207ac1814cbb858a32e628e873a996f09a41eb4cb58bc218ba659c5e507a932c62c2854a995f1a7c33c451b8a360102656c4ef0ccd324e0648c93023532ae3c5830d0fbd32a63b18800994f17845c24a698e0e1f521d4c3a905fe05d43c548378752003606782fe80171e945344009801a002c004883687bf0bbc1ef82f0994b0024005800d1089328e06b855499431d744224c9f86f60bc264ecb5b0e752bd62f08af499370f6c0a483d68bfb17f453f4c99840e0ecc18a43a7874e2d843c44c97872e0bf264ac1990c61324e0c783d8992319dc647c67d0e320852435c2c510d5307e2448c1f091932362f5889a99170e043c0828505d532262c085488dab1b543698068990f0d7c1784c85886e320e346866a968310dc5a04c8187020e0c0344c7f8a62122a63ec1df0cb131ee16286910e7531e60c081b498ef077c36a86d305d60bbc0af806898eb060c0784c7382ee28ea638c2ff05320c02637c42f0aad29ce2a4854b02c629ca52ec8d114b931b6328865309b931ae20e8c2898d30044009803898cf17e40b74a918a522a42632c4230f6d318e047808908d623ba630c5f90f0d317e2fa89e498bb14bc3264c5b8142030262cc57f1795315e284872e98ab13dc16f4c5388e2101421347df8fbe1802628c6470c9a13ec16f4c4f8c1a18245e84c4d811e023439d4c4b8746312637f878894cf1b945334c4782b2193230acc470126025c30a864c988f024c04b864a988b1634621c5cd0a91310601a80310aad30fe3b089d08f8316343e04c3d8b122eba61dc4e709de11a261cc2b707e130de2c685bb17f5302e2bd8c0a8e7b0b0439e4c358fba1a5401188cc98670a4c14d822898630c9c0ce83da985f1a64550451b8f8e1f32262c51b098a1cda5eec1cb17b930b6217855298571084614c5830a89309e2c28548984b0a441144c238b061522610c76113f9304660881a08a2b023c28a4c1f89f214d260ec4ff0959306e366865698331ee460348098d2e202260ac5b91829052e2b6851d15ea052c3174c178a321b2439b4c15824a1692609c187014d30463e787fa898318bc260862c981f084c3404c0d841a0c3a605c03f081f11a4207846a970f00d40178b871159302634c8a9a85771bfc15d4c07874a0e8c51d4c058192158a601c19d07b13006470800f0026004441b48918ade27ba003c4991056016c448800697ff05cc0b581029033004440c40218042007c000810097fb108432d4bfb88421512540c5fd15012fe6278855297b717bc5ed4bf792da1be44b44bf592d61bcc4b64bf3885a118a5f8c95d17df1a7454d4bed8e02280a5f5ca050de6280a5f4c1c704b92f9e4dc838f13152f960738a6e97c72f8410885690c262f42537c58b14dd2f86108845317a12f7e044808d04552f76206865e97b7139c3154bd98df226c25ebca0f0de628325eac9b30de626d25e9c18107ed2f46009800f00752f3e01f8228979b1b5432f4bcb807e11aa5e4c6970cb12f1e3b58a1e978b2b8c5074bc38e121e225e0c7130ced2efe3798a42977b04b44ad440f87fe103a5ddc3a50f152ee63798736976f241c4618a4a976b1a544e14bb3833a040a5d8c585175f039c2b14bad8b0a15125d5c7c9175316dc28b862a974f197432b828503c52e9655a853297470b141eb4ba1866e2e7e0738310973b08ac11481bf03fd21961628864973710340e5865c97330e845274b9787420bfa5cac50708a92e4e34882c515b52e4620d840a96af1a5c5ab42bb85761cea5c7c3a50746292a5c6c75f13ed2e2e064831097131d7c4b54a45872a2a0a094c12914892e1e28e846891fb023c045862e825723f4009800f00220212028c0510255067e0cf87c30ff52d163ae896e966b258c2f0896080a3014451d4b3392760c8c4ab48d591aa29944f88aaf8bea278a532c5e50bd6278246aca0913de17844fe45158a36145452548d1817e0de417648cd865a00fc11548c9908e01a4211865e918b0ab415881c89183083c34048bd8d3a19da45cc5050a02102a45ac03d00721592458c18b01e922ae27d845a9147141422c489b9146226a453c395074225d2451c78b16222d1244fcb11130e2b8c4c2489b931a0f544b948958a3a00fc234488f831603ca445c88b0af215fc496488b938215f44924091883a1212013c091004d21fe43f89e30aee24b2443c54b02c21512441c0ed062121fe2b7857d125121de4b2856f12c121ce01e803b0d0121be17782ed05060792435c38f06360f5a432c19d064e0f72430c38f0636293a00dc8870035217643788aa90b321ac453485590ca228a427c85d113d2116445889a908721dc44a4841911e) (ReplayFast.packedGroup 6 0xe3c18f80d49ac301742108bfb0cae197444384db050a01a2641c1f7190512ae27f840909550d36350834c9abf03b418b4d5d83a623126adc07f010611546acc01701e52fa60c18be89aaf05640da4d558d2e19e26a9c6990cf1354622385609a9f1c044b549158d5224526a6c32512ad351e0d9864a9a831aa43ac4d0f831a1922678c0eb00f13266159830e991b062c0c683109563081c5584c75840a0912634c2130cf1319610781c897d3029409d4bd180ba003c6344bb989ee132429a4bb7840e0c3a0ddc1b903760564021811c96eb01740088013001e211254cc489091613442144a578312295248cc04304912456021824692230ac403a490d81de158a03ac05d00e91ca61e88c8c813b0c7404e47278e4e020c39449098d162bda43ec87d176d241636e8c64919b1a5446649018e3233c2272c08f09c923d619a8c9891e3160462148ed85522fa2474c0a518e9239624484f9091920c602e8011001e004c418485580ba0044007801310a91fd654c809380ba003c009801110e501de02e87f480eb00445e8407383c6197a02ec07700ea01cc02e8c0080bf10842a6405d812623b402f88e900b9237619783b7061d0176482805d11e21a6435186a711ba1a0c484891112321be457b866911ca07ac1978b75061d23a63ae891480bf024c476890500ba23c402f88f50cad01861d082fc80bf017c0308d411a8e1bac3ae8a568127245404988e9120121ee0ce887a91eb108447a405d922a024c480805d11da23a603a807300ee1d743b08763123204ac57088e891c31a9463e405d922a1d7448c890d11c2245447a837b00ba1e043d28d0f1221243604989010d8e35046a38911121a14743478bb89a9700fc193822a9a9317ac5714d47920a1b4448a4d4581ce0ccc1894d43802a03026a0c9050db6245259bcb371a3600546824a7f8bde29fa687c75f0eba2464049890100ea01cc03b890d1a1e2b8a69fc0bd1a7b0cfc1774d3b83be34e619d82ea9a6f032469ac56f161934ce05e854c9a63080c1874d2f867e164405e8b6e8f87033c08147118f861f9c05545a78b4e1c42696c3b715612a1638a8a849a1f17946874d2b867a333252bc7630ee6295a263c017018109c6135827107b9130e26384c30c6134a607680a69a4f17c4692c39b0f15348e1878d218386079268fc7af0ea92c262c78b088127024c48a4303863e0c0a52ec2bd14b92dc637f8b7097f30cd45a44a3789e62fe247cc1d905e11e6634983ab807e0c9c1d5409381261e8c3d38799122223b448c875f0ec6243447486158de6224a04ec39714a1025e34d8a3681271d7404e80970126192430a807300ee1d8447c86229a3b1bcc4074d1b85de028459b4d19862e08dc188405d8b86017268bc19107b134562b98abc9a2702a40824d118bd62c12080c32d007e0402290c5210c5d343e3b0812a9a1b02f42a44a3d875a0cbc0318d0b02a605641ae83f10eda0a8451e82ea9a170cbc1764d0985b61d42683c97313462c8c4ce4d05862600ac1884d0382c214e4680c017018520fe17782eb02be20fa67fc2eb19fb0db41b7806898930bbc17586590cba057c26c883f850e01a22d3c7c5107d0a461488c488b470acc1e780810e5915d62ba8abc82e3136c0b18068828b16cc3b7817b02a204ea028c5a70b4605c40a2805099f71b2424886bc99f31e0467bc54d0caa0bc267ac5310b1a190a679c5810ac133c634f82090cf133b64728011001e004c4274ce7831603c2672c7a505b61d62671c5bb191133864db89a116622622666c0bd05d9322e33c8677088a084401e484b8742290c17e86ef10953206240853894bb0b0c52540098012297263bc0091901313e0048c4e98d300246344a678012299a36ac0090da931ce0048c7694e700245394be180122f825e8c00917a12f8e0048be291930024464407b801201ea03cc00900f100e6004803880fb002403e403b801200ea45ac009116900f6004803c90e700244394b3d80122cf2423c009108d17a600485e8966f002459b46ed80121bb254ac009152928ce0048a328b8f00242e34a5b8012296a034c00900d11b5e00486d698071364213485984fe0b82421c2b7048520061958c02806f00dc3cd87a710b22002413c6ef14852006420884300361d843af8085102620ea01bc00910b2006c03d807d006e0cbc427875f0eba1d8c420872d10020e84666403798e60dec4138009006e0bac13e8ce4904f0024639885906f601ec645809505d6077c4134c73801200ec01c8ce106260024639807900f633aa670c00918e601e403d832f19d50f961bd83e519c131ce1bd83f307ee0cf4197884f18e61d840d8808510861d8c3ae880119c62102639c00910b2006c1bd8079006e1d7c0db883b18e6299c4134c7380121d840428039007a1e0431a875d0ad2210466c885c90b300241bd807900f61e946398ce7067a0cbc67680630dc61e0467583f7036e173442c4ced801231cc197833b19ce1e941bd807900f600dc6768781152a1b6c3ae876303ca0f3c1788cef82b20fda676c00918e60cbc19e803719ce1e941bd807900f617a467483f719d71d743b183ce99d305740db4ce798e60cbc42787610f4a0dec16c8763010a200467386db104d339e00480370eba1e0442085e91086338e2f28b1098e7002401b87a506f601e401d803900f6)) (q (ReplayFast.packedGroup 6 0x395a31cc6370c721d5272bc40508a9395605280f29ca7287c3808a189a3f393c68f4e51867e0bb2727c47d09a214ca720c387051104ee051813a8ab30514322438b80ca019c1c544a98ab2115212dc25b03910e261c48ddb0ca612a43b58b289c7b1e2c3c48e2d0df238ba6edc761142112a62548d7f831a06142d944a9802201dc15581c887131dbc1c487670952120420e808101060f3c1e685490222054e72580bf03aa01a209dc153027512a6040876f01061d9c1e783cd071212a432984231c9604463b0896e82131ac46c68d7f066a0c4c0238109022215226bfc6b11b1a0cd40e48ddb047d2b660418081002a1dac10881c91afe0984031813b0b6613fc2818ae6895302043b78767003200541c6842700ca132c09d8e3c87cf27bc50d8ad913990e263b78083010200641c48e41093e13fc25484f70a02109424086a30ece0f342b087611c56190c1f386449c9b288c50f895313122864721c6f1121139063b783890102020c3b383cf1c82390c30986050ed61d847154e4b9b42392619782ea9c87390c0408019002a1dac2d9872702760194212847108fa142a723c019002a16cc09d8065084a391624084710ac1390e329808300321dac34c8211084a072403382609c831dbc3b383890ca6006434186a30d2e109403380830ec21dac13081c903d638fe5138a1f08532b5c50c43898ede02041c48015003210a4032813b071a1d9c71ec7610b66177c71dc78b144d38e621b8ade9c6f29c450c4e35941a1c045054e3385ba347a718ca2713da17ac5034e2f940217ac4f34e2d944a27ac2f58a049c57288c51389ed143e3524503489191222822714c2eb05e20cfc0614e27944627b44e58a1901f6287a712c4d10849388e6ab86449c430b7c32284ad0289387e0ef833b05e5387637886850ccd386e0c9862d02ea040a70cc1f50e0a19a270bc60d0c122106008884098bb1ea462e4e1587660fe2709c2db0d3e091a264c411090e13242054da380d236846d14c7583a231d2708c4d71b412a9e2988aa69c1f16346fe4ced8c32186c6764e0d8cee1a0434d82149c1716146864e098b0a381405e854909ae2cf463b8e0783b60bca28dc19b033a146a3d9c7970eba1eca702c0bd1961380e34d8678825304940944ba386522e8a700c2af042937fe30d861900e937f634c8d609ba3147463d4da98f2e36a418b8dd11b9137ee4a98895926e288c44a8a069bf3084c18b8def0abe23026fbc30b0d0137d60738337062935462c18d508183152c44380c09be737b46f783c30f26372c3404caf8e2a32ba6f8c451007936a60778da89bdf37b418b8d5f1b52379c01c4ded878a333a6f5c19d141137a634d867c9baf114c1da83b31bad379e22886809bcb193430482de9bc70cd44344de184160cd434f8a5717f1377e15287548e232e443298d1a829f24e42b58917111a28240ce8afd020a13040a787109083003c009884084db09b415f822a9bbb03b42b44ddb85aa09826ecc3b500ee0cbc1d98bd10625375e0088dca9bab1c5c38c8bd08eaf1d5c3a7828105b9374e3f687cc9ba3186c07786750ad1373e38a879f0f2d37361988b489b971144229800f00792df610880110e462df242ec013001e004442e4b65842601d43918b649b93084c5f085689b8f026c06d4dc58e3624426e1c3630a29370624e850b09a2102a6dfc379036d36f60b080c2976f0cc45db4dbb9b7605846b180c29b7736d40618db980d2108c2a24db580ca05646da4db7871601940ad81631b6b0b7c3224b01865a2c023fac67904261fd26d9c27d012936c627c84549b5f165c2a44dad8b1e358c2a44dab83b20bba6d4c7230e4a2f4241fc1e1107e197a6d3ca1b12aa25c446c8a129b4b0a8c04a4a698e1229a26d1c0b905d9216e2c98d4501ce2e7c21f885b00ed36861bc837700d1367e198883e923f367c491831f123d367e195832512e931e63268c790c8536761058d2c9b3709e41304d998786365e109830e9b2b074c32e4d93858a30c25cac679172a19f26c8c6fd18c1363e04188c50d0219e434c84549b1b084410186b086d31d2c323436786d20d9c03443758d321fd21b9c37506e601a26c5c49114950d0e175834305e132de2fa8d1484db09b465b4d89863607bc64b417186320bbc599405d80ba05c241fc05d107d33fe02e8cfe98930174624400980ba002263bc05d18ed313e02e8c4e94cf017453346d580ba1b52639c05d18e529ce02e8a7297c301745f04be380ba2f8a464c05d1191004602e8010801f0174007401380ba004a59ec05d1679211e02e88468bd301742f446ed80ba1bb254ac05d152928ce02e8a328b8f01742e34a5f80ba297a166c05d0599296e02e8a5a808b0174022404780ba011a52ac05d14a901a602e80688daf017436b4d878d3a1c5c224867a95e30ce45784d8580ba17142e0806881b315cc06c4d75817a35d2610c75d1841360e19c8b9e9b030a141784d7f8a0a14245734d7d80ba2cf43754d7b80ba077c63e865d09b220fa6bcca25072e26d26bbc6470c96134c16f4cfd80ba33f26bac05d199a0bbc0048d738506058c1c54d71843e1f6240cc05d0026206252bc05d062619f452b86789adf158c6b6c0a101e135ae21a851108d135a615882149acf005c00a842900ce079a6b2c5490a9a16342134d6380ba172c2e7806881ab) (ReplayFast.packedGroup 6 0x37c6d742e39652188473485b30426363c052c0a500710a565a1821905c639a4132807d062e399c3398671014e16c42d7850a82271d9c6ed83870ca61dac098814513ba108c35882950226181456c807d1d4602942d98e8f09fe1a0418482ef12dd044e3d689dd0d622ca472c8e6905be084c08986810b1e1bbc72a8e890b650a566ed83870ca61d9c3b58131028a277421186b1081a1a0c5a1821905c639a4132860500fa0c5c73386730ce21524053856b0b1e16c4285850d144e14f414a86f31afe1e2214ac9c912a22f2c49a421984260c5a0a2cddb027310844ee41318ed61d9c6ed8653070e1a0c040807f16521ca409886a30d2e1a94024829513ba108c0a28219027215647458a1b12aa262c0fb83e68ab3181c3d481ab152e3adc323874d1b42163c1a283f8827301fc6ed81310d4a1a5c3b3876b01022ca439486a300920a54341865313ba051439781390b66181c7278e330f5e1d5413f834312dd04e603f8219027201e40e48d9b0686398421488a71a0d10a65f389a2828b108c329800900fe1a5c352808116521ca41c38317042e00540f586a3081a1a0c0a283e7085239f20a2c6970d4a1a8c3418607028a15643a58cc50c8d156630386830ab233162b5858f07ce10a47314a978f523aba4bbc99b072a26c2098c76b01022ca439487671bb60e1c4ee842102621a6c0248d19052a39b4393897714863a9c4ce472983163ae2098c76b01022ca41c38ddb0ece277421084230ca61ac43948009198a185c2d981310272060c03480790ad22a5c33987ab1d6e09e40e44cc58ca6331475dca271d17281c4f684811505333e5e58938998b0204210842305be331452f896e8e53376c1c387670ed6277421086b101022ca421182df00fe1cb432987ad05c63abc66787290c2e16cc0988139030601a403c85690ac619cc2a08e8d12dd333e0408e8b08aa19cc6674e8b80fe2b9c7458265027203a473380a69d73060c2d94eaf8c0e3abc2d94e9d9d3a1e1a75bc5b3026204e40bd806900f20fdc13a81c89d6b2b8c4cf4eb38c7a0fda758c16500d13abe0bd86489d5b02ec2a44d8d817636b25ccc3231731336e01c803b19b52f661ca89970bd6264a18acbd91369044e2a4864d1aae044c0588107062a363401d4eab86620baa394ca07136e1ca45134ea99b5a0d1a662c60719893a9e4c7899b132603ec4cf426b8e7609ac39b4ea5939e15dc493497792ee261c4c1898501f625ea677c15f19dd230604988c110e53a8e05080389d430d1c4374e879d0e284a74fc9991486260274ece9d0df2261c588899e9d3b266c58889829d37073c0e44e998bbe3a445134e9783b60baa74ac25503913a4e2ef8a131d231c9c3c34e8f8a062ca2746c1d5039209e41784e8b95ce21ca744c5df0f0e289a743c89f13313a164c6839712e53a0e1fb83f3067a33a245ac565014222d2740c9ed14322af44e54e7f871e262273ec9e914062bcc5414e7b874225e2739cbd1062124964948573124939be720878a890326841d0898888fb120423e86429c9b268450c8a1f13121c045214a978b022a5a720c999072a26ba394c72913d938ae2d98be91a3135fe4d08395136d3206380889295e726741ca89b2943b0b4c3aa4a159342254c4c489b706460e3c73947278e4e1be43798a148e4f285c3808a1c870f1dbc1c3453d929e271c5e58932870f1dac1c343898a7a32021c3c3870b520e222eec0770d0116fe17882eb0666030a1c3c3870ec235fc2d5c41b13b9058e0b081628793020473743878ece0e241c385c30a8635fc329896f0b560f7c1e445ab8b86150c4b78d850b860bbc1788305060e09e40e485ad014e2112241c99301a624821c3cd7f0ca60e2429c8c81090611c423e86990d4e1a8c3b387611c9a135c2d581610bba01a41c38e4b018a031c05081b315e50e1e3d6864b02fe355c1e682af05560a941448387015e072403d45ab8ac21c9c26b8e2b0b7e01a472083b3076a16ac2858b749c831eb4325817f036a0f3473c82ab054a39020b1c16305e1351e3d08d469cf30ccc1774e77831239d60c280a700f139ce4c48a19149e254a738cda105d9377e1598dde9aff0e246bf85c3142139be04183ce9aff1d844ee43898ed60e22254ccfd05e10e263b787611bb6194c25489dd08460e2420d87671afe39bc1e7807b160625ba737c65308460022736ca21139a289450d80fb13dd2c0e6d08b02801325bc197800905d5398e4e3894f142a27a473189329cd7287c4c48a191646254a730ce6112e1341e4cd8d07127d39a639680929ccb15cc4dd4bf597ea25c2428c4cb080e109231cc99b0df2267a2adcda105e112a63b088511afe1d9c1e6808307120a9415582af05660f246ed86531cca106c210842300f6399c2a484a90b5e029c183855b01be1a0431080470c7208fc3584e67816e02d41c3828900d139963b38851071a177c3c589de9cc710dc4064e379a360c4a428cd7f0ece0f340418b2907120a9415582af05660f246ed8653071a16cc3b0813b13ba152420d8421084601ec0528135062601a4144838701fa0ccc7318e590d02287c71b8a26804300844284e638ad61a0c67185691a3e10b46fdcdfb139535fe0408b291afd39866a787889cbf26cc53889b0990b07dc6424e5d9cba16ca6a7cd4f12d1397609d85489cb70cbc4374e5988e2)))) (q (q (ReplayFast.packedGroup 6 0x2f82492c34b1249393e3d28e4e9d1f1e7c7474ab187662ac2771c32f1549385e3058e169a07150c681405d850e017248cc34112313b86045808d07b93b7e2f58b149dbb133c3744edb8eb22ddc2994ed995a2077c124824505a2086a76bc1df1d552b460ec8c4894b3076452c431d863a2b4276ac0ed1a093b4e51186f9144d3b4650786f914253a7e74f8a129d9f1c9c3788a209d9b09f413f82f09593072c5644ecb838600ea73dce7b13213b264f7870113d13b1e6a789709c6b38d45094ec593b21c044ef4ec39342254c4db886113110c8619083009d831b9c0eb865e9d7f078432f4ebd83be330a75dc1db1d553ae62838503081601f2395c08100fe1caa75bc27b04c13abe19d8c729d4f05fc0c4811e9ce30cec7384e9985aa0fc2747c71d1d170ee43cb41118ece04421e3c08101061c6c1e38796859300fc1644e898362192273fc34107f12f1e0318bc69cfb038401c47b982d20682272c7b909c939ce4b2857d123939a615481c7043508fe141827f047d399e503857d126d398e74b80689c23381472a8e111a55398657c8a229cbb05640ad82ec9cb31e943c083fb035a2a5272ac5911a192f4e0c68bd29c9f1b8c726c37d0f01391e1b383af07ed391600a80c29c670cec0ed823e99b70cd4698888319b526f64de85eb13812ef65de89589c57264409689a69bbb0b6c19d87a91b420fca50ec56b143a3772710c36d1d2d37762b58a3511150106020846a9bb70d040d983fa9b5f022c04683da9033003c40c4d79806a00cc3354c37865e0c3a553c7a903662a9a088c76114221d840888a2683fb032440341138192040a088c7610ede1dac67181fd1af230dc088833b03be20fc32f82ef05d61bac02e815f099e39343b7876b19023a441c68112999f249c2bf89ba986f35e40fe87610ed6338c341896f0d6239ac197883f13ba30dc6c28c29199d35e60fe87610ed61a0c352896f1ca635e26c7cdd9062120fe033883e9af31dac3b08e6b065e1e241c68a19157e0c3a48dc3290656246a0fec7610ede07f26b8c0b70a99347e4c88893134d04c60988958930f267c521898698e7077c639865e9a33037c01c4bc7817e2f1a25fc7c5106612fa612c1751a3107d60fa8c249a3305b408144bf88ce11a425f85229a2315cc06881009a0f065c5254ce38c9e0022667ce311d2133161c68c818e4e1e2262ac9cb086e27b25f3c71b0ea92f8e38d8796978f36142a64ad9943e2c1c51143ed8c860fb43224a97867a368a50ec5bb0a8925de2a2854d017a165a49ec1e109510b2e3ea8811059524964538428918310fc739489f93a614744dd463f8c7e0fda439c14d0f910f5673f89a087130e241ea48518a121cb2426c33105d90da61b4864480131d8400445ab842621343404009801216ac50843898f0e1e2c38083888a731e2c1ea8ae30a711d3649e8729863e0c8c4a0460789f614243aa43d593660f544c246058e3a1e7c50e45b184ae07222d4ca230de6289a29ccd79130d0e264d88397130500263b78008870f0d94695411785e2045c175425b8022083412d80108273268c50d8955137221844c540098ec21d9c6ed813900121a6429c85430712194c1c3896f0b76361434c86970b6a16c4178827f04f216a42b185610ce619bc22982b51d1a21cc07580928b63289c4f68a23140e34444e541398ece002426b8ddb0ca604e435185390a8625bc513855b03fb28646bf8a71178d04e63b380091bb6194c09c85390d62150c0fe45af944635fc37d41fd92de289c66181fc8ab3038c5e840098ec20022277cb9d007e068218ac12d062a1e1a098c89312b500263b38ddb0d061dac00486970d4a04c47358a2687cf034c5cb42a1943625544e6898b190a27ba098c96f0ece1dac6ed800909de04c44ee83e7144e1a5c50f8a190846194c72586830e022b7c56b8787085a07ac2ef85610ad237742a080391d1a072413082ad01060a8468f453d9402265c64089ac89df1d9c6ed80090ed6289c34b86a30d0613ba085c30f02160c5a277ca1913da272c71c8a1e87df24942bf857713790a564c78395134905162c78d0c82131e1c3c58af30e0225da004c1310ed61d9c6ed8009027204244ee896f052a108c329814507ce0a54329840d0d060fbc2118b031c1603c410c85df14be158a1f7ca2512aa27345048e0b0af2147466743e78c06160472e8b2909fe158214ac653052a1a6c7268a26852b289c4b78e0b068e226c2ef82ef0a8235ba084c10913b905166d08d3882133aec09c81090ca6289c4b7829508462c0c52f8da11cba051471084f70c8a0fbc17542958bbe086644f8eb5133907f65118a1909021bea0a2c64318aa3972084ca271342288c4db8615143d0026098876b0ece376c32983870012051410c86b1052a07f419a888319b6303408441fd8d62087417a840d0d061eb468c80e701da00e40de8a270e4e0f9c445878718c61e24579897702ee2b5c56f8033053207f42778d7087cf338c301858105c7355c323429590a2109403286b1052a289a10cc653070e0864076803915b22ca473488c51182157c2ae8e5d1c8d086610c8be3062d051634c8e991c8900263b58ddb028a002434d8e26852b1c9c3c381138bbe38aa004cddb0ca6277421180091bb60e1c32987670ed604c40a289dd08461ac40898537052a0b8c56c807d1d46) (q (ReplayFast.packedGroup 6 0x277430e80e300d203741a080430d4231d406f862108f63e640578037088a104424340e381ba1a8408e40dd8c3a037c2c880dd0616188407186a706822a941bd8341022a03f416888f507e20ebc1dc82f281fb02bc08a837b068203f408b82eb091608e41f883b105e7282c7688e9e822f04541bd8341022e08e467583f081fb16fc11980fc81c70c2c30e80df0b220bcc16a80691f3202bc0718037082228c44ea448b8f360eec1fa42f386160d04552861d1232076c03481d10682010c123830b06f6037c05781151d963e4c24582f288f70dec2c9847b08ea2ee4176840b015e00da310c37b0c3a037c2c8859306820b6c3548761152a396467284d30bb10bce208801308820bca245c22d0916086a30ec0dd068202e40d68b5889fb1a9c6bd448b876a2c6a22cc34100863da4123430b81be16444ee411d83b60b5448c40df81be03740218341023a02f44ee42018c3a1d9c31040df81ba010c1a0811d017a3e54021834101ba047405780bd01be0d0405c810d835a2dba07bce3300d1037608680dd017a152c72a84d71ce1037606e86a713a9038e0e880df86f638a206ec0df0682069c02180dd01c634bc76c89d481bf03740868341008603dc5b78f911f3606b41008bd1088e110427c8f8f091a005406f8eeb03b601a420e89d4840304347c880dd0682010c1688919048e0744103845901c2110c2af8f0881ef03740868341008602f405780b9020e0804751830b091211042218bd101ee0b44783420180320744568820100223e3c2238a9886173a8c2088da100d20b5418540dd821a0d0402186a10a4a03745e884491f22122c05784fd0f1a2a6c07b40dd8d420d040218c75021a03740c481a700f22dbc22280b9091612242688da11d3201a2292c20905a2091a179c525090d04361a0810d0b223e5c179837b13b93e6e75e86a71db13e661a08aa49f2f077c2c889d49f2b077c4ea430b9f26091c1f8830b04353e4e041807f05a2091c03b83f09f230d040218b6f091612240d684d11c0f3684703806888b3086c041807f08b13e3e01c80f703a2080c122445988b2005c07b4f8d81ba069c5ac44c9888a13227c5cb490416295a618c2b9072230c27c4c6990cad3e1e2b180e51e393e1614280689f0717d42f289930b02265a67ac7a319e9266e4cd895514363b3c484499b8e4e290c4cd8909127d3e0657189c69eff0cec6bd416b82d605a417f4f7d9c1624e27bdcae314193de65eb8e9e9eef2f5c3c34f758d3631f241dc013001e004441d4f7392820cb44914f718396352a608c2c503e630441ed4e7f834e39fa7b7c6df0ea53db634b8676908707ac42183da9ed707ac6574f059e0a2802120c33f04813c760078f1c94eb29d45114f699232070c10d4f6784ee097a161c2c30d961ce27a7c20b1c053d0e0718f4e99471b2c160873892871a3c34889428bdb3d0c50744398bda328a06ac43901a93d961b08a489ec7280434489c09ec33d2c5054f498a3a10cc56d8f490c5d227e44f89da88c311844e2868f142d3d7e16c87509ebb33a41fb4f5b84262a127acc847161d2b164cb8921158a2632498c9311361360602e8d809b2b1a9c6ca4d4d9a9a24727abc6991e1d3d5615b828897070d045c14f5383b2197a5c2c9ed126e2e144c4487b864a21ea55fc6f1157d3d46222840a9e9f0ccc18844618d0a1a244e44113885a11840894f4d83ae19627a5c68913853d260ca8a5c9e8f0b5c12482850ea53d1619f8d7a9e871a3c4e14f4185aa0fc411782889e7f02f408c4ae99446254c57489b69e7b2b744e54f3b9446281c58289ca9637069c58d4f398412380a4c1c19d125d0c8606981f7064124c649889e713360c744c14f3788aa3c5a79ac4ff08123c5a799c6c70cae2842798ce5d03713cbe391844f0ced3cb655980109e5726dc1cb89889e5314142848676854f0a9c1518678855b0aa415686789e333c644ed4bd797ae284a793c46d0c893c9633a87529e47113c2054f219e2e01dc52a86789e3f0acc396403b807600f433e4f1d802600447844f1b8cfa19dc158872c9e331bcc4ec4beb97d6282278bc67d122219da27fc50309fe19da78ac6790a0e19f2325c4f90c953c4e08386449c8f09fc3ac42cf859e391a788cf0f0cae133c0344f0f8cba0a1432b4f0d83c20bc277dc2d307663bea785cec513ad220644088c71216292a43cc879117e240c5254f09807a00e42b441e983d22312783c207048d3c164cb89ad12fe21844a54f038eb21d3c15382dc9e0303bc5e840c782c2031a089c1130ad13bfe18d893a9dfb077432c488581ce2212215c4d908553bee1fc83f302b606da77cc6dd16953bde03280630dd53bd603181e114b53bce67e8cff05da078405c80689973197c00486588d0f1a1c65c4ef18a3a297439d44398872199a777c19d022506660cc862c9ddb0af439c4eeb84920914151821a9dd32bac4c04e619cc2289a3dfc7bf0ea13b9e37889d89c7b135429a4aa38a5a2a8a388c7831c79101e20387109dab005476a451b8116146a6fcc3c31bf104062bf810096031a545804e09867e3822767c7311d9d28f61b78a3c8a731e0c29c4711880a1c42165c08d0595146e00f851a9bf31c946fc4db582c236d2664c68d1991216e199885a9c670b547194ecf8cc23b3a772c60b187935f626d8d7c8adb15b466a4be18426) (ReplayFast.packedGroup 6 0x844102820f001e0b7c1a3860d0ab606ac2a1864499432314428872d0a0e1582168c01908360b42499c9390de624ca623cccf1d4a15ac62385650ac2062c65089d496972d2c2b04ca18d32323a64bc28503c9323e7948f1698ff1a6c6bd4c479d4a112c6674987930e2892600c9c10bca27325eeca1313fe17944f94b2b840a07222d1c3b1001d041e2d18b2b0ebe041a595c37b06760b6c3d28a9500a6057472c41078ee6041a168cdf10cee3ae478d41078676168c1bd875d05a2082c3f58dcd1dc63aac0838a5704720fea168c2d10d360cec2d1837b154a0bac057828503a208e403c86e91dba376c26c87630ec2102c6f888d51d0d0b46168837b1a710b461bd833b0ec60b422d1c37b06762f7455282eb0166028436b8a951bc61d743b18b2a85a3168c60083f305a208b433c8f150e5930060bf83c91e41168e1fd83f5045a168c33c4bdd86f60cec176877306f601ec06181590ebe2f74029869b07952f761bd833b0ebe0bb46bd80c3079639740294b2b83be3de2292c5690ac6112c2cc44d5831a2caa03dc33b00fa136426784d509b623646b8807b0eba0dec1758ccd03a201e47a8840b0a8a011c2278df117ba149400789770f4e06ac68783f497bb0cec1bd82eb199a08e42cb87610f4e0fcc1c68a1313ca29f44f9407b80fa136446c8a1080f301e403d407d867623446d08e6280f701f403d800e96eb0c744d14af18e321c5c0074975989e15a2453c7a714660fd242fc449117916fe1998b9e805b16fc331860b0b9e03bc016484b8a8a152420e8841817e01a2413c58d17f50ea61d4884113710ea61d4898d0ec626da1d4c8a7075226d45bf89b30ebe26da1d4cb7515e226a44db875f0ec61d7421489b90752269472f872990be2fba1d4c9b70ec61d744dc84290ebe397c4ba89b70ec626343ae89b9104e25d44db8763131a1d744dc84290ebe26cc57889a90e621ca447588a908f60ea444d884b061a20843a28b970e12177c21689ad03d603242b185890cf215ac49186830d3e20644a04bd18f3a182c3cb4af195e22dd64d58761136d2bc64db87630eba10a453e89b88183012429d801701812b1e6238c7894ab1b6c470485d8386085242ac0c90cc51ca642089b912ea1ca4515891f134e02f469f81db1b5a26dc3b187611c12263446a8b10909f02f4422c58f188521063ae89b690771a947a248319a1a381426b8d74837726e43b389aa8087010c5d780e715e206040dd40979e9e00ec105809714aa0624189401b99da186c30c801a853b1e1c14e878a84430d0411044998ade18b221dc98b16da25ea049c69315da10ec2334085878a003a01ecee713b500de26c85448027352c5ee8bca802306742bd8630801f0044009800f108a12645ba800f0026004401e803710a900f600780750022004c5e88085106200f43778092807b00f43c44085802600440078bd100ea006c4278ac70109206601f84be810b30044208013001e0044538883b1032217453e808490333004420878b0bbe3c7200dc01b1032341c42a8329180221040fb8c9698eb163463f4c018022004c0078ca080370044009800f0036328442042e185020b8224cc75d108101462fa80510aa6100c24c401b80362dd201ec38d072e31d200dcbd10026004403a800f1a5e213c5638011001e004c600801b007a01d442f86810df620c2600cd0710aa004c008800f18020e546544c019802323a697cd0710aa0e5c6978c8f906229c46474d2f9a0e21541cb80130022003c600801b0ebe2dfc41d4c018022004c007803d00ea1a7c42f867a84eb09d41214037806e3002683cd07180134b62f487809a0f00440078013006e2dd25a6c2db0d522d32048c52b012132462b58544991f1d7c41d40858ed6021263ac317109d29860c58a6101e5304e2c3844b0acd2ee626884d70c912dbe54a80bf11e128be51786db13b9038607280e11e5a00e23dfc675054e1c643df4b598abe062c78b4b4b9e523c5c0c585648e7b1b2c39e4b479ad219f2537ca6f17de03946ea403b812e1144105869b1e2a3d3c6af803b168635747804b3f91f61d9c48b4b1b8bd617844c5876712f92bbe2fa8af8955b0d8c7b24a9b944e17944fd4a99935a25fc496831d132d24664d6894b123224b2492c92b1356252448cc327167d1d5e2028c9088ab11546d880830ead10a621489251d0922462978f028eaf1c5c3ab4621882a111446c86208f3724a44f18aef13511d1649282fc8ceb0a9c5564621991e3db230ec08305b90dbe1b7835c81d703ac60985628b7f182c321459389e209aa256c6f10eca287a245c2071a5906e60ad817b037111d62b28561031611d223dcb471d0a1e2223acd6d01e2152400b85d5084d10c60f0806888230064185c1c317290bce36d8b0e84ef10c421a8a3e833316e40cc41e7941215f47be8890823b13fc256411787ae0f6415c8d0681fb1e3404b83b514a9038e2228415090d037e0348a671695031602183410a4a037416d8e13123201d40d380df00c60a1413b828303ba3d041fd8ea70312164408c80c51ace038c33a84751e8d038e24387451179037e02180dd05b60d047098919040a037c0d38ab70a4a01a40f380e31d96111420a848701fa39fc1fd818902be046207ec7451c19038e1a080ad1f19037e03280670a5a079c20f88471e4a121a06ec0df0b22))) (q (q (ReplayFast.packedGroup 6 0x36f46e18581195225ba6e1cdbb1b7a1b343688a2314321b543638dc3140e1a146e9888708423cf26e9ca070d0a160c79e4dc38d9a1b443b28ed29b7b1b444ee4dbb8da227b43b589fb14321b345118aef0eca289a2a7c0bb0b9e153a694c9fb140e17844f64639953634a218ac787062a18e2628c1b118a136e67958a269a5b34b44ab4bb9940e26dc0ce8936910707640e442a587f60a941fa472b910634c403c43e99c62398209ac13500f10a8e56880b305d902866dc8da106ee0c3c54e83e9054636943078dcd1a6208b43cb8bb90eca1cac4888eb901420bba6dcc30f07e60a8c175822d1b65365626d83f507e6057414080688a43154431285e11b2a38b2260c4c10a410a961528db29b6301ec7ba4d958ece27e26c5c0bd1cf135d60c68f2097db28045f68a089a5b256c1cb8970963725fc58d897a99d30fec1f9817f19d1347e0af828305d20e1262fc081035618346bb4c3f944626dc49b8a071a5e272a606cde50c8d0d36102834c980b124c6c54575923a15d44b0488f86220c3c4478015042d17462e88a329703019c03185d91c9d11d62b0856508ea062c6b6854a96bb020403f872e81d326ac1ca8994814f029c03c403981d200e25a3cc5f13e52cde15882a30ea129860d987a907f51d1e03f8efa8c7b1a8c77c415b876e0c3c0ad860f0f2e373c38d8911042e06ac0e183f91c962cdc3a385cb0c91056e1db8a9d05a63a3c57c8c0d07e6182c31e863b02b618d43028a61108e325c68d4b3985a60ee41fc43eb8ea60fac3a74b3584fe36941874af985a638524a7c951127e18544a749c79392271c14a8b7e879b2ce41e6864501020b7a567c02118c6289449c89cd12aa00fc5e583ab0a32041401181971ba5227e08485df113e301446a4a598b9a2b3a517c39107260d846e149d5968e19da4e9c37b134f1e9c3c0499192c22cd42f5876712e1249600c8a58913f24642f28924878309f416e40c385ba1d4a01ec3c113ba257c01e811113a226444e9889f13be1794061837106f638aa061c99113a6227c4ef83c1007a04444e885e513ae030c57c89da92f316d42d240c39322274c44f89df078200f408889d10bca1a0c4eb89d513ba257c36d86a50d4625144dd875f018627644d38b231a2a2b5c3d28979139e07ac3c0832f1dc6351476a8dbc932327743ae83c113ae27744af89df145e26441b8837b1a3d26464af803d13ba27544c88b5d134e0f0406189d696bb1e9c19782eb0ca20784696499192be27741e089d7145e277c01e868313aa25e44c8875f13b22c8c69d8944945f1d7c762499192f2203c4d344258172109201ec03d1321266e1c68820932327741e089d7134e1d74061c9df0ebe1d8c76280c2924f1e8c2f48f030f0214bc63b489f8eba2772212c33305d9030e4498990807b0f044eb89d513ba257c01e875d0ebe1d5c63e86570cb2277c4ec894503b21a2c5918ad712f207ac1978ee3062602a40648ea30832105454b89bb0202249a01ec9dd0782275c4ea86d10db600f4212876113a21d743b180c313bd10964af89dd13aa1b9c3728a970da20f044eb86db007a276c4ec8a2f0d8e10940ef8655008a2c1c21687370a1a121c44f442593b60dec72582eb12f20cec3ae876313350f0621289db13ba0f044e9875d0ebe1d845ae89de878310944ee875d0ebe1d843b189df1e3227444c88893134e030e4ee87a712be1e245b6838d1cf6273c1e0832f1dc616fc0d888830185205e1cb8a7c816702cc03c47578dce205a212c9d513ba257c34b86db14aa3bd421287a30bd21e041bd8c770e532ad47814425884a269c4ee89d30eba1d8c4ef899115c230fa308c46d1c4910964ea895f0d2e277436d865903b229544a286571dea1e943b0837b0ec61d743c089df09ae176454b8161124e3b8c19689790eae39ec21287291701183e30786109ae310c41754d6987ea0fec15280948c2318440074d678a0a062c0074b4984161a7c52b8b489abf0cc47c54c8b8206041404d80aa8e5b00545728c8b0a0e1cb26aec18d001d32ee65d89b89a73020404183cc80270b143498b270d8e004a30dc61b001d34be28e8010816b02d403c4d299cc22862687cda507f1339e72e81b68e1b1c341d18788988f1ea47444b038ed612ac3624a1d87760ee46834275884236520e7c1cf04ea3a6a168c4510ac21824075425780ce095c67e835c81d715945ac85608013311c2b58009120a1a5c77a80691bfa32a44454009988e15ac16886990d36222c1f78ca910a2019c0f080090ed61db45e6841b143a02dc58180eb05de0d1c09f8d28943b01e412c8ce690a3358c6dc4009943a311c168869907de222c34d806703c2197c004841b10a223c42ad84a905de0bc43b8834704f2198c18481c91be521460338c47111615ac05b854300f2339c0e3825510a2114c16f800f19db18342b1817d0c8921462b086810c16214250ec56b188e0b4434c83ef0c9e19446768545143a02dc6be84db04f6339c03c8df108161584280c501095d339e0e482110ce61594673856085a3311c2b58dfd11160fbc6548ccf0daa33b405b82d10c16198c2b08df108a607646dd865d00ce150c16f86450c8605f43d081b499db15246c08d7c999f196432b81e1084601a2654c0bf0b9e1522168c56b188e37f444582d100f20764568865d0846328433b867908a6) (ReplayFast.packedGroup 6 0x195c78786ea849f1a640884013944e1ec45128a0912e2093c4e689b914261d7c14f80131d9e277c25f854d017e1a4c5338b1f12a9004e509851d0af2369c0098939007a156625f8d32853f277c25f842318ee1e0467c80bf14cd093e4b887b1142600f421084bf0a9a02fc5338a770f01052615e8cc107221bdc127829e822f365c2ac831080b31a5401f814900b2015c69687890f16309408b8c33007e1a5402b82cb19ee28ea696c695007e0e941ca83a3180e0b2c67bc7dd119a08a40a6c1bf004505260a4814d020933263c38b6d1486177c4b08c3d12ad32f6141815f00d132ee03f8db298eb107c246463599e218d2244c42d091131862698484989f02f43834c19833a0c9c0814a3f8a5e172c63c40d181a2033451f43fb87e60fec609c17f07ca06da349c69319752eae2f2857b057e1d140cc8baa97e327e437989f69787032454e4b359d9e286a539ca1914461bc450f495b9da6286249dc97f14122fac52148738c12003a431c3b7066e06cc6278b3507e921261cc8bc28e8b17ec3ea8a6918c11c1e17781e114e60bb237fc9b7135e10bc4ad41bb8bc217ac0dd46fd8be617dc3ec442f885e12fe59e8381097d10be21784e794ce139605f838319ed10be27280a9017a248c217865f0cae072c0ef82e705d225043c0875d075210f44d287c10d461ec221ec101087a2c02217c4e5017a248c05f80a90ec62634454886311d6103421184210836150463b8069134a01e43b0875d03c21d5c17581bd135626e434183a90afe0cc44a0803f1796040423384e7019210b42b289a9085e29f40668c1889cb1d8c45488630a9215342b5840d0846108420d8c77134a1d743af82f11372072c0ef81d90ca6250404c83a90d2a3964491803f17962c04466846703d60a3c216867d1362042472f8cc903e2139225fcb3d03c212fc178450f8836197a25fcb3d03c2175c53385430cbd0a6e2f185b70a1e18aa039c0670dca01ca04ec96f123a256c4ab809d12c20c74439409d8eba256c14d896d12761a4404e891d12ae3bfc46f889d12e234b47428d890e0e1bbc37f86fd12ca1e2c2fd85df00e2200c25f895d007e1e641368022897f112c6098cbd0d010a6e04e8045123a255c4ad8eff12761d744b88e850e0e259414d857f12ba257c225869d18e90a6e4ab86ef12b625c4696873111be227418685fb17de257401f86950e8a07ac14d8849097d1d163a288738ec62562383ccb312b502764b1870712ae24743b38971013a256a383c95b12c61d9c4b88e851a5a24745f8876b0ad6258437789630ece25c433089571dfe24ec46f8857113a25ac5fa87090e0e2fbc4ae803f0d2a1e2c1368c2514d21f143ef8825033a302c08283d90a2e21ca5f8c96312c224ec4ab895b1dfe1d9c4b88e850dde34b448e8e6317e2256c4b189610ece25c446f889d007e15fc3b5896b0e121c1c3c585df184a158c77787de9cc71d9c7314e858f0634b43c441cf840a073a45ac1dd0485131e2638d43116935de4428c468c97182c2b0864b1aed39ee0d5800e812b06ac1fa83f906ee025273cc671061d398e3b58bf49cc317dc06885549aa318246a8490d8c1a243272cc333199938ce032852f09ae31e230dc6190c3535063d482db0a6235026e2c33b05b60edc5588abb03060c3c0d58dc483fb0e340fe8cca8cf71a7c105867a9c5b00fc5ce4e2b8e2e217a5f3c79f17cd378e03e8ab1066a201c69880ef01da003c22684170fe137663a88b770e5d21a619c88689b7f134c29940e188a2114c070486981ce21a2692c41d0a950ed61d983b5001d32b66ec85be8fe71ea46d083f507e606c416c80688307183c3cb40a58e2a1a5c5e4879f1aaa2cdc42e401786ca28f419783ad0fe60c3c00b835d0552071c7b38838802f005c0c18de2802f02940c1801695771e8455d470b8b02114c2b0416f82de1c2c6564a5794ae0c3a683c589147117ee2fd8d24844306cc3d482209737177c52040f3831203ca0f1c1c303c5024e193803f01262e6c3cc42e385be020427d82e2989f06cc19b83f889e713cc14987d4988f351461e8207189d1bb616d879f076e2a74376886702fa36fa376c3b7066a0fca367c2db0a621aa45a687590d9e1b6c3718a950dda311c0d8850917a60fdc1598d069c532a7c36d8a3317921e040ee85e89c4b00f44d0884f12b1385637f83990f11384e2f88cc70c5903f634d80fd17f138362c580429be31b546674b4f8176299c32b842308362d3c0344b2b8cb2333c0f080bf0a92175c6c2877083a7074c5954de58b06358267ac4151ea1310e0ec80789823310c2e680bb1046299c4288b4f9e9a02c244fc0390c6b04bc053463385be13e45a745018b0211444118b910ac2172c28042cf8b96358c3198635059d21ee503851d144520a63c1889e86370c6c6084117864e045a2bac57512d1188600c86208e8b0bd43a245718d162c8a0a0c579105104f62b8887a816f173467a4079816e01e2099c13300f104be0978078826f04dc03c40ed81da01e2056c0ad00f102c60588078815f02bc03c40a3814601e204cc09900f1005e00b813c802b00540a04de3802a04f2078c01501e103ce00a80f28757288c1d589529bab254c58089ca9ba7288c4a989b707570eac4e54dc3926e254c08089ca9b7b111c2c58566981b173c6448159181936ee6dd86d10daa)) (q (ReplayFast.packedGroup 6 0x220248ac0b911b600f446f890300ab1a9c02a46cf9a821b3c3708a328c1f183c4754881868224522b8c08d011e15c2380c08d011e1a2458f460f81fa36ba2b8c6f90d0a1cea265c22111d5089602188e301fa022404584ca8087237c02180b911b600f41128d8a8087010c05c88db01fa0224045857111ad17ae47e85e10bd62cfa2b8c9031a263af227ec33109f9010e05c88db01fa15ac02188d70afa15fc2bb88ff11e623bc47b890d1aa2003c5db838d076a36bc47540438172236c02188f70ade15c447f40438ad602e446d83311aee23fc5e08579008503f605c88db063203f447f860f11d60cac18f88d711c61c042b5856f0af223dc021c04311dd1c0630788eb063e238c380891711be0cac46b888111ee16fc6a283c31bfe1d745d889dc91031c0459f80fd11fe022c0478cb48e0303f447f808b011e330430788eb11be0c7c471832b11ae03f418c80b911b601bc036806b009e012c0268d45041621f438086891c1a23ba380c06b00da0134037804b009e02e446d860f11d60c7c471832b11ae237c6a2820b10fa07ac2df838d01fa23fc56b890b10423a6a307c60f122519ee0ef8af88c1f0c6446f837b05d602e446d822580de01b4035804f009601340ef887881fb0c6405c88db01fa238c192831f11be235c47581b3044a0b6c3d482211d0a0e346d0852f0c1e245c33d8a870c9119ee26d8b170f11183e29787a916720eec307800f0c92136c5f34225950a243c11286f31c22242a112c0b911b60374477868f189903f61128319011a023c44088d70656237c475867b0e02243c07e873a8f1b1b944e947018172236c54789128cf702e446d86ef0f1a243c16d8b4d11de011c33d86830d122adc483467b8172236c3c6890f0dde2d344778a77122e0224037806d00d6013c025808f009a318c234840d085a19ec43e8701121631cc43c4a8f8f520b6c57c837b03b62b542f481b1152a274a3c6c0b911b61bbc53b891701fa1e3253bc7a1076e122c0c148819102237a3c6c6ef0172236c044808f0df2241c10586810f1a10b4350846911dd03f605c88db0d0a03f2440c0b911b615c647984a1817a1282112c3190172236c11288eb06560c7c46b88e311be35dc47b8e9911e6128669f81db1b5908962b583190172236c11288ef0afe235c47988df0942343465485cb1c0d08962b580b911b6237c4798a8f00f902e6112832306520cb446f88e311d6235c53b88f7017215ac2b9856f1d3223cc47788ff1836396205cca7711ee2a14045808f0172318447f40b980d601b4026806f0096013c05c887d150a29dc47b8e11110238e44778225065a235c19488eb150a01ac036804d00de012c02780b910fa15c458a890f0bbe2a9a2b8ca8500d601b4026806f0096013c05c887d0d1615c253bc225065a235c19188e311be0c6405c821d1a8a29dc0e18ea512250896112891297bf334c08145718df23132112ca8500d601b4026806f0096013c05c887d0ec61d7c47388810e02089444988ea844b2a14026806f009e01b4025806b11be1d7c44080b910fa15c4471868b044a2be61bd8e48950b245c47dc75d1225056e197815b1182183c0d98af890b717947484449883615621f5c4130a8902e6026806f009e01b4025806b017221e2112c1cb17bd02e611288ef0d2a02e40e58bdf07d6245c05c831906460ca419688df11c623ac46b81e103b22a746cc843f152e3464007849d08323c8a1f5c22511de1a54026806f009e01b4025806b1c2222041f5890f0de631321f5c22511de1a5405c81cb17be1a5c05c831906460ca419688df11c623ac46b81e103b210fc54b8af1156a1b7433b83eb0cae0bb420280ae844b087405c8449044a1a6445e867d15e21c5438c891710ba23ec47b885b11e523ee077871f11e508960e5890f0d321a4404680890cfa07ac11244498172072c22488fb121e1a44046808917be089418c8323065207ac47188eb076a0c3a47dc8f3185e211c210844b11ee111421686990172087442d8917150a070c5d380b30a9615342b581570aae0324053485b9bfa15ac2c688ff0bd623f205cc0b911bd1d5e3b788fa8173244c752885b0eae0134037804f00da012c03580b910f13a9618c832905d60dec47540b981520224045810511ae02e4533865f0cb21034341869918c5216e42d88d7065a3a9242dc85b11d60ca46438ee090b70cf417747578eae0c641918329065a238c47588d705de2f0447f8e99094223dc42d88ee8eaf0134037804f00da012c0358ea5094223bc489887900121a6405c875701bd12862bf84a09d4b244c1788ea386be0dec77088ea9c231d7c4894c1b9b42172c20e8546978315e42be856f11e623bc70888d68997034c08144ab8d9a306c389876b0d8a132c2558bc09c23384447b4e9b8ed623ea74cc577094323cc05e88d684bb097425086c49d1322dc5b688b2839b0a440e64e85867a298216ac2d500d12a360348d631519398e42386df1b1938e63468e389cbf00e40074da78b0224326c4c6890db134ce3528d0891830cdc1db8e8f0f2e1c6c4604d2d8a3a2d8a67cc765121533de3b28916998323dc630c5eb0c5d309648b8b1f8df21cea07ec90301fa241a233c69508cd29de6a2802b173d1bae34b811081e3290427a818b01e11a4e2c18e051852152c443804500f201a42218c60853f) (ReplayFast.packedGroup 6 0x1f56021802f0fa91f1601780430f891f3e01780430f9d01c6017804300e11f4602187d080b7010c02d47cd80861f32420c04314911f2602187c883f3010c0fc41bb935a06ec4d447f59d8e1e223abc41b026a333a346c68d0db11c2e5da894c81e70c4c079830e8e03358c4208d648b5716ac2a2464b9ac61634425460f9ac632222d5ce33084d119e2b689ca86fb16d45824307843217945f842479622266210dc591017a34ac6928da08113086c1bb8088843700f42c880bd1a4a2a5a044cd2b007901be3ae898a806b1824306800e805f00bc46740318c121c2a017c02f115222bc04488c3117e00c401a8c2f00de232c3d289050d2e28cc04bcedb0f020b6459e406f806222ec04488c3117e22bc01a8c2f043622b2035c68f15b900d601888bb117e1b6c46586d1118e1d8445b875d1026234a018c8bf005e22a44578089118600c43d387610b9a1d7445b88d31c1e01ac3c086db0dca299c628856b006901ae45f88af005e22a43ae88d30ec222dc2e6803114660df41bf842310a2324401ac581199622ca019c3a114f900be01788a1063e00cc018806e805f00bc469875d119d00be457802f006200d404b889900d622cc12388bb0b020c1c44b85ab115a04042bf80a915f6119a2d5c8af0b02243404488c3089629046a885df0b56003a183c8af0b02243404488c315fe2f846a2889c848f01ac45980891186091c2bc857d115a2f9444b4247812e22641948307048e225a183c06b1166025c44c83290112230c019802f006a22fc5f288ad0d2a0c1c0e58aed08ce232c2068cbe860f00cc0178695044d025e04488c3117e3d3c3778097112e21a41834097917e025c2a8808911863d3c377830791263a243b788a4812f0cac04488c304161a6c78a88af1166025c01d83071aea158c2c08247117517ae16d869f1c5115c616c85e8899710fc57887f484371a3c10d4465876e39e43cb43038f42056c43142cf866e0edc5cf4247805e00c42be8bb2844b18645f1421b88ba15e45c340fd8c1230f205cc3391109023e3538d60811b0cec24d86a503be0de452d408b8dba2da2044c89d119e22fc6bc86850d16232c52a889880df0c0c5658397114a1da4469406d97fa077459e406b917e31042bb8897115e15cc456856b084228d444e404f9cca273a026c99112c9012e3548d08803f010c00f802f1495010e026804f00d601b4037804b10f201bc036806b009e012c026808d121e010c43e86850112242c62686f919ed0226046890f00d601b4026806f0096013c021887d0d0a2afc1124043808602e446d8f7511bd010e46f80fd0172236c02188eb0676126c7518912808708940f5804311c603f40448b3111cd0226044890b0da2244a044c0b911b6077c363808d121e03f4044808b011e086c483869b11b23d1426c88d70012344c254421b8d0a294a046c08d0db6244a046c46511d6091c05c88db0d4a089402180fd011a022c16789171626086a167c465154d086e3ce8b3703061c54167821a88cb091c47980b911b61a943d482db153e244c17fc6db14662962123c8fb048e1e944894247848e244a167c1c30cb1091e05c88db0d4a1b6c6728ab5044a02e446d82db16ee34244888ce511fe3b6c51985c917a617ac55488f6844b02e446d806f00da01ac027804b009a091c112869b10f10896479875711fe089446b8903156e244a112c8f3122a23bc2bf88fb048e089447b875711fe010c47180fd0112022c0478581020a040c05480c90cc6159417f8563122e10b4229860d0742119400788e7081a0b3c2a342ff8cc6158c5438916848f0bfc307891511de091c2bf88d711e615ac035806d009a01bc025804f10fa089447b875711fe06cc2b8860b0cc6132c6a38e8f01ca14a400745718172236c1a081b3122e15c448782db14c210dc5198912886f172c62e42ff922a23bc123857f11ae15ac035806d009a01bc025804f10fa1a2411288f70eae23fc02188e3011a023c17f890f086e23ac0d98c2509971e84325443780862a1447142ff871a02e446d8221150a23aa123c06b00da0134037804b009e21f402188e3086e243c2658701122e1da447382ff071a0e3c12388ea85ff010c471875711fe1c0448b822511ee182c48a88ef0d12023c04480fd08d210b456082fe8e0310dc487875711fe02e446d806f00da01ac027804b009a2a3c47587a9048e0e34538890b0f121bbc68486cd10f1091e48a875711fe02e446d822105b6011c123833b11bd132e035806d009a01bc025804f10fa10dc48780b911b61a9443c4437922a23bc3448c4d0e021bc467c8916844b01bc036806b009e012c0268879122a23bc2b9875711fe02e446d8089011e089446b843708d21a243478907121e380c65786ef122e1e24547838d099510de05c88db085a10dc6f48906956f163c60847578bd61d5a47ec4bf0a9a108c63b82f08eaf245447785790086238c05c88db0112023c47e8903156e10b423486890d1e241c4878e03195e1bbc48b8a430bca1d5c4734ab7922a23bc2bc88fd0bbe240c047808b0c6216d405c88db00de01b4035804f009601346f4887d0d12318c20688f311ee03f4044808b0ac216142a68d1311ad17ae2b785ea954f23ac547c04311c603f454748fb91d6010c47180fd11f6245c547c3971b5d2a161c788e7072e1da448b488185b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec48e87690dd22562361c05f0079139653384e500790d6612785e1069e18b40ce83590ec62484096875d12710d662f0862d031e1694091835907a219063ae85ad92e21d8c5de44b98eba25c21acc03d097e156405e842311fa31dc0f08eb0869f0d3c01e83590b9a093c2cd87570eba2f721a7c34f007a0d642e6875d1426093c2cd8bdd0ec639ba1a7c03d06b217344b3875d1426093c2cd8bdd167a175463b82d90f4a1d8c695899919d20cbc1a7435992ce093c2cd803d0b5a0d6432084b90dc22a5405f85490ab639c42a685830d8512e63ae86d7007a15442ef8bdd09721e9c2a2864309b218cc23685608daf259c3ae8a13141e00f43a589811dc602fc36b474b8eba284c3c5875d14260e843b189988c831d2c4b3803d06b216b43ae8a130eae2dbc4ff87630c811d5e3ae8a130ebe3dda36bc6d71ef51d2e4b3803d06b2382c2d6824f0b361d2c3ae85df007a15445ee84b91912151448685611aae1014322846d18051d2e12785df007a0d644b38e0b0aa216b42cd875d0ee62f7425c8c890ac6191c0be8d6e86b3093c2cd8359168e1baa1acc76306b21bae3ae8a128dd33984195819d110a0f6c44e83dc8cdf0654442435993ca16b44b3803d0ebe1dec50686eb06b219bc05f8a95178919be4b385ad0ef61bac497875f007a153433782f109b20a14374874b0c9627fc3208ee31dd11d2e4e18c031a2a00642028a0b192e1a7c59246eb807a02f472a854d05e23944361cc030cb70a1400c81e48b5b16b432d466f8eba284c4b38aa51cdd16b6127859b0eba284c2d68b4712ce1d8c4e98e6e8b5b1d74509875f141a259c3b1803d1c16196c4e985811c8215142d685df0ac2101433787a3016e16aa337cb7f141d16b64d7875d0b5a284a32dc24f0ebe28343ae8a1312ce1d8c2cd89ff17ba19041bd87810f4a2f12320c24f0c6f266457089ae8a8f16442a3424f849e1d8431b824f091e258c4f9865b08ef00f425f85450a9a02fc667865f03c20764174806900f21e0426e8b910e9611dc32084f908b5196e12789630c6e00f44f984bf0ec626542108423137e31dc3af8781184227dc32d806903c223f417580bd0a8224ac2bf866f13f22efc5bf897d065e03a2337c03d11fa02f4054876317921e943d18a551051196e4f9824f007a258c25f842318ee1d7c4fb863718421e0421089bf08361d8c4ca8143017e0e2c17681df03b2194c4a486950cb61e943d1842f01d227c4096889314e2299437789f51c1618d433b867917c20d1a32dc9f710e227e45f88ae319462dfc60b84eb10d118de127803d0ec2258c4f984e7897e139a2d6c12d13310d3e5888980849f27ec247824f0b5a28443b58a1f0ece25bc01e86370b521aec42386dd017e2f1c32a84a905e226841af834e8c6f1d9c3c48a268b5b00f4508896f0b5a18dc6c245ad8b5a093c3b38a27007a28444b785b30ed632e450f81d90cb6195c37585a90f11196e67187568b5b093c2ef85ac8c6f078465c45ad8ece38ea127c767144e28444b7803d0b5a196c3b78d7f09020cbc468824f0b8236140f08e4a849f00f465c8ccf03c2338c375824f00d2151426e86371155196e3b7838d007a35fc240832f11a232e440381e117d236142d945ad8b5a1d9c508876b143e25bc513865b108e16a43c3465b8cb600f22d6c767144e28444b7803d0b5a196e03280bf178e1dbc32a855b1afd16b62ef8767144e00f4508896f108e0e343b3876f1afe1204197880717d216cc2dd805d0f56365224bc76313290a5e57184eb16fe05dc3c1803d0cde0a5c3e288631056125c2cd8cd907be12e42d68a670286196c420466f8d8e1bcc35f465b849a1d8c7c145ad90ea160443644b997ba16044f243df93da16045034025897200921c5c0bf11f9022e0ef8331011633fa1adc6dd0cb50d66497857713c90d5e0698100868b1e7c3bf426183fe087c3ec41d382b202ec1a28d6882ab114c228815500f202fc45f81d90f2a197432f807f0ce61b5444183591d6d0556229845103a60984790869b02aa03b473e855d0e0e152c1a384230ca6156a0aac45103a60984053835b02aa15340ab85ad027d05560e9845308a2108c0aa866e84c333c473a41d388a607646d5879505e223f41ef807f031206341ab838b0ac619bc2b585810b0a09840e9888304220d1a130c063089610b413086c31eea2f2432c86831bf522fe03c85410f2a06240c685628f2b003c03b82ab110519be03481e108a20bbc17884a911fa156c13c82871eea333c65c86730cde3a3458187711be61e541a38585117739f42b14155814e055409782f10ca63c8245bc7bd0fb122ce54c89e2915f09a4165419f8f6a1f2202cc7d50f91010e021819e805f00bc02180588dfb00bc02186fc81a300bc02180d0915b00bc0218caa8e8b00bc02187449153010c0178baa914b010c0178c0489e7010c01784f2803b00bc021801c9143010c556489d805e28ba13bc02f008609da2d3c043005e169a028c043005e014240cc02f0086206218dc043005e0c6a44cc043005e3d2206ac02f0086035244bc02f00863bc23e5c0430f952216017804314b90b2e01782ca8fbf010c01787de825300bc021812890fb00bc0218a6890f300bc0218c0690d3010c0178b8e8a2b00bc28a47bd805e1ef23dac02f0f69218e017804314751f6601780430fb1) (q (ReplayFast.packedGroup 6 0x1b1c21080870c5e10b428684870d461a645748dbb14e50d5e4b78a11007a0cbc46886d5108e287c5118d49161a2f0c513434f83be254a138c24f0b3604c401e85831a5227b42c881530b6a14fc02e8271140e2ee424c4271826225bc6858b84847b02fc75f806882a704c401e8a1112de054c210824f091e09c40328067069e076434989ed047a01e45508b91085a11e44288087140d08f64b78067007a28440a984210b360d3c0ec869313da15342a585b50b9615ac5038d290b4a021c586812304790d3e01e8a6d142109c60988a11007a1084127848f0cbe00f4508896f02a610840f081d900d21a4c05f888713da15342b5858d02ae281c0438b0d047b10b40648b91014d054e0ef86a717f9053e1c98ba28263123c01e834f029e04c421081530f8225920a9c4e708ed04c61a78131007a123c2738477084631dc13884bf0eba1d7c20d8763029e054c4e987a50dae265c197893a82a704c41a7803d091e139c23b842318ee1d743af841b081a054c0a7842f06ae28844e68a09109e2964512868f06e6077c7ba8c7d07160bac1788a1b166a01a411e80790a821b64583828913de10b412a8e170ac10dce4e68a250d1e24e41958c77007a255401f879915da072c0df838b05e201a40548267159d0d5e01e8131069e10bc24784e708ee108c63b875f0ec6054c0a7824f06ae29645018997072a224c09686bb0b420d521abc03d09ce1d7423b842318ee09c43d8884f085e1d7c20d840d0ec6271c1ab86ef0e4e3dd44a7869506e601a40f088fd068601e4573842d101a24cc49a4373909e106c654838b0b02072c3298b950cee07ac2168b0116be24a21abc7870bbe2db401e842f112612fc3b18477132611ec4cb8f8308463224319890d1c4504c60a7803d12ca17341ab875f0eba25c41b9878114b21d8c3d38bf502610dce127834f007a053c4b285cd0ebe25ac24884950eba25c44ae885714ce1b9436d814312da2fd434783730dfe1e9c14b8c5086e7093c1618e150bf622921abc35712ba1dec01e814f12ca17341a7824f0eba25c43b1845b097600f42e68a3306fe108c1b986570a9a16046a185750d3601ca25dc75d167612ea22dc03d0bbe17d44b08c890b02158c0af8c5a86e700f4033806510a10d5e0a78965069e093c3af87631c4a00f455b875d08b633244b84153869e00f40a9895d029e25942bf891d0eba25c455b824f0ebe1d8c22d8cc91c4909ce0648b9682a715ac01e84bf1a1a208c2a2854911160fbc0048423017e01e463b8a6700d2333c0ec8a590d620bac3198eab047a33b41448d6f04aa21ca0a7c34f091e00f4312814f0ade15e40a98a2d1116257425f8e0a82a700f42b5842117f6152c59e84bf1d8239cc4b080b108862e420a7c153091e093c1a7814f06e6123c127834f02a6053c5c4848f049e0d3c0a9814f04e61ad43ae85ad0f4a0d5a25cc53b0cad09ce0a9848f049e0d3c0a7875f04e61b6c36183738bca12e2139c24f091e0d3c0a9814f007a1d7c4b582730f02175459e875d12e217941b9878708b725c45fa86971a9d0dce312803d1542196413e8edb15c625b2139c153091e093c1a7814f12c200f4139842314661d744b885e5097509ce312827314660dcc3be803d060f153468f865e84e700f403285d518d613742a685450b0a195c6a18c5b00e61a9422d88ab09f215a20a7c03d029e1904138c03d049b12fc272414f807a12fc312859b09ce1d8c23b840d0842108c20d875f0eba1ba4705814f0f4a1b5c03e832f049a09c4347851d08d609cc49c803f12a909ce2cd85e5060e1e1a138ca25060e261a126c9c918023e044e6414f807a12fc70587770eba1d7c27387630c4a10bc3d88a5512361d5c0a78c01139a04b44c7414f8042189434a877f1442268c49c819d007e20345e58c19020a10b408980c90152026c2b285df05e2053c0e5824d057e0d8413882728eff179414e878b15c204245798921179222a47b8475792aa2b8449f474b90a62bc4634800e8dd300f43ae876313de23544c986e9025a10ba374c75d13de1d7c4f487a515c627aa273c4e70079139627287808daf00f41bd8aa518860baa25dc3730dd10d663518bfc82a7093c2f08625069e123c01e83590dfe054c25d86d10db61b0e4b5896d15c612e225dc48f069e189412785e1007a0d6437f815309760d7c1b58a3312b2108c2ea84dd0eba14344b88cdf0f0e167c377835304961aec362896a8977123c1a78625049e178401e83590dfe054c25d8857049e00f43d2875d0ebe1d8c3c0897112d625642da8b3d0f162f6c2488c1504ce21a225dc5e10eba1d7c1abc97117ea1e1a0a9c551007a12fc1bd875d0ebe13943c0876308ee1e942108423083601f469585970a9202a403c8153043227344aa893906ae262a1acc34f091e00f41ac84bb0c8331dc21186e508ed12ee12783d10bc219021acc24f06b216e425d85b50bc218941a7848f007a1d7c3a586c714ce1b6c272885712d625b4249875712ba1b0c05d891d033a1b5c31747578d1e05043378ada8e971d7c1e88551007a1e043b1875d0f622c3c374847714aa106c3a5889b0212396434b859716551d2e01e8b0f139a154c55e842d14363db45e486970e322bc40ec8ccf0cfa02cc44f82148dd32ef44b846d78ebe00f453386db09ca215c4b5896d0a3a33644ae89710d86) (ReplayFast.packedGroup 6 0x3ec05480bf00f201a40de809f024b3aac1988203047d027e2a8813102a6272c49b857f1112093c4c48b8501a616846388c6f013e1ef437e40fb83be3af42548989063a268206ac13112de284400381df0cbe04c4247896f1422001c0928a2311b228640a989cb0c4a093c6dd8a1f0926035407d803d07be151206ac96f1422049446c803d1b7629cc50f8a231432077c31284db1ac601746cf827b131203545238ad903d610b4441814881ab28444b788d91432077c4448e1f038212a44db80d5134104960ef86a50cb900be02e854c800f04c4508896f091e00f4003802f024a053c36f8270829f00f44b78a110a9a3afc6b14125807a02fc423865f03c2358c034852f09b900be003813112a6054c4e58a1112de00f4206841b024a00bc05480bd017e150403c8dc3126e211c0ec80c917922864406825318a900be0038125026225bc508803d084610343988153004e254c31289cb1112093c0a78937007e0cb45e5880d096e1384291882d105e20cc3ed81710952156c4d089b7033e099c36f8841179200bc0cb8a19144e040c42a8c54833f222401e860f00d227b40a18e6100b61f541c8826c82e3284401e841b0846254c4e5896f039607840ec8dd5119a183c0348099051e27b40a180ab1a221f520a7ca1112de00f42c7814f03c236b20a7c96f007a362c25482f10ab626240b889a106be26dc1c78c9315950496098896f142200f42118153139615ac2bf89371a1a313c05e8e6306660cf46b181e1179212a450a40078262254c0a989cb142225bc247803d1446001c092819f0846053c2b5857f126e313c05e8d8b067a12a41788989136e26841af886a829f04c44b78a11007a067c20d8423081a123c0a989cb12a6288c003812509da22240a780a9017a150403c8dc3126e06f4064803f065a30cc406842d0806159406889ec829f25bc01e82ef0952156c1788319134226dc1af814f058a21ac5d189890722362c3ec8937043e00fc4068b9d0cca2bb20cfc1311422054c24789cb12a6288c00381250cbe00f44b7838b049e067c177828d0b1e152a146c1310c4a070418c803d12de054c4e5838b09da288c4a9824f126e00fc619800d119a08a40df8e6110c61f74011826704e3358c2a641c1807a0f7c2a5400d8262054c4e5803f063213b44b7803d0e660b1423584690dfe0ffc012832f103626243ea8bff0019067e2768a2312a6272c5088889015202f405f8dc3126e1b54064803f065a287c6198105092216a437881690cc6218c3ec89ed103a087c0698b630e662e72092ca1112de00f40e581e103b2358c0a289370afe00fc4668733033d001e0988a2312a6054c4e58a1112de123c01e8007024a072c0f081d91ac6051449b857f007e233439a819f88d611a4206842d0a9a05265c88078824b1b1c0988a11007a197c211813112de284401e81530d8e197c2068953139604946d08e4b14be156c6958989015224dc6e1857f0192034c4f68565085a2032092c1311446254c4db8a11007a054c363865f083619643588131024a287c3b28a2711261db44d04125865212f4098815313962844444896f007a1b2c35c8125015202f403c8937001206f401f8799020a008c0cb87ed0f9904961948131111225bc12784a905e226841af814f02920d4c09288a4800f04c4508896f007a067c50f80070382197c5e686d51ac602fc2a641c1942225bc01e84230eda26843b28a2715d2392c5218988800f04c40cf8a1f1446254c0a989cb142222244b7848f007a072c0f081d91ac6051449b857f1baa2ba439c87370582143425b84e103821034211841b101a368403480790132100c0a18d0b000e07bc4c441c1807a153405f86d509ba01a20cfc1311446254c3128153142222244b7824f007a1254249849104e2072c0f081d91ac6051449b8dd50d7e1ce4651828d0382067c2a2854d07be02a40688dc2833f108c20d80690132050c0cf4271826228444b7803d04e20a5c5748a5f0cbd0a5e1388131007a0a5c4438372852f28444b7803d084600f414b806915d20d5e05f855a852f288c35f8ae90e72092c6d08f5484e3093c24a86b502a604c4508888912de00f477b82970846106c0348267050e09ec17880a9017a150403c8dc3126e09c40de8883131207ac0658dd50f6a1ff401142978d6a04c477b824f0922125451189530c4a054c4e58a1112de00f41c583730b02163c1ef86bf15d21ce46518e27052e0a3415b865d144e0d5c3d08989065e2aec31d846486e700f4098896f02a6272c1c58a2304e20dcc4c4438b8ae615fc4f68e05126d0dce0988953049e124c24a86b502a62844444896f0b3600f435f87391946390c1468a19146a24dc1ab89ed0a9602a42808dc300f2033c06581bd116d0d5e4a989cb126e00fc19188891cc2034c4528dc3028e040a138ca1112de00f45748e4b00ce21420a9c131142225bc01e842102a61b1c138858d06ae1a0c32886a30d321a9c51a8a23143236ec5398953008a287c484898915d22c1c725842d012109c60a986c7026228444b7824f0b36281c13883570d061a8c34c86a71b7629cc50f89531432288c5748e43148e18e44c481eb11b90d5e6b0803c84e304c45038153142200f4210896f049e166c2b585830b2227b46948271170a13f44a9835717720dcc3488a230a9a02fc4234373808a))) (q (q (ReplayFast.packedGroup 6 0x1a3c3448953144628640ef8129120a2f244c4884700f602fc4db8d3d09520bc402389a106be0e3c1eb82b7048607ac67040078262054c4e58a1112de093c01e800701aa003405f805912a600947ba884700f6026c5114025826201644a9800d0152093c0038a0701aa24dc012898902a6272c2bc8325008e28444b7859b143203fc067809e81ff286449b8a07060203fc0f58bb9011a2c745118639056e12b4343409f826200944c480d5126e0c940a989cb029e0034508888912de123c01e80cb0292027c2768666829f2d840fd8668829304c4012898901aa24dc065800d02a6272c0038a070af22844444896f049e123c01e8071107a027c335866705f607e4410849508022c64387409f885a027a02cc00d015204c40a989cb000e281c2bc80251312035449b8325142222244b7824f091e00f401f8101032a041406780cb033a016450c8c83149e10b40fa809f972209dc0de807880b3033c50389cb194e2844330805902920bec4108a2680b3272c01f821d064a37541148b5b04d21f1416588250a3a302a006c24f0262001c50380d5126e00944c48153139615e41928ca71112027c0a78199175205cc4a9803f001a28640ca8179038237541148b5b04d201620bcce1b17fe05ac067859f02f107060f981eb007e284444481490faa289c40d878716c61bbc6aa887a832b13a4270846882e728444b7803d03be0cec4db8afd0b6a153421184a913420bc41c7835f1001003609881531396001c5038579004a262406a8937064a087401f81f7149e2bdc1a38d6b1baa0c04114817303ea00341e888ae829f027c098824f000e281c06a8937004a26240a989cb0af20c9465389ed142225bc2cd85df09d616742f38a9b029e28640ca895303ee320c5908300832b011c49b8a071396077c19d89b7177230fc00886a5022619ac0f58243056e321c1ee414f939625bc3b4814f12a60cec61f8f6b19c1053e4f68937131208741a3814906020bf4064838d0ad2373c21688948293198450381eb03e6052204fc131049e001c50380d5126e00944c48153139615e41928ca7142225bc2cd82ef0396077c6ea895303d607dc0f988cd1432027c27585e7153605263e28825181621ec091c7151aa9027e17781df12a624dc50388890b3606645d4809f136e052415f80db8fca1f3204fc03d05de036c2a684230836027c3298da10545036e50385b50c5621ec48288d10bb503560988025131228444b7803d017a035418c8323069e0bba06ac007049e166c098815301b634a44f6896f007a02f44e58a070af228442478b0d010e0354064842d0dfe2e4419e88d11b56027c053854d024625e206ac13102a6001c503824f0b36036c0128989142232cc513817101a9036e4b7803d017a284465885851c16108c20d87070bb60cfc0b1815d004e076473e811a81ab04c40038a07049e054c4e5857912de00f405e859b144621ec06a85df1a5232c42c2840d17e503560988007140e093c012898902a6272c2bc8cb3111225bc01e8b0502822ea42da85b9032a382c4f6856d010e2264274889716c21adc2d340258262054c4e58007140e15e4508896f049e166c01e80d5136e0094511809b017a362c0cf8ebd039634a44a98329058a2c142da854d1ba2088c74086530dde1eea04dc9b7140e24dc5dc8d2f0b3a0502012c131049e054c00380d5136e0bd44e58a070af22844444896f007a04a44a98329029e05c42a8819f126e2ee401f8c19020a02a404d8025101a11ac2748113096e177c30d814903320a2c3f087e50f9a1f545ff826c804b00f42068401004a153440d85b50fa6386c06d419f817a0ccc2c2870682e3272c50385790b3627b46948e81010e1c545ab414f8262054c4e58007140e15e412780d5136e25bc508812912a60ca42cd8a27153617ec14e8ae110421e1c4d0838d09da1f543f08149066600f45cf8ef3120a3a020a4ca07126e2ee401f8199191504a635280fb866235ea06ac96f1396281c2bc8a110b3600f419788d1024a108c07d8ebd05de072c094890501aa289c54d8149126e37540f5899b061d052601e8e051d0104a64b78a11007a0cbc468812501f6108c2a685b505de072c75e89cb140e166c511812915362c12094c8dd03d6375449b8e051a523cea092c4311c9503ee01e8a1112de02f40548a07139612d421180fb10f6049454e83b70192370c0ef8eab0cbe01746f18976824b288c508896f07a20bd42cd8a27024a19fc7578770824b25bc01e80bd126e02a44e585791112254c6e1803f05762d8c53f8821103a05cc43c801c81f7019c4b7803d017a24dc50880a9065e234442388c911c2072c21e895281ab00f419788d1108e237475e8d0b1b56027c6d0854d120a134c3028216813f00f42118da11e1a01a2042c3c3010900b62c0802c800f18940988153142225bc127803d000e077c06a8423083601f44db84a1126e011c195809f07be27b4654885101f63af417884a91d9a26241af89a119c20e3c56581eb06a2032412185a10cc61a6c3528e9d144d03ee133813112de00f403e89b71422077c444824f00f206f4092898901f6052444185b1049609644d08a1f071e1254248812906a9052601e81eb040a08dc50c8ef51be229cc33440fb99fe3a5c67081eb047d027e098896f007a01f44db89370656054c0238a1103be) (ReplayFast.packedGroup 6 0x27e44f9821d12c627ec0b78763089a1d7c07489f514e227da1d7c58f0666313a1d3c57f155505f60b789ab063e274431289fb0ec6258c427817c87430bc417681df1d510d564f989d106aa0e8437389fa87430d044e843558682108432f81e112c50c160588079069105ce1f5817280bf017c4b142d58eba27ea156c38d16fd074e3a087430f521b8454a8a330ba606c41fb864905660634284800e82ef1ea45b3824e82df074c4b1401d8d1638640b78b2314e22c540bb801c854b1e9c51988a707e606c416a4277875e168a13ac76d17e1097e3d485290a5e003c6d08e8f07720b4c759425185b60cec1f941e383c627ca0d1c16b0345078e348868f129226fc19d835483a727ec4f987a706f618943b18c2103c607840ef85e903a6274c03281b10db62a5c1528319065e05f44be41e38ec60dec57c82eb12fa0c6419e817c83a701a42f4878c834b290427a8c890c1a35b20c4c08d129105f61d383a082bb110453d412f865e0ed41f88ce702fa363a05aca6302e502760d9858f086e3684695405f86520cac49584a11291017601e802f8d322a84017805d0da2108446c896e80bb00bc34c8aa108423d5c02e8d7d00be09d409780651dee02d43b0809d1ea104be34c8421005e23647ab80df12dd017634c8aa1005e211c02e8d610842236436d890504ea16446f28f5701c6240407a815d034a111405a812f113e017c05385c5019222c40c487710e2a35542328dcf03d628ac18041a5805e1a64210865d15423db46f4874116e505763b7809d1ea202d409980a703120d7207acaf106e9027627f84ae80bb057c02e805e805f1a64210865d1542027436d802f03b225ba017c02f013a1a646f28e0f1ac216442108ba71542211c05f854d00ba0bb41a3827702ae2f1c36686db1eae038c31080a70ee203d41d8836e805f1a64550809d108e1084248815d005e1c547ad8ba71eda217c00780bf088a227a0aec6991542027436688470db610847ab8491005e2e9c05f8bc70a9a1dc40ab80e306de0c141df8af11aa9038e156825e805f1a64550809d108e35842c884210cba07641088ab3069235546c3800f076a069439f874319de00bc1fb409d8d3235842c8804508423d5c32e8aa101c6057437286d114ce2cf42a680bf016a32f40ac875d013a124439683490ee60a9c1d983f6813b1a646b08aa102ba299c2108f57167a153405f86e50b22197404e80bf197a1dcc0e9415d8d3235842c8804501c6383c2108f570cba2a840f181d904a21d946f886c10f5602fc2a6805d02ba055c17680a70cf20c247008da507ee0d1a071ce0f08421a6455080e31ea213dc71e42518d32108432e81d91eae2a846be8ef70a9a3c447a8807883c71a646b0859108423d5c32e8aa103c62e9c2498d7d1dee0942249c69915421b0433c44918d32295c2108f570d321974550820b0422078c6b08591008a123c05f8079099201a2247c02f05d9121e34c844b01de03b420a8f35081511e60328581181911de53e896088d723f42a0865e88cb1d744c4445b969e152213bc7151aaa380410a82771b9d113e2118558889b1b6c404869703c2249a07bc91b1ee501de294852f0f5237746d0805302fe06c403b80f687cf161c1f342998faa0a6428f8431865a2f3a1f3c44b0d3a2b9416880ed0ac90e864958995064a0f9c1d088371159100e28b862911420f62200c5e10931056e6e2815a87bb01c440a41dd8d4610842c68531068212340ee80448777299c05d854a868316346b18bfa851b0d045bc4151865e14bc29483b50fe50446393878302a21c9c1dd83dd0dde1de408884011a9e0cf41468d2b170110061dd85d5007905460a88f0a87771c9c3c187a507761b843c083dd86f6353a1ddc7a514661e0436d8e34871f0b6c6ed4151836617342c784371c9e0542088c7a502223d7c2e3437380ce22421adcdf90c350d5624d88d9083e3682171cac709a20b8a1a7c34f03410d4e3e28832869f1f3c3fd433f8a0a0c4c193c18d00ed0c2e227845485f700fc60c428d80d236840b082ec829f053c5024007800e1af2082c03f18620a3408242c1877639fa15fc9cd143624e44aa898b03ee2c0215dc44d094d043605d810c853b175c54a410d868204320a8cead00d1046e08d8151014d0a5e19c8d1906250a3e43b887f145202f42b5854b051e15bc5168a29084227fa147c87f145228b42b58877017a152c21089e4851b1fa43ec428193f61d744fe427d83d61bbc6aa4277810601fc100427182f604fa04bc2f3012d09b6185865884cf1a5c255425990e635ba129ceaf084601f2014c8ed0d8a19c4014407380ca108c03982519a861532127ca33134d092e5f78a4109ea1a7438b8b58847f2dbc52c40978db61e94482869714660bfc04b42298dc62962082c19d064e30646e38104842f355c0bf817d0621080e2ef85b311a907ee60582510fb107e62828d6e83eb374c49b41c181da3412036c6a70bae299c036419581061c6c06140db84da036c645417983a2330a0b9c0790a91054e041807f1e6d053e29089ea82930ba42a64131952a1e0459e82d919d1041e1bd81070f02175403e40ff88a22e4206ac0bd067e29aa04fcf031db61874299409b88460d6a02cc5631b6a316a012c281116900360318f6f04fa296a003c03d026225bc50881531396001c341875b0d2a)) (q (ReplayFast.packedGroup 6 0x10c624f800a884b1dbc0054019803211444ea42b9857222a2089c45f02250b8e68182e284db0064136409580fe0252201c45508ad0fee04187be87ef222c48c43f18d3a132a1f5c065147d0ec60328c50874f18cc29b439f8b0a20c21cbc35b1b510d8e2c68a8c86ab1a54218434f865a0e9a045c6a30115034634a8c5880030004068433982b61bb2062c6a1018904362c8810c864f1e7c460415b8f3a056a180c32f1b1d02e605c8c4685f716442a742e78f4e1b3a048c58d01210b562ea8c6a859711747b042c9880a184215ac0c90aa909a66c1832704d10aa63ae89b8852716cc005428b8ec2002a140cec70f0d09ee4b08edf12c909c62b484f915520122134c0e706720c4a056ce7d0159088e1118a0684c727b42338a06815b02b4053422393da0a3c586421f8f3a1922104ca07177213020f1cbd1044a1c7400741c58dfe00f20e1c763144d06de1bd824c835b33a43c0419b8ed6002a0c4c767001506164c189ae8303066c337417d99360f6c18685fb069d033e067830082f707147b34115822a339a095c1530429032e3e680cb0f7900de26d80368223136c26686c481f315ec17d40f5872e26ba074c7571281017e16b828880231bdc776400b93f6125c140878300be002c4d5896313f6004418f8329065625f44a4892b025a177c46a80e71a8a15a43f581eb0ebe10b44fa866d13ed00464fd805f13e2258c00885790afa27444df892b1caa12fc4f94011802200f200bc33318ee10946b84011802e27ec00589ab00be27c44b18281072a1e0c43889f3097e384c449812d061a23546158e0b137e24ac0ce801107b6100c1498862802f27ec00589ab00be27c44b18281072a1e0c2da803d13e6005c6938893025a23543138e0b07b20f6c495836106c60a4c27987e11022322c3af8c2b13ee26fc5bf82c88147160c29340758b7e021407386191b79010e223800e805702f4728400b8016258a00dc515008618ba00bc05f13e215e41478c2b137d002e4fd8b8d13e60a044fd800b00be27c44f08d491dbe27e44fa809713a1002e4fd802b002e0bd435a8763132a006c0058949064601d46108ac1172d01d62ef8b111841002e02f87630f4a0dec19d800b0eba014c1c683c909aa27f46098789001e2404088402b93f627e400b80f51841006e4fd801b00ea0acc1c686b505aa27f4015878914e22fc44fa8d5513e501d635a82d513fa006c015801701f2028c3d28bf100e9028e35a805f014603a207cc2d313f203d65df849681d30dec03f82b51d060fcc1fb87810ec60cf40db827b19de098c0e28c9e81471bbc03aca43092d006e216801705ea01d4223844b13ea078c5838adf0cce27e44fe86ef00361e7c50e879680eb01d44fa81e3085a2b7c1404075937e00ac229812b00ea03a44a4833b014503a602f89f10af200ac216869501460cf4495803f08d214740be89f881471ad44f981d911060bac41c8d9a80eb26fc03a8949085a11444fd869519e2017c4f8857906f6028c19e892b007e11a428e89f90f4a03a440489f281d3072c17388cd014e0adc0c2817b07ed028e1bd8cf100be2a941758079015e072c292892b119a06340c08c3880eb0cec63f89f2805710b400b802b08a611442258673014601d40748949067635ec4f940e9937e07ac00b82f5043a085434a80170646059c02f89f107a203d4495843116b603a207ac33d15a227ca051c05f13e226fc0f583d105160824154820f055e252401383230146265417e8301073e0324074892b067a02bc08c80a7035a09c2074c6950af22c04218803f04d211a4288851d0595028e1b2835d01460bb4178833d03962c04495402b83d610b44fa81e30cd5005e4be80e903d6005c216802b01ea27d40c4866a81eb0cbc22984510422084c6e580391b1d00ae00b842d01d225f44fc802b041638744fa402b802e03a44be89fb00be2be41bd81c313e607846d282231bae00aa00bc0e90d6a25f400b805f043e0b54105821313fa03e457c837b01ea36cc4fc82ad04470cbc2df880707e203bc67340f985aa1dc207ac05f12fa03a41058949042203d40f587a515f203e44958cad15fe1c5c5c08f6d03c903e657c81cb06f60cbc02f80f9065a088c15b83fa843f27d44be80e903d603d452389f9065e017c10f8ad70cd227f4377879f068a09d63a3861a843f039c2df8a9d071a29c44fe40f581ea078e4fa81890d0a27e207ac68301d225f4572820b03c6084c4a489f90d2a26fc4f980f5090e1354403418993ea1a2c0c489f281d325f419788dd13fa30dc1da838d06261e2437780e913ee29c44fa84531bed05f64fd89f312c60764404416f81922d0a074c75f13f5017e4e8805f01d20a020b6ca7919f9017e0b7805f135503a60be84370cc205bc4d583b107d60b141aa89bf0d1e1cc43128e1502da03a413a816f0c4a26ac1aa89bf02fa0ec434783eb058a10dc3308e1502da0e6c4f9897d13a231ec28987d9043e2e7401f892b075e258a0b6cc9b0f160c341ed816d0faa1f643fb821f09dd10de1d889f50df21e1c3c483b113ea1be41f58355137e05bc4d5839b0732189463d85130d1a1f7a1f5c355137e0ec434789d113e605f44be816f1292258c07d8ebd06621a6c05f89f50df603a41d98e2113c20ee62c0885087671be436c43b193f227cc0be897d0762252409489628763) (ReplayFast.packedGroup 6 0x5da06fc37f01bd031644086a905b60ac422c871701890d063d385e90c990c2e2c18c291c0a112c5208045090a134c27d853485bb10840178a1b12d2285c5718e2f185212fc50c427b8882209a02ac05508421a9c518802f05321f043ae896912d609ec4b8405580aa25ba14cc6a71bc900ee7a78f1f007509be03c8ca91106095442842359b2e3c0418842338d0237dc5738c0f12e9087e3ce8081010614a438d821f0eaa1d3c0da86a500c60b72116c60902f5085e29480830f461e043ae876318ee0e0469c821706e60b74357860705321d5210bc52901060cc41878311045a37643038233042d08b61988529046a08b4137821799861924321810f042d05ee3d187810b0223c42a2815f02f614ec1b1853108e2391a0bdc8f102be16043d185651a0e05ec62d420b95e2335c634800f0a520f043a941538d2e010448281ed17920a0c65e80690c1e10445ca8153113e082c16e800f15e214a43a942e585de085c3248c8d094503ce1c082e506161a7c69080f303c90c2e7c58926855f16041258545121a003c57882fb0e96084c6078de70b56314c1578b3a84ff020c29487170eaa1d3c13f869f05b90c261998ef285f71a5c3a5429988fa140c26e42758f5214c4351863d0eb215c4127426f8a5214243a7426d881230720bdc3eb18ed058e31e8ef51b4502b6702841b0b0a381468684d7093e058c0ab81d9015905a64ea8f1701de0c0209bc1690381003601789050d2e07b400686970cae2f2401781371cae10444ea413781061c5c42e8678801b0d9c5e48697075a054c136817b06ba04dc0998af11e6e01a47b684f9001907b620d865682571a6c77e4017805e035405e844f0892156425f88fd184e005c0ec865302562e520d0c583084230a47a98887097e1a4c033849e832b14b463a41498846052446441698c7a10646808465104625dc482840b0aba3412068c87d0f11030e22f8437001d02ce1b88e5881270b3c1a2832f0f3e056c13a4023968a1d743b4802303ba0e5c3c78a1103ba37341ad86c71812024c5e881230d2e02cc6e782131dea2e940614093981207742df835b0126034461b8def062e37b434087b3110607642ae800f04aa36dc1788db510a23912068c1dd0b7e37341ad86c703d6084c00780ef0ad219cc17d409383ba16fc1ad80810106114c5be86810cee15a418480ed007a101c6e08031107e01a446887b280471da43ae87650d8e2d140c481a11b9a008c040808309be1c8c50883750166024c57386810cee27b450f88891342288c36586c901a20ccc1888d19032a078432988b91b8201a454b8143136e05a442083910726218a0cacd8b13b903463ae89cb12a607ac49b86c716020d540e587350cbe103406840938102020c39183750d8e02cc28280930f2d060e14783ef075e013a049c9ed1446272c2b981891b9a254c21680870aae281c06487a1062e0c444db86730666024c49b40b38e4606547b640238eba008c50840398f3a060a011c6c7168a00e4392800f00461a647c48415083e19640ec80b280472d140d080390e4a003c7a186c71b9a07b43ae82bd068230dc0fa830b168a068401c8725001e3d0c00487650eba1b1c6e681ed06820c3c18c82bd186e008418b80c902ce1bbc0c4826f037e008c3fe88030ffe287c4f689b71446254c49b86c919ba34d41628c7b0532326c3e8430b968a1d740d08dcd0d8e07b401c8725001e3d0c1a08c3706150d067a18dcd0d8e07ac33882fb85f6196215ec94312a21a544e44039968a1b1c0d08dcd03da1d7415e8ae7181e1a0433b800f03d61a647a18039153a0c2e4db8a2312a6272c49b82c506a900e60078f4303d61d7436383090072101c32f82fb8396060215ec2bd001e31a41098d970d320c5c1998d5a857b1b1c6e681ed1e860af472b8f330cbe1a0c33981cb186e07d215ec6991f12354c222841f0cb20844059c1e1016507b638a81231eda1a5c63482110cae3bd400784051cae00e42368a9d018502ce03480b3113d065628284f91b9e06520d0c08509be0f143c9879107860edc1c687690eba1d943638b45031228447ba8375057a0bec4f681698616250c50f8889134226dc4a989cb0d961b2419482c50ae62e8c64d83db11421f443fc880302d215542ab85f7085a068434081eb06a905a63fc89cb12a605a43dc886307560d540f680228617009c312856f136e254c6c98b0d126e032419989dd1e623cfa17dc75d14450af67b6869706150776042872306b6114c0ee41959eea1a5c77a819483bb37dc2b441819baa24da093c393024e0d42002c7030009010602082fb1eb101060ee83410dbe0d6200fc51d0af231ec39b873b057a007c21a84ab0bce1f643e3846303020674262804088c718c426185b91109007e28e873b057a09ac63d857908d2118c262851b028218c42f385e30b72007a255c51d0c5e2ea40c043f9866a0b6c5588e7b07f10cfe0738a39067e2eba163c21114ad0abe6a282af0b7d07360e682c681430cbc050402d9dca00b2253c87f0f35128e2cd8622893f166c2ed449b8b361dc224cc59b0c3d125e2cd85d8802b166c00a44958b3612c2249c59b095d04fe2cd84b2826b166c09f400b826a002a248c5c10015121e2e2800a88cf170c00544658946002a22fc61700151156301800a889b16f400544418b76002a21bc6130015)))) (q (q (q (ReplayFast.packedGroup 6 0x5c72c87630516088415e888b0132004c5048939139a26e40ce8a131dae1b6c4aa869501f20d3c06480a911fa23e42a681cb0ca6103420d8b01199e2f2c406863503d6044c18b8d390931026600b876305160af415f806f0442074436d80990d06195c5958ccf0cb207b42a081d90c6a0bec7b180ab8bca042204cc28b00de005c3b18221057a0afc0e8842f0bf61b6c76b8e59054202a447e88f90a9a194c20d8ccf0c6a02640a182fb015604243f085e50bf21f54501894b1c3228020e8c1d11cb2222c01082cb135d0746341870b1e960cc46af81d113890b2e72c82a10152213417881cb13fe2b84074899d1242263c15c8d4a85430b2c084878b071a0a546e682a0859717ec398888b0bbe179460085f9140624b44cb88930dde2fb43848cd712960fdc5908818857f0afc5ea8ac313590afe15f828d0bca2b8475a8af2857f265c5f58892857b08843b180171cb202cc4788581017e24342a281b505c61dcc11d86450bbe00d415e82b114250af676b8823165609bc03c82110d610ac64cc812d17aa1e1a11dc4d1074d08861458763002e396411085970a9202a405f823b152a0ac45048939139a26e40ce8a131dae0d3c4aa42b19cb208ec2cb8549017e25dc158882308462cac03c84950d2e005410181088563390412442a1872a265c49f8921033a0d3a11dc2370025088600b8e5907de0a2c3b1806f016608ec11b8939139a26e45128a131dae09344aa8773007e0b143cc8aed039607ac47e850f0cbe11ac110826f0152108c0c78101079a334a11dc6830bda03ec15e4237846e26cc4d48cd9136908de11b89e913d618544c942378bea29f40968af319b2267a117c4cf0929005e1d48237002e1d8c0a28149046e005c14583a9045e09343d182a0845f08dc00b81450ec610a414583a90542296454a86e10dc602fc38082ed0a9a0bc42028347045e08ec33e847b14fa3b2449842a184fe0a5e2fa853884ff27a44bd8d1d13d5005e11b80170ec60a2c2148259942609264108a7d13c505264c5811992722dd44f74017846e046400b80d505160a840a48aaf071108de705824911e2160411f8545046e1d8c23a8405084e13446768d6f0bbe3a1a11bc5810a8a23c405f823f104621445338ccf084607841a182eb074e08dc676826f04b1092670581190ec60a2c122ca13047327fc2148820840f284c0bcc42910422fb423d41498bca0e2208cc763049a10a43d886db051629545858343017e072c6678697057e208478240f7817a081a079cc7706e21b94211830681671e8c52c824d0dc62a5437080bf0e020bc4426865a80df1d7405980f702921754079806f06321d8c08c828b00ca08c41c6817884630c445db80ef001e34c410bc0b500f215042ae87f083a31a0c7c582ca82f304d419589ad104226e209ac92d104224e2032c06502f2153420b80ed0e56029c73b813482330c6403780b301e607441c683110192046414541d183a20cac0dd878b137107464968939150624a208cc87f02320cac0dcc92112520be449c4119837615544d440b382921754079806f0632362c05e8e59016607442a684171a32029c0dc811904620a5a059c1490baa03cc705806f089e02cc3ae8217135e0ca44a58947148a24fa10bc9b906522552103c41d0a8d03ce42780f7042e05240328067063201bc07b8363008e08e40798ca5040e1b942358850840f011c3558249048a081c42c423980de0c6472c82eb01ee085e0ef89af065624ba0a4c06f063231dc72c82ed05d602fc03481db01ed03ce2e683190f4603cc63b82ed0f0202fc54a40f38b9a05143ae875f05161e8c037831900ca019c29786e107d60d8c3c08581029203cc172827f042d03ce3d187810eba03cc10b82390e5e0ac464c42398e9e1d5411c86ae8493011c35582488553119403c406f86e60aa418f806e86e7247c3a68e09109e0c641b9878308521e2c0dd831f16350dce1b88ccc832f065c44241f9810207e21b5cf1f0bb90d9e32f8d0305e10d662098f50840b133424a4025817e3dd434d88d90846106c0348079040a0092110c3db071a2f7a0bbc17704410d463d283e107920f3c3c08dbf1bbd069e0d38366868316442a240558b120152148c589006a0a4445d42f795e219da026c04d12cd015601a8f86809b01345998b4512e20154352869b17ed01560268b4500aa2fd43af896e80ab0154599804d0dde28ac16d87510f4a25ba026c75b12be2ccc4ab8b4512e201546a68a2b12ce25bc3c38789054a013417b83410cd225a2062c0c500950d062c2812b0d362cf422d42a58b9a163c2a28423049d0a363c5810d8bca0a2a02ac05512cd01ae16d8a950f4a0a3202ac0550da225ba02acb4500aa0d445fa40559666257c035810d00aa2572086c35108ba257c6a682a50d8e28ac4b6868f021a2b744b2410d8366163c4b786e70dca0b7c1a0406b92be35343638b3314561b3436a896d021a2574035835912c90d9e072858b17050d763928f38854b2d141a882a50d8e25b41ae895d12de1b445fa806a86bb0d746a68a2b166604344af435d94ce25ba1acc0631b190a9618c8a2b166625944b786e50106020467582a4851b0dfc14643518db625ba168c8510176183a148c58905a107362f885ef0f0a1cec135829107ba07320bbc7a914660dfc1b58a950ba214bc1e48ddf1aba) (ReplayFast.packedGroup 6 0x2eb40268427080a255c4ac8273152501463b18429002625c40098477051500ae3af801312e200542e687630852004c0158bad184e259c211858f113632042ef803105be3c4c2b1402b8ebe004c4b881cf051500862988c790c9a05642a440179856284c3b184290a722e6c6404015802a004c3e08966802b005400b87a30b9a004c478858107d6008436d878102be32f463c84c7101214a406040218b0217342a287a30b56101423a401780260fbc4b88957123a258457585f5051500563af87630852004c145801511e225c42c08c810a7200c42ef8058802b073c3b1801680271d740098c770baa005470580f701e60e041b8802b137226a44d28021135a06ec541889b1a2a0e346c5833313623734691402b802631dc2ea80f3002a03dc7058021145a00ac1998371051609641c680510226017c4f7812d1325017e5c58b0c80a328241ca89968057004c1b8842918ee175400a8e0b004203cc12c828a8043213c00ac75d038a00ac0098c77002a0b542ea80f306e2284c4ff89e5148a266200ac01318ee175407989af00260054028828b0ebe01bc015888b18ee175407980210aa20bd41b8835f00be0e34043893913462734504819d024e02ac0828757066208c403240ab8a22178c3174087871a02ac14a8af3072a37344cb8921158a0ae4074405f87b2017c41089fe80bf37ac49c40518056222c00a801318ee175425a837106be01bc2cb80b5037a0a2c07886b500a226944dc8923135a26344d481bb04920e8c69a8a81185a0002028c88b019a06e4043805f072a01442788b5f132503c607889b9135a26a4124813f1a6a0e340b740f1837a222c06681b901e2021e4d189cd13de28241c885e1010e34d46168433000103c61c6805f027e0e543c28b43056a264a066c1b9049237ac1ec402b80260e0c1c08363002a004c63b85d501e60dc41af806f00561d7c3d1828b0dc214bc1f58581019a04d41eb83d9056e063c3ac87550c9214242518b5d031a062c566402b802631dc2ea80f306e203c401580cd9c82284a028c39b07320e5443189930fc6332c066805081e3004c63b85d501e600541c183710b021d7c2a2890d09a206d450986450bbe0ac2015c01318ee12d41af806f07de0084145802b023203c407a8135937229f44d440f587ae03d41ec4119925229f449c40f58322065a078cd91139a27bc04cc4330be6154a015ca2514fa27aa00ac75d0ebe005200bc1491371005600a801306e210a463b85d501e60d7c1458221026a208440089b8802b004c1b8842918ee0d7c0378017002a1e8c14586e10a5e0fac1d4858107ae0adc3aa86ef0f12046421d401787060e041b14015802631dc2ea801511e216042a2877705c500560098c770baa03cc1b8809880271d7c3ae8017002602f472c8591188a00ac5698203002a119c59e81d50a96104c07882591cfa13d411c8821038604e2078c763085100560098e55002d004e00b8013188a080c00a8467167a03c42c1854b08260bc407a81d501da1c7c2b180a7088e061c24c40f1802a119c2da80170026311443f824500be08a43778b5f0ec602ac21688bd046d005600980171846005c0098015188a080c14587630a9215342378a13015622f4377805f96da1e1c2f289e2802b311410187b10f020f2c2a682f1083a3e12009c017017e005416a8069027a080c07884670a86004c75d804500be092c3b181c680bf160c0c286ad183d004e078854308ce005c09e80bf002a0b540348013053a092c3b1877500be05e409c405f8496076c35482d700be37643a888c50b0601e41328443010601fc6b684990acd004e00b8013030a1c9c5618238830b160c225830b0d422d2a078c017027a080c05f801505aa01a42c1876302e60a2c0ea80f1030a092c0e3ca13015702ac29e8a02830b32840c2844b15cd03c605f813d002e005461482d500d2160c0b981d50516080c0788343030a2a5435482d700be071c12a824308fe11cc3a98c570ac10616009885b13fd04f605f8017002a0b5403485830b9a05cc0ea8763027a24346a8800f041a3a5209ec23f002e1f042e68a13034a10a46404015802e061409e8203002a16d42338b3d0a8614fc75d8045040e09143b1887f027e08a434e848916bd091650489b91272044c57e422993c6044c253420780261d8c11b4203849a0bcc3d84015830a1d8c09e8017040e0a2c00a8a13027f04241248bd90375005643f80bf0d3a38ac6af8045027e0d6403c801504222b941018679085a1bbc2a9878713dd04fe09f84c90925081e00981d1846e0a2a09ec1850279073e14b827f135104f60548763116610a414583a9049224e44f7813d1315061600b87c10b9a005c2c6884b04521d8c04cc28b046e284a00bc75f0eba005c25f84670b9a026472c87630489026600b8b3d097e119c2e685b501320bd475d89ff030a10040e74185830a27fa0e7c763111627fc0748637139a26e449c89a315fa179c2f181048133005c25f8b3d013203d617881d503a1026600b85cd08ce12fc07a8099167a14fc3b18207008e11d4228807903aa0d0c34f81ce847328244d68bed101e25fa07ac0130a7217945f5897f01ea1e220e8c1d105e1088611c8a0883a3076c7504099802e173423387630131044e2f085e513dd02662148249026a28244c58ca713dd005e3af875d00de)) (q (ReplayFast.packedGroup 6 0x1bac00a80070086004c1738783009e011c4b380130f4a0dec029825107ca01dc0d58a951bbe33aa027c0130f4a0162021c0070f0600544b3801780261e941bd833b00a609441f2876302fe2a541a8801305b61e943548aa3018a28cc0d640158026001c00b804301660054173804f0515005600380b31416001c3af80b30f0638d400a40b39bc2004a00ac017051e001c14580b701662b0c00a40b78cc21d7c0038013066a1e0c16d87a512ce0dec56a8e5d152a2ac46ec40b38d522b0c4e04043800e010c4b3801306f602ca021c013000e0cd4021896680b306cc0bb838e8087004c16d87a506f634ac03e86e10359005e00980070f4a0b6c3ae805912ce1b6c352875f19ca00cc02f8043002e012a02fc0130f4a1b6c5bb8ba4802f001c3ae805912ce00cc35286db002633943d282db16ee34cc04b8af102562e9406f80168067004c3d286a50ebe1b6c69985eb006501663ae80130f4a0dec19d825100a61d8c1f2817f152a0bb43c082eb03b617a4673811501ba01641a8404380860312025c01305b61aa43d28aa31466012c6ec878116ba0acc7ae403380260b6c3d281d31bb23394159852f146618fc12740178b922f4c29240078eba00f40748013016e001c00b8a09016212fc02f875f05161dcc49c8a2100662554065898b1dc62be419780a9017e072c0ec843d024a01e44e682d502ba27bc69b83008197079c51286911412223472182dd139a147401f802117961cf4234840d07fe197c2a681cb015208f45808101096a07bc06540e9802e284a05bc01712e100ae20d800a802f005c015803d00bf004c19e837b199900ae145805f12d9005e14580e90056004c00b80f10cf62be40ec8ee3065e001c05b89db016212fc46880790ee6333c092882301da341435882d50192332c4f540f192da03a601e80170056001c00980e906f619ec7718af9065e02c425f88d103b20a2c3b98ccf024a01e405a80ed1a0a1ac40d0815d1ab232ec09740ed805e165c07f849d076a08d2074c28b00bf1d7c003805e80571d7c00389ff17ae00aa066c3b5022d010e0738a4d034e23d402140c18a3a073205bc9350afa281200bc75f000e1d8c10c810d1276265a003c0170ad6001c05b803c81770cdc19f8ba0816f004c3d385cd0f8215141d884230175001e009803d12ce1d7c2e68bd7141a274c3638006802f005c01e403380260dec69d401780261e9c2e680330f82005c2c0847910a2299c7264017802600cc3d380b105161d7c00b40338066004c3af87a70b9a02dc47885810182033407482d51aa2093c1da83cb1742316c749856281d316042a284790476190c3268609036614ec26340cd8b0223c42e6801313a62be405f80371f0903062c0890d11e21734009875f00620ed40078213186e37d406082d509ea093c1e58c5a8183004c01883b50b02243400782131bea30dc47887a708f2316c18b40b792ce00cc14580130f4e17344e98af9050a192c05b80c1142627945778a0a818328944f589c916f6285a05bc013065e2be408386b3058e0792019c5cd00261e9c01985810a8a02dc3e0842308f202ee533824e816f259c2e680330ec61d7c7058a0f016e266450980bb0e4e290c4c240b78b02173400989d3006e15140d2842708a211d2019c28b00261d7c3d380330162005a026c013054a163c0268ab6816306dc009403392ce0a2c009875f0ec60dec6958a0f016202dc01940bb94261bcc74f40339442261401989e8816f284c3798bbf087502c64d189731326120c66540878bce05ac316406f866231fa032c7131aa9017e4b5881312c901662df8333067d013e02789d7139e2dec4dd405188f609f417e403b88aa1582009c03d0eba004c0e2401596f6278a009c013002a25c44b2876312b20e54146402b95860a2a010c5b9192900563ae80150b9a00ac3d1805111e21604486802100b200ec6ab86db05f608b4323402191e217341f380211aa205ec05d8a9480b316042e6854511e21d8c3d18a3901fa02ec2028049152a0abc52c405180561d8c3af8015002600ec36d8a5902a60a2c4b881090bea26a44c989e71d92224a010c7a30b9a1634010403b8026259a015c0150b9a00ac4788581121a151401d8a3901fa101400780b1041a042c155805105a2075c0e44051802a00ac01d80e70b9a16042a28a39080a243407e800f11e202c4106810b077a2ebc134801300b201444b840598a761acc790403b805623c42e685810a8a005448680131aae01643e0823b0c8a1d7c2ef80350c121d8c01d831512e100ee109803b06920c4c187855f06d5016601588f1002a16044868d57002617342a2876300b23544209800f00ca177c4b8805118b603b4031805f06290196793856080bf112c1a681e915cd014627a80510ac5016600a802b11e216044868d570ec617342a2823b0c8a177c00989710ebe0ac2028c5df0629013632783ba80571d8c009828b12e21d7c11b401792c225c44b58cd912d900563ae85cd002600542c7802b002e1e8c3b180b70a6219340d781a9152a29641a08385165a09e41418413108a181c3aa80b11222072200bc75f0b9a013400b802a809b00ac02687c1142501363af876303a100ae0098971005600542e68051184e02ec54a8a590ec6004c68f84290ebe013440487f4809b004c3b185cd184e02ec54a8a591676) (ReplayFast.packedGroup 6 0x4c1998d8b1cb202f40ec81531a0a153420d8d18821f004c3cf808d065e0edc46e80930e8e07ac44783450dde19a207ec4a1002503be009833d0231024e009879f076e237454e809301de0894488407d80262a741db815b0f3e0ce443381c300fa043c01b4029805201ac02c80fd025b00f4009819100b200a40e2804b00d600cc096807701be000c07a880e825b004c3988129009a1a2c17c804f033e01cc63381d10e1a04b457085df00be057c020856100a610b40f2419180b200a40638059032201aa0d2c3931a2d03ee07d8012828b23840094029802601ac02c8029027e01b437d838d019630dc0f5810c826f2bbc027403b9586017a014c03d002600cc03580290382010404e8015009e014c0398b4100ed00a60098033011a013402c804b00d6069402c803b00be17940198029051e0594079403b807a004c035813700da016401981ab04f611040a2803b0df6032c0ca8196835704dc036805900d600cc0e38013016204fc02c8063024a1e1c07b81f503c61ac410041378066012c01e801300d602340268059026e06920cac013065e23440d58124823f004c0d9833d0b12047a09bc195026e080a0d5c42300ce1b4c1b1815180261fbc667401580261ea4197815111a2211c09284230b963d4c2a684dd00f2127432f83b505d20fd41f981ab00290596009832f11a23d62015c02b03da211c0b280130846106c32981e882cb004c220865f0a9a08f403c852f08ca31b2015c013088206c41bc80bf02ca153447c802a83db004c4238cce832b004c0a8832f11a21104423812508463d4c26e82a90a99058e35181630b2a01140ca801302c60114351832f1b4204941518415091a23940f6865682c7004c19786a302c5080e009832f11a2211c092842309222c3c4bb41fb80260cbc031812500ce30dc5d0880701de346c67381df1a1d018e009832f00c60de472e8ed71ad107e6175801283db1d2409741c180261604654885100ce04941bb81e10f52211c16c850f051239a42ad826f047a00d452d8543152239ec1b4404980260cbc4688125009206843588df1031906860098c2b09b60682024c1fb031900a6009808d065e2344092884700ce108c7a981c103da063425282bb00520ed461b403b8b02115401d8441104615242b081f900910806009832f11a22b4409281c11a0a124441184650aba2e420fdc253002507d6009833b03be0bbc7258253092233141184137802602340f3832f11a2211c0928423092215347a9813683d301e42ad41e780260cf42c28c4e82e7004c2c6817283cb15fc40c403b8b0211042a4854508aa243401d813b0526066c594843104d9078e2488c6a83b71da402c41d78b02158421687650229007e3b2813d003d07563fb81a283a71e8430585810062158462f800f059a3a2a0e8c3a519a1073e66387c2839b0a6c0fd405b9a5a206c40f87d50b26016a0e4cb61193906f62c381bd0ac1071e06586fa83271a141d9414f8b1a023a0a0c5ff1775021e04385e7032605042da8c2b00a5030638887871c5e053c4de80c10766278a0e1c2db0f3e0b3c19382c10c0e08020dec443088e0ed466d416188063cbc04240a38d46160c051842118560584246852d030d06ee30d8dce8373110c5b541b79b4e078a0dac04f024e29f20d7ca7d009d06b634b875305921eda0d3c5df034d06a63b680f0834f10b467941a5973201da0cec06b009e32dc029401d928a00744ec419780d6014c02780f51b110646538818f833602ca056c79d076e0fe438d8a76800f001c0564181800e06020c6c0070935061e003849e830b001c131417f800e0f520bdc0071ccd05e6003822282ef001c1044171800e0fa20b7c007071505ae00381f482bf001c1ef415d800e05c20acc00718a9055e003829e82a7001c6b94149800e16a209fc00712b504f60038a728273001c1d54135800e370a098c00710f504ae0038bb8824f001c6dc4119800e0e7a08bc007095904560038ad8821b001c53a410b800e38fa084c00715d1041e0038ec28203001c77b40fd800e16ba07bc0071c6103d60038e5281e7001c74040f1800e39aa074c0071c4d037e0038a148197001c24040c7800e35fa062c00719c102ee0038888816f001c3d640b3800e287a058c0070f55025e00387ae80ef001c4c44073800e24da036c007144501ae0038a1880bf001c5034059800e289a029c0071395013e00389ec809b001c4a9404b800e2682021c8e90ac500b60428529005900ce0038a10802b0b4c007401392de001e0038013002a0dec01980430db609d44e985e905b207847428366802b004c0198043007a005417f8006802b00cc021803d009a173400a8072808700cc4b38007007a004c1bd80150b9a29647278a950dc202fc380865b05e100ce019803d0026010c05887a5000d010e14580430eba1d8c50989ff0bca091c4c04043800e00cc009832f007a004c1bd87a51a56234409840338026001c4b3875f05161d744b289710bca00f404b8280802f161405d4015800e005400b875d0065005e0278013000e005436d86a519ca2cbc3d2875f05b62ddc699828b00be005c55180431466124c3ae8781009601b424b80c715e233d40ab85c9014d013e0098007002a1b6c3528ce50f4a0b6c5bb8335076a0fcc55a8a32802f1d7400b404380261e9403580c4802b))) (q (q (ReplayFast.packedGroup 6 0x400580330eca00f40098f7500f6029a02ac0130ad600242bc803d00be05bc331803100aa0b4420d8e7d03c2095463240618002012c005803300ba0044091869703d6214c062807f143a2acc0dd40118026014c0c480bb0cc20bd4037802306b607743b2804d0b7e0194059869500e600240e28397007e01843ce806d02d604245768011164e06fc37a81ff0a32201440588a1034a01c2028cd9d00a1018600981c51b9a01342df8073007e154417a805f0256306405580c9020a0c5c0b38dc880af004c027803d0aee396403940518026062454e8085019234d402f400b8096000402c800b00da0174019805100ee032c05481af00b20c3462581d10f8a20943e787fb0fce1e2437788631042014c0308b9703d6380c026802703de015c0e282c502fa2e8c1b08c3480af004c064805f0aa21a3c33083d1023e01cc004803f081e1ccc61a8057012901460098033001601b402e805300b2012c000866105ea01bc02680510056071406382c50d1e312c18681d1104201c44058e2d02f900ae0098059013e013c0c1802a813f004c037805900ca375c1c6878910421bbc119805e80a3002c0368059013e031c02840a980a2016204fc033001601b402e80530d1e016400080a9009e17f404f838d00a1027e009804b00b20504197806f009a01b405d8807186e365c108819b016605246a48ca3182e2b8c02f809f0bbe050c0928be9089a0a4c23284311cbd02a6009806f033602cc156806580260cbc4038c370b7e03240f5813515920602028cb7f031d00ae0fe8a7c801700040198065031a0004019805d00b2002c03b80cb00560142005c0010066017401e801300ca1a5c03a890500d202fc243854d0836002c10888f91566366c441402b805600f202ec03300ba0002002c013071a032c5fc832f186e201c10880c9000a21bc0548134813f1f2443480d0812f025c394809e814f004c0378f7511b2035408084d9008e01a401282871615002e00580a7023a0a4c7948b5903163cda050c0130d363dfa042c0130f42021204ac1a31915023e009833d0b1e313a031c013031202c41978063024a124405a854d017a03b403c407f8026022434b879f024600a403f408980261a5c7bf407f842a01fc1fd825f0ce900ae00989051b421a5c03a8069017e23e46d8802b090e1534176854908360cf40058597014e214c2ae816880cb1a5c03a826711da0192042c32f076e237404a8b6480eb3bd4009402980261c541978a9d068a36640c58d67191d007e009885302d10006042801f00520004044401f80ea021402780290002007c01e80a1038a01b403586850b1a00cc0478421009a01143b2813d022a2d4463d40a1807a01cc035858d019e01dc019808f06420132042c00100da01ac342801f005200f430581d700d501d6000802900ea0214044c76501d1021601e802d006501d60008029003e01d401e80130b12182c05e86631c0a382c2b0860f080a172c73e8427094236043588f4c80eb007c014808500ea00f400984a101bd021604480850079024e00981b3067a1e841db80a115750216009858f017a0cf40d981210942009a00fc03d010a00a4000804b00e605ec04981c500d601b4342805f0176062401980d900ee041c653804f0532007a06cc01300d601b434280bb0312036402684fd003d036605d88651b26227408b8c7a812700f41e8806b00da1a1402f80bb031200cc049805302620084067807703921d9409e80b304d61a1c7218cfb0f95033e009806b11ba1d940f5813d0219024e02f81890842024c03b8ca7009e0a6461585830342221c0c340938026017c0c4832f153a13f446880c9024a34d40d0804e80b7016c2344085800200a40c480bb00d601b402f8685010a07140198093003f007c0294093805a00f2042c03d00d600a40c4808901de0612016ca8b0025001600980bd1572396a000c02900d6024c00280db009a03ec01980cf007a041c029806b0eca02cc016804f0d1a1bbc38287030312013c035815900e6014c2bf868b0eca19ac07980d903d607c42ef80c900020c5c1fe808508ae14a42858205045e087a07dc0db000a024c01980df002603e61d7803c81b70014049806b0052028c03980330d4a04a403b80cf00a600f406d8b41009d036e3ce860b078e0642002c093038a00a43b280b3009601ac05d818900be03ec026868b021e01cc095817b1c322184019815300a600fc002856d01f204140ba83931752066406d415382f604ac039805f0e621174351803d1bca013c2f08e6109c60d4c0bb410f81f6024c06f803301f6024c0a9803c80eb01d400940fb8026017c04981c50052028c095817b0066077c35280fb008e04a40bf8843018903ee3528073031203ec03b803d1bca1f5c02740a3802600cc06a803c8127004c03580290126056c03b80a3009a00cc0678053190a00f40e0804e819f010401e40a380260234019409380260f4403580290eca02cc398805f0126014c019808d009a028c039810f00ee07dc067803f0af21a2411383551ad63864457410f80d61a2408740a380a615e40c4803d03ce335402740938026017c0c4808900e600cc0468045012601dc01e80a3194e013a049c013011a024c0b2816281130224009402d8f3a00b40db4191802616042b08ca9108e12e2094c1290025057e41d801282a7) (ReplayFast.packedGroup 6 0x3c04b804f00ae005c5bd8052802b00cc0008071009a01ac00a807703ee002c0854015800a00cc0008059002a00ec3b680f4803f00040258007006200b42c0827700ce0124249805b01fe01e42d8820f011a00d4021401980961a5c03a890500d20174049807d0142007c00c80e3013204cc0424027800e000434b8011120a01d41a3807f00d2017402a400f8016001c00083d1009601c4030807d012a018c05281f9001e007404b83b91b4a009c05180a9016233a2016c58101120ee200ec067009201ea008c0230d4a051404d884700ba0202007c0010696277c00e89d6800f003c0e28001002201dc0028007009e205c0ed4007800200cc002803d0072001a008c037006600f4008806d001e071404e809f005a013402f8b9300a500de3638033007a00440368001013e02440478037005a017c053876900a6044c1be401180021da4008401380de004a054c217002500960128012800f001c00940038006004a053c16d0025029661b8012814704bc009409f875e004a04ec0d5002502660aa8012812f049400940959a16004a049c8f90025022e04580128123067c009408f9cb2004a03cc0790025023612b8012811332a400940879eea004a004c009002502161b780128107388400940818952004a03fccfd002501f651e801280f733fc00940718cfe004a032c8d90025018e403801280c30cbc009405d817e004a02dc2f100250156176801280a30db4009404b86ca004a024c1e10025009e0ec80128047077c009401b8662004a008c013001e0004019815f00b2012c002801b0d2e004402481b514de009c49280228037001402c801b033a0004019804b007200f200dc0010066057c026806b0d16016400d81a88097004c02c80010066057c007805f000a1794025806b0d2e01d402880970dba0c24093878a80a300cc000800f000a017c02c81c5003632cc03b404b8026017c01e802d000e014c2b6804e8047004c34b815f10a6162400c8291004603ac0578719054e046c42381ac8093004c00886971dea02f44828cfd07410046009869706660c2462486dd0022082a01cc0130b1202f470282d1084624f201bc01306123964248816c8037004c31e830880230efc7a1400f802600041c38b5280171db40004005884a0006007800500160002007c001000a028c00840058002003c0108013001e00140c4800100722a7418180c901ce05e2007c03d0026003c000803301aa00a2007c013000a003c19c8d9d019d003e009800500020c641db8d31153a34640078013153a039c04980c902f20622007c013091610fc00780dd015a01f404681c3064e10ac45c4005800200140088001000a028c005c1c5065601ca002c03d001600040028020802f004c2e5858d005e30ac295809102e6208c45181d907da3922002c013001600140008319017a005c01380370036079c1778dab03c200e40b8806b152e01240668423031a123c041872104b90126009806308462a5a01bc01303662c2200dc013000a002c0008319002e1acc05e801b007205c40358013058e396a00dc01300020c6408c40178436004a005c03d002e004c00d803d0016005e00b800101fa00a2005c013000a00cc005806b00b201b4027819309fa014a005c013006e00cc76b83771b420de475e81df002e0014000831901722ac471b8e451a02346c01a800b11da1cac1388975037a0f8c1f0842d0a0e11843248111022a01aa01bc01300663b5c6d08379002e00140a78195006e16040cb8e6c802f005c0508032803701bc01940178002028c014800500b208741e8801708c2006c09f80c0806f108c01b81508037004c0198ed71b423af40ef80a3002e0014058805900020c64558800b010204ec00d859903f6346c1c68a888037002c0028049092210c40618292802f004c27e8032800b000400b80050035005e0008005002e00e6026832300ed00a603b832500e5005e00b812c8047039407082f6802f022401940058002001418c812d16920042002c03d002604b400080051bc20274010400580b200f4009812d00020c644688005120a0492002c12d1bc2005c000802101ee0fc4002878a802f04b4000803d1bc2005c010c04d065a01ca00dc1c5063e01da008c1c506520132005c0131e020c02000c04b01760004005818900660044027805d00a615cc010806d004601dc04c801b038a03140bf831d159607ac03980d700520134162886b03e6326c1b087d506361f242db8af48053004c34d8f7503be0d741708240803700f400983d1004601dc029857300da1a3c0c48db1009a1d94059801b0c4a023c0398a5101a6398401f839d19ba04d408187d5028e075200dc06d0176017c0988ca70bc2052c21c81c90e7a2ea400d40238026014c036868f0312198417a806f0046014402681c502122e4c02f80f900a615cc51b804d00da0714162868f00e605ac730803f06aa06fc61982608043004402e800b000200cc09181eb004203140098697011201fc052892503b2211c36e83568043004c38a8f6d0d2e0624037802918d205743ce81610071004601e801300ca013402e806100da000400580330096004403b8189004207140bf82c515960f6c0648663000e04aa010c05300da1a3c02a8551031202ec33081d303ce017c09880730392008401f8087039a016a032c05d00c2)) (q (ReplayFast.packedGroup 4 0x43b4803d00b200cc002800f0012009c093806d16fe002c0594009800e003c01480770066001401780530012016403980bb000201c4026803f001a01b45b881cf001602cc0a48ae31946305c61d87d50f9e206c3e488351a5a017c00980d3009e007c300401380a601cc026803f0206051c09a400d800201c4025802f000e1a5c482876d00ea01a400c805d001a016c32a854b0a9a173c2cb400f806600140178053000e0164039800100261094005804d004202cc01f800f038a21243a287fd002a01b40a48139058605345764015801e001400580b3000e00cc0098021001200042128059038a21243a287e1005e014c039804d007e1a5c482807500fe01a40a1805d1916016c09581cb005a08ac02783d314f9003e002803300021094017802a800b0164035800f002e01b400281270df500160078017016e01b403580590066000400580b3000a005400d8137000e0004016858100ce0144024805b003a1ac41718156803b00b4028804900b61604486801d00ce3544249825b03720c1200dc01b010600b409b4017800a001c039806b00b200cc00580b301ea005402080530afe2dec0278667034e1e1a00ac05916aa017a007c033000201c402c800f001603c2007c03300b2005409f8007000201c4002803b008a012c03583ad00fa) (ReplayFast.packedGroup 2 0x14000806d00661a44026800700790006019803d00060014000802f0022014c34a804c800f00040118003010e019426c8081000e00bc0238024800700043b48033000a000403580590d0a1a2c344806d009a014c0388003011603d40938788800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h64 h125 h188
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z4141,Z925,Z925⟩,(R u1 Z1647 1),Z2404⟩,⟨⟨(R u71 Z312 71),Z3929,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1839,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z551 u140 140),Z4000,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u71 Z1999 71),Z2817⟩,⟨⟨(R u71 Z721 71),(R Z4070 u50 50),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2250,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3642,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z972 u148 148),Z4161,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1733,Z2433⟩,⟨⟨(R u65 Z396 65),Z3949,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1881,Z2683⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,Z1383,Z2034,Z2844⟩,⟨⟨Z761,(R Z4088 u62 62),Z761,Z761⟩,Z1547,Z2291,Z3300⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,Z999,Z1773,Z2478⟩,⟨⟨Z468,(R Z3966 u50 50),Z468,Z468⟩,Z1176,(R u6 Z1920 6),(R u125 Z2728 125)⟩,⟨⟨(R Z631 u69 69),Z4035,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1418,Z2158,Z2888⟩,⟨⟨(R u1 Z804 1),Z4105,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1573,Z2360,Z3324⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3912,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1054 u69 69),Z1806,Z2594⟩,⟨⟨Z504,(R Z3984 u26 26),Z504,Z504⟩,Z1213,(R u7 Z1962 7),Z2793⟩,⟨⟨(R u70 Z677 70),(R Z4053 u26 26),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1483,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z889,Z4123,Z889,Z889⟩,Z1616,Z2383,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4146,Z931,Z931⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3935 u62 62),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,Z1849,(R u60 Z2655 60)⟩,⟨⟨Z555,Z4004,Z555,Z555⟩,Z1356,(R u71 Z2004 71),Z2821⟩,⟨⟨(R u71 Z729 71),(R Z4075 u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2256,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3666,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z976 u148 148),Z1744,Z2444⟩,⟨⟨Z421,Z3953,Z421,Z421⟩,(R u71 Z1148 71),Z1892,Z2692⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,(R u60 Z1393 60),Z2045,Z2854⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,Z1553,(R u125 Z2305 125),Z3310⟩⟩,⟨⟨⟨Z190,Z3896,Z190,Z190⟩,Z1003,Z1778,Z2485⟩,⟨⟨Z474,Z3970,Z474,Z474⟩,Z1186,(R u70 Z1935 70),Z2756⟩,⟨⟨(R u6 Z647 6),Z4039,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1427 u124 124),(R (R Z2166 u105 105) u122 122),Z2901⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4109,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1582,Z2365,Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3917 u42 42),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),(R Z1824 u164 164),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,Z1312,(R u7 Z1971 7),Z2802⟩,⟨⟨(R u7 Z691 7),(R Z4057 u26 26),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z897,Z4127,Z897,Z897⟩,Z1627,Z2387,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,(R (R Z4151 u50 50) u62 62),Z939,Z939⟩,Z1720,Z2418⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3939,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),Z1860,(R u60 Z2665 60)⟩,⟨⟨Z562,Z4008,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),Z2016,Z2832⟩,⟨⟨Z745,(R Z4079 u42 42),Z745,Z745⟩,Z1536,Z2264,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3694,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z980,Z1749,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z451,(R Z3958 u42 42),Z451,Z451⟩,(R u71 Z1155 71),(R Z1903 u69 69),(R Z2698 u124 124)⟩,⟨⟨Z610,Z4026,Z610,Z610⟩,Z1403,Z2054,Z2859⟩,⟨⟨Z781,Z4096,Z781,Z781⟩,Z1563,(R u125 Z2322 125),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3903,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1025 u5 5),Z1786,Z2580⟩,⟨⟨Z481,(R Z3976 u62 62),Z481,Z481⟩,Z1194,(R u70 Z1944 70),Z2784⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),Z2170,Z2907⟩,⟨⟨Z873,(R Z4114 u42 42),Z873,Z873⟩,Z1587,Z2369,Z3378⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3921,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1077 6),Z1828,Z2627⟩,⟨⟨Z521,Z3992,Z521,Z521⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),Z2807⟩,⟨⟨(R u7 Z700 7),(R Z4062 u26 26),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,Z2230,(R u125 Z3155 125)⟩,⟨⟨Z902,Z4132,Z902,Z902⟩,Z1634,Z2392,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z949,(R Z4156 u62 62),Z949,Z949⟩,Z1725,Z2425⟩,⟨⟨Z368,Z3945,Z368,Z368⟩,(R u7 Z1127 7),(R Z1875 u5 5),Z2676⟩,⟨⟨Z574,Z4014,Z574,Z574⟩,Z1375,Z2023,Z2839⟩,⟨⟨Z752,(R Z4083 u50 50),Z752,Z752⟩,Z1543,(R Z2275 u124 124),Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z990,Z1760,Z2467⟩,⟨⟨Z459,Z3962,Z459,Z459⟩,Z1168,(R u6 Z1912 6),Z2710⟩,⟨⟨Z619,Z4031,Z619,Z619⟩,Z1409,Z2062,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z789,Z4101,Z789,Z789⟩,Z1569,Z2333,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3908 u26 26),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,Z1796,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z495,Z3980,Z495,Z495⟩,Z1204,(R u70 Z1950 70),Z2788⟩,⟨⟨(R u70 Z670 70),(R Z4049 u26 26),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u125 Z1469 125),Z2201,Z2911⟩,⟨⟨Z880,(R Z4118 u42 42),Z880,Z880⟩,(R (R Z1610 u64 64) u160 160),Z2377,Z3385⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3925 u50 50),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),Z1833,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,Z3996,Z527,Z527⟩,Z1328,(R u71 Z1991 71),Z2811⟩,⟨⟨(R Z709 u143 143),(R Z4066 u42 42),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1519,(R u60 Z2240 60),(R u125 Z3192 125)⟩,⟨⟨Z913,Z4136,Z913,Z913⟩,Z1638,Z2396,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z4142,Z926,Z926⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨(R u71 Z313 71),Z3930,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1841,Z2647⟩,⟨⟨(R Z552 u140 140),(R Z4001 u50 50),(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),Z2818⟩,⟨⟨(R u71 Z723 71),Z4071,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2251,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u148 148),(R Z4163 u62 62),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1736,Z2434⟩,⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1883,Z2685⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,(R u60 Z1384 60),Z2035,Z2849⟩,⟨⟨Z763,Z4089,Z763,Z763⟩,Z1549,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3304⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z1000,Z1774,Z2482⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,Z1178,(R u6 Z1921 6),(R u125 Z2735 125)⟩,⟨⟨Z633,Z4036,Z633,Z633⟩,(R Z1423 u124 124),Z2161,Z2889⟩,⟨⟨(R u65 Z821 65),(R Z4106 u50 50),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2361,Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3913,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1055 u69 69),(R Z1820 u164 164),Z2601⟩,⟨⟨Z506,Z3985,Z506,Z506⟩,Z1214,(R u7 Z1965 7),Z2794⟩,⟨⟨(R u70 Z679 70),(R Z4054 u26 26),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1484,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z892,Z4124,Z892,Z892⟩,Z1617,Z2384,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z4147 u50 50),Z933,Z933⟩,(R (R Z1687 u105 105) u113 113),Z2414⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3936 u62 62),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,Z1850,(R u60 Z2656 60)⟩,⟨⟨Z556,Z4005,Z556,Z556⟩,Z1365,Z2005,Z2823⟩,⟨⟨(R u71 Z730 71),Z4076,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2258,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3670,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z977 u148 148),Z1745,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3954,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R Z2694 u124 124)⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1394 60),Z2048,Z2855⟩,⟨⟨Z775,Z4093,Z775,Z775⟩,Z1555,(R u125 Z2310 125),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3899,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1780,Z2486⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,Z1187,(R u70 Z1938 70),Z2757⟩,⟨⟨(R u6 Z648 6),Z4040,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R (R Z2167 u105 105) u122 122),Z2902⟩,⟨⟨Z845,(R Z4111 u62 62),Z845,Z845⟩,Z1583,Z2366,Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3918 u42 42),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1073 6),(R Z1825 u164 164),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z513,Z3989,Z513,Z513⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1973 7),Z2803⟩,⟨⟨(R u7 Z694 7),(R Z4058 u26 26),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,Z2223,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z898,Z4128,Z898,Z898⟩,Z1628,Z2388,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z4152 u50 50),Z942,Z942⟩,Z1721,Z2419⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3940,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),Z1866,Z2666⟩,⟨⟨Z565,(R Z4011 u62 62),Z565,Z565⟩,(R (R Z1372 u89 89) u123 123),Z2017,Z2833⟩,⟨⟨Z746,Z4080,Z746,Z746⟩,Z1537,Z2267,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z981,Z1751,Z2464⟩,⟨⟨Z453,Z3959,Z453,Z453⟩,(R u71 Z1156 71),(R Z1904 u69 69),(R Z2699 u124 124)⟩,⟨⟨Z612,Z4027,Z612,Z612⟩,Z1404,Z2059,Z2869⟩,⟨⟨Z784,Z4097,Z784,Z784⟩,Z1565,(R Z2324 u105 105),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3905,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1027 u5 5),Z1789,Z2583⟩,⟨⟨Z484,Z3977,Z484,Z484⟩,Z1198,(R u70 Z1946 70),Z2785⟩,⟨⟨(R u70 Z664 70),(R Z4046 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2908⟩,⟨⟨Z875,(R Z4115 u42 42),Z875,Z875⟩,Z1595,Z2371,Z3380⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3922,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1079 u150 150),Z1829,Z2630⟩,⟨⟨Z522,(R Z3993 u42 42),Z522,Z522⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2808⟩,⟨⟨(R u7 Z703 7),Z4063,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,(R u60 Z2231 60),(R u125 Z3186 125)⟩,⟨⟨Z903,(R Z4133 u50 50),Z903,Z903⟩,Z1635,Z2393,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z4157,Z950,Z950⟩,Z1727,Z2427⟩,⟨⟨(R u1 Z370 1),Z3946,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R Z1877 u5 5),Z2677⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,Z1380,Z2025,Z2840⟩,⟨⟨Z755,Z4084,Z755,Z755⟩,Z1544,Z2276,Z3294⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z992,Z1763,Z2468⟩,⟨⟨Z460,Z3963,Z460,Z460⟩,Z1170,(R u6 Z1914 6),Z2716⟩,⟨⟨(R Z627 u69 69),(R Z4032 u26 26),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,Z2063,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z790,(R Z4102 u42 42),Z790,Z790⟩,Z1570,Z2356,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1041,Z1798,(R Z2590 u113 113)⟩,⟨⟨Z500,Z3981,Z500,Z500⟩,Z1207,(R u70 Z1951 70),Z2790⟩,⟨⟨(R u70 Z673 70),(R Z4050 u26 26),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u125 Z1470 125),Z2203,(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨Z882,(R Z4119 u42 42),Z882,Z882⟩,(R (R Z1612 u64 64) u160 160),Z2379,Z3386⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3926 u50 50),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),Z1836,(R Z2643 u113 113)⟩,⟨⟨Z533,Z3997,Z533,Z533⟩,Z1339,(R u71 Z1993 71),Z2812⟩,⟨⟨(R u71 Z714 71),Z4067,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2241,(R u125 Z3193 125)⟩,⟨⟨Z916,(R Z4138 u62 62),Z916,Z916⟩,Z1639,Z2398,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z4143,Z928,Z928⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3931,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),Z1847,(R u60 Z2652 60)⟩,⟨⟨(R Z553 u140 140),(R Z4002 u50 50),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1353,(R u71 Z2002 71),Z2819⟩,⟨⟨(R u71 Z726 71),Z4072,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2253,Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u148 148),Z4164,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1741,Z2435⟩,⟨⟨(R u65 Z405 65),Z3951,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1884,Z2686⟩,⟨⟨Z590,Z4020,Z590,Z590⟩,(R u60 Z1385 60),Z2038,Z2850⟩,⟨⟨Z768,Z4090,Z768,Z768⟩,Z1550,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3305⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,Z1001,Z1775,Z2483⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,Z1181,(R u6 Z1924 6),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z642 6),(R Z4037 u42 42),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1425 u124 124),(R (R Z2164 u105 105) u122 122),Z2893⟩,⟨⟨(R u65 Z824 65),Z4107,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2362,Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3914,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1056 u69 69),(R Z1821 u164 164),Z2613⟩,⟨⟨Z507,Z3986,Z507,Z507⟩,Z1306,(R u7 Z1967 7),Z2796⟩,⟨⟨Z682,(R Z4055 u26 26),Z682,Z682⟩,Z1508,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z894,(R Z4125 u50 50),Z894,Z894⟩,Z1619,Z2385,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z4148 u50 50),Z935,Z935⟩,Z1693,Z2415⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3937,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),Z1851,Z2657⟩,⟨⟨Z557,Z4006,Z557,Z557⟩,(R Z1369 u89 89),Z2011,Z2824⟩,⟨⟨(R u71 Z732 71),Z4077,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2260,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3689,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z978,Z1746,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z448,Z3955,Z448,Z448⟩,(R u71 Z1152 71),(R Z1901 u69 69),(R Z2695 u124 124)⟩,⟨⟨(R Z602 u5 5),Z4024,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1395 60),Z2049,Z2856⟩,⟨⟨Z777,Z4094,Z777,Z777⟩,Z1561,(R u125 Z2312 125),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3900,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,Z1783,Z2487⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,Z1189,(R u70 Z1940 70),Z2780⟩,⟨⟨(R u6 Z650 6),(R Z4041 u50 50),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1442,(R (R Z2168 u105 105) u122 122),Z2904⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z4112,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1584,Z2367,Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3919,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1074 6),Z1826,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z516,Z3990,Z516,Z516⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1974 7),Z2804⟩,⟨⟨(R u7 Z695 7),(R Z4059 u26 26),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2228,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z899,(R Z4130 u62 62),Z899,Z899⟩,Z1629,Z2389,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z4153,Z945,Z945⟩,Z1722,Z2420⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3942,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),Z1869,(R u60 Z2667 60)⟩,⟨⟨Z566,(R Z4012 u62 62),Z566,Z566⟩,(R Z1373 u123 123),Z2019,Z2837⟩,⟨⟨Z749,Z4081,Z749,Z749⟩,Z1538,(R Z2272 u124 124),(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z984,Z1752,Z2465⟩,⟨⟨Z454,Z3960,Z454,Z454⟩,Z1158,Z1905,Z2700⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,Z1406,Z2060,Z2875⟩,⟨⟨Z786,Z4098,Z786,Z786⟩,Z1566,Z2329,Z3317⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3906,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1031,Z1794,Z2586⟩,⟨⟨Z490,Z3978,Z490,Z490⟩,Z1200,(R u70 Z1947 70),Z2786⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2909⟩,⟨⟨Z876,(R (R Z4116 u42 42) u50 50),Z876,Z876⟩,Z1601,Z2372,Z3382⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3923,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),Z1830,Z2639⟩,⟨⟨Z525,(R Z3994 u42 42),Z525,Z525⟩,Z1322,(R Z1979 u167 167),Z2809⟩,⟨⟨(R u7 Z704 7),Z4064,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,Z2232,(R u125 Z3187 125)⟩,⟨⟨Z905,Z4134,Z905,Z905⟩,Z1636,Z2394,Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z951,Z4158,Z951,Z951⟩,Z1730,Z2430⟩,⟨⟨(R u1 Z379 1),(R Z3947 u26 26),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1879,Z2679⟩,⟨⟨Z577,(R Z4016 u26 26),Z577,Z577⟩,Z1381,Z2028,Z2841⟩,⟨⟨Z758,Z4085,Z758,Z758⟩,Z1545,Z2278,Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z995,Z1770,Z2470⟩,⟨⟨Z463,Z3964,Z463,Z463⟩,Z1172,(R u6 Z1915 6),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4033,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,Z2154,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z792,Z4103,Z792,Z792⟩,Z1571,Z2357,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3910,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),Z1799,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z501,Z3982,Z501,Z501⟩,Z1210,Z1952,Z2791⟩,⟨⟨(R u70 Z674 70),(R Z4051 u26 26),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1475 u89 89),Z2205,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z884,(R (R Z4121 u42 42) u62 62),Z884,Z884⟩,(R (R Z1613 u64 64) u160 160),Z2381,Z3388⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3927,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),Z1837,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z534,Z3998,Z534,Z534⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u71 Z1994 71),Z2814⟩,⟨⟨(R u71 Z717 71),Z4068,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,(R u60 Z2242 60),(R u125 Z3194 125)⟩,⟨⟨Z919,Z4139,Z919,Z919⟩,Z1640,Z2399,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,(R Z4145 u62 62),Z929,Z929⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨Z315,Z3932,Z315,Z315⟩,(R u70 Z1103 70),Z1848,Z2653⟩,⟨⟨Z554,Z4003,Z554,Z554⟩,Z1354,(R u71 Z2003 71),Z2820⟩,⟨⟨(R u71 Z727 71),Z4073,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2254,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u148 148),(R Z4167 u62 62),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1742,Z2439⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3952,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1146 71),Z1890,Z2689⟩,⟨⟨Z596,(R Z4021 u42 42),Z596,Z596⟩,Z1392,Z2039,Z2853⟩,⟨⟨Z771,(R Z4091 u42 42),Z771,Z771⟩,Z1552,(R (R (R Z2302 u41 41) u61 61) u173 173),Z3306⟩⟩,⟨⟨⟨Z189,Z3895,Z189,Z189⟩,Z1002,Z1777,Z2484⟩,⟨⟨Z473,Z3969,Z473,Z473⟩,Z1184,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u6 Z644 6),Z4038,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u124 124),(R Z2165 u105 105),Z2895⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1581,Z2363,Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3915,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R Z1823 u164 164),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z510,Z3987,Z510,Z510⟩,Z1309,(R u7 Z1968 7),Z2797⟩,⟨⟨Z686,(R (R Z4056 u26 26) u50 50),Z686,Z686⟩,Z1509,(R Z2221 u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z896,Z4126,Z896,Z896⟩,Z1623,Z2386,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,(R Z4149 u50 50),Z937,Z937⟩,(R (R Z1718 u42 42) u50 50),Z2416⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),Z1852,(R u60 Z2664 60)⟩,⟨⟨Z560,Z4007,Z560,Z560⟩,(R (R Z1370 u89 89) u123 123),Z2013,Z2830⟩,⟨⟨Z739,Z4078,Z739,Z739⟩,Z1535,Z2262,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z979,Z1748,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z450,(R Z3957 u42 42),Z450,Z450⟩,(R u71 Z1153 71),(R Z1902 u69 69),(R Z2697 u124 124)⟩,⟨⟨Z607,(R Z4025 u50 50),Z607,Z607⟩,Z1402,Z2051,Z2858⟩,⟨⟨Z778,(R Z4095 u50 50),Z778,Z778⟩,Z1562,(R u125 Z2318 125),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3902,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1019,Z1784,Z2579⟩,⟨⟨Z480,(R Z3975 u62 62),Z480,Z480⟩,Z1191,(R u70 Z1941 70),Z2781⟩,⟨⟨(R u6 Z651 6),Z4043,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R Z2169 u122 122),Z2906⟩,⟨⟨Z872,(R Z4113 u42 42),Z872,Z872⟩,Z1586,Z2368,Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3920,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1076 6),Z1827,Z2626⟩,⟨⟨Z519,Z3991,Z519,Z519⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),Z2806⟩,⟨⟨(R u7 Z697 7),(R (R Z4061 u26 26) u62 62),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,(R u60 Z2229 60),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z900,Z4131,Z900,Z900⟩,Z1632,Z2390,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z4154,Z947,Z947⟩,Z1724,Z2421⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3943,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1124 7),(R Z1874 u5 5),Z2674⟩,⟨⟨Z569,Z4013,Z569,Z569⟩,(R (R Z1374 u89 89) u123 123),Z2022,Z2838⟩,⟨⟨Z751,Z4082,Z751,Z751⟩,Z1541,(R Z2274 u124 124),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z986,Z1754,Z2466⟩,⟨⟨Z457,Z3961,Z457,Z457⟩,Z1163,(R u6 Z1909 6),Z2703⟩,⟨⟨Z618,(R Z4030 u62 62),Z618,Z618⟩,Z1407,Z2061,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z787,(R Z4100 u62 62),Z787,Z787⟩,Z1567,Z2331,Z3318⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3907 u26 26),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1795,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,Z1202,(R u70 Z1949 70),Z2787⟩,⟨⟨(R u70 Z668 70),(R Z4048 u26 26),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u125 Z1458 125),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2910⟩,⟨⟨Z878,(R Z4117 u42 42),Z878,Z878⟩,(R (R Z1609 u64 64) u160 160),Z2374,Z3384⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3924,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),Z1831,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z526,Z3995,Z526,Z526⟩,Z1327,(R u71 Z1988 71),Z2810⟩,⟨⟨(R u7 Z706 7),Z4065,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,(R u60 Z2233 60),(R u125 Z3188 125)⟩,⟨⟨Z907,Z4135,Z907,Z907⟩,Z1637,Z2395,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,(R Z4160 u62 62),Z958,Z958⟩,Z1731,Z2432⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z3948 u26 26),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R Z1132 u151 151),Z1880,Z2680⟩,⟨⟨Z578,Z4017,Z578,Z578⟩,(R u60 Z1382 60),Z2033,Z2843⟩,⟨⟨Z760,Z4086,Z760,Z760⟩,Z1546,Z2285,Z3299⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,Z998,Z1772,Z2476⟩,⟨⟨Z466,(R Z3965 u50 50),Z466,Z466⟩,Z1174,(R u6 Z1918 6),(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R Z630 u69 69),Z4034,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1415,Z2156,Z2887⟩,⟨⟨(R u1 Z795 1),Z4104,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2359,Z3322⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3911,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),Z1804,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z503,(R Z3983 u26 26),Z503,Z503⟩,Z1212,Z1958,Z2792⟩,⟨⟨(R u70 Z676 70),(R (R Z4052 u26 26) u42 42),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2214,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z886,(R Z4122 u42 42),Z886,Z886⟩,Z1614,Z2382,Z3390⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3928,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1838,(R Z2645 u123 123)⟩,⟨⟨(R Z550 u140 140),Z3999,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u71 Z1997 71),Z2815⟩,⟨⟨(R u71 Z720 71),Z4069,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,(R u60 Z2243 60),Z3204⟩,⟨⟨Z924,(R Z4140 u50 50),Z924,Z924⟩,(R u1 Z1644 1),Z2401,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
