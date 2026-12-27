import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175194287) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3473789) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 8117540287063797563540)) (node (node (lf 1433759) (lf 140754468700348) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 13422878792) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 999919527894007962)) (node (node (lf 819742003734659206) (lf 3178773) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855301943827497320592) (lf 123155503644696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13893181639) (lf 1144037465621381278)) (node (node (lf 14832345237) (lf 3424585) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 119859653066816) (lf 35737953443865) (lf 35737953443865)) (lf 7449747535) (lf 130857051930790))) (node (node (node (lf 303109) (lf 111225344864161882050265136) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 66526426882121)) (node (node (lf 10134659219) (lf 141304359002337) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 101715631349909) (lf 3178785) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674337476628) (lf 125355600674856) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 119310502125705) (lf 141302345490641)) (node (node (lf 14966579351) (lf 3408215) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703129) (lf 138551887888456) (lf 106115288703129) (lf 106115288703129)) (lf 1712209) (lf 131407411962027))) (node (node (node (lf 79790579942186610048679940) (lf 1859763) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 1089622) (lf 57727649128457) (lf 57727649128457)) (lf 69823350956079) (lf 136903762026697)) (node (node (lf 46732801187861) (lf 141303956119745) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 12886089792) (lf 7449468967) (lf 7449468967)) (lf 8338874188302428700867) (lf 139103322218653)) (node (node (lf 10404224882845128286226) (lf 3260715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 15772459235)) (node (node (lf 106113677910169) (lf 3539297) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455803985946) (lf 16643981398) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741) (lf 13429788191944442740780))) (node (node (node (lf 1417373) (lf 140754200232120) (lf 1417373) (lf 1417373)) (node (lf 828759099802173604) (lf 17046741118) (lf 828759099802173604) (lf 828759099802173604)) (lf 105015911309471) (lf 1558296054712582170)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 16107315312) (lf 62126769446959) (lf 62126769446959)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558581) (lf 139650191573046) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 130307497681093)) (node (node (lf 11476967587) (lf 3506545) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 15705342052) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456747122756) (lf 139104127590573)))) (node (node (node (node (lf 1335429) (lf 16040943823) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 990910679573102740)) (node (node (lf 1187857) (lf 1720444884026638398) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 1106006) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744829) (lf 68725987057755)) (node (node (lf 48930482233367) (lf 3211543) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 136349643374616) (lf 12148170915) (lf 12148170915)) (lf 44535120453701) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (node (lf 94300641436780481776779288) (lf 131954281152576) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7449862223) (lf 66527500738633))) (node (node (node (lf 1351813) (lf 141303419363565) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 12080685108) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 66526963769429)) (node (node (lf 10403111059) (lf 141304358969537) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 17046757502) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 123709890977997)) (node (node (lf 119309428007061) (lf 3391779) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447603) (lf 138549740404776) (lf 103916265447603) (lf 103916265447603)) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 35736342749209) (lf 3359067) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280857) (lf 123159530176596) (lf 136901614280857) (lf 136901614280857)) (lf 53331750395977) (lf 1071986469458493610))) (node (node (node (lf 7379382255801213173892) (lf 991319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826474012186542088) (lf 15033475168) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216705583) (lf 123709622395033)) (node (node (lf 99516071190675) (lf 9482770504547611443392) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14228267092) (lf 12819243183) (lf 12819243183)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 102814874558611) (lf 3211569) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (lf 129207314800843) (lf 1859779)) (node (node (lf 123705863938201) (lf 3506533) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559987) (lf 125358956118106) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609906966672) (lf 132507057873069))) (node (node (node (lf 253969) (lf 208915598770268) (lf 253969) (lf 253969)) (node (lf 828759099802157192) (lf 10201653272) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446953) (lf 16912621692) (lf 62126769446953) (lf 62126769446953)) (lf 125908377215173) (lf 69825364451415)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558569) (lf 12482953274) (lf 35737953558569) (lf 35737953558569)) (lf 14832738507) (lf 129757741858980)) (node (node (lf 12013854883) (lf 3408249) (lf 12013854883) (lf 12013854883)) (node (lf 35738222026805) (lf 139653278580836) (lf 35738222026805) (lf 35738222026805)) (lf 12544200349672429617172) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597575) (lf 17114718415) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 1777753)) (node (node (lf 663569) (lf 140203773386943) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 15033491552) (lf 3288703013) (lf 3288703013)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 84628054252200188107210760) (lf 3424537) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388627) (lf 100066832859176) (lf 12282388627) (lf 12282388627)) (lf 99135754527523827993837576) (lf 12986944728738600452128)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297269) (lf 116561655005256) (lf 136901614297269) (lf 136901614297269)) (lf 16040730831) (lf 66528037642281))) (node (node (node (lf 319495) (lf 141303419347121) (lf 319495) (lf 319495)) (node (lf 12282306727) (lf 12483338298) (lf 12282306727) (lf 12282306727)) (lf 9298023808193998979228) (lf 66526426865689)) (node (node (lf 14161240211) (lf 141304224751857) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 7969822186296669536392) (lf 3162407) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (lf 972891882211803272) (lf 141302345441441)) (node (node (lf 53328528777241) (lf 3277149) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 101553310987325458780586000) (lf 68727060930661))) (node (node (node (lf 630801) (lf 712759) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 1917061) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 1008925627771322520)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 14630920282) (lf 16040452267) (lf 16040452267)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 120407194820755) (lf 3473717) (lf 120407194820755) (lf 120407194820755)) (node (lf 100617327796375) (lf 12214517814) (lf 100617327796375) (lf 100617327796375)) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 3211631) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (lf 14295916739) (lf 139104127639757))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 12080701492) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 122610245066955)) (node (node (lf 84023517438318590189256710) (lf 3244301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 98966247473176) (lf 132503030849705) (lf 132503030849705)) (lf 8412670170696942895236) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3506497) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136297) (lf 15704997946) (lf 66524279136297) (lf 66524279136297)) (lf 15906513101) (lf 16040878279)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 17047568510) (lf 33539064504365) (lf 33539064504365)) (lf 121510330785989) (lf 69826572574767)))) (node (node (node (node (lf 873787397950718084) (lf 62129856913489) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 48934106603545)) (node (node (lf 1712273) (lf 1153061708313116862) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 1917063) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 119307817394327) (lf 3162395) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (lf 119310502125765) (lf 141302345490653)) (node (node (lf 10671579287) (lf 3473749) (lf 10671579287) (lf 10671579287)) (node (lf 101717107875993) (lf 125357748158536) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 131407546245291))) (node (node (node (lf 1368199) (lf 9445818464107209818288) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 13422862408) (lf 12282355879) (lf 12282355879)) (lf 35738356244511) (lf 66526426767385)) (node (node (lf 46732801122323) (lf 141304224686273) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 12215001142) (lf 3154468903) (lf 3154468903)) (lf 14161600707) (lf 123709890928845)) (node (node (lf 50029859676187) (lf 3457321) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163571348) (lf 119858847760436) (lf 846777897163571348) (lf 846777897163571348)) (lf 1486230763086635074) (lf 9445746397716005126304)) (node (node (lf 87046200935750735069642768) (lf 3440993) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405299277976) (lf 15033172054) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132505178595529) (lf 68727060930605))) (node (node (node (lf 1679505) (lf 17181909208) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 16644087928) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117047) (lf 52233044189211)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 15302008932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112713432342723) (lf 69825498701915)) (node (node (lf 981871590655615122) (lf 3408183) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828762948696850582) (lf 15704965174) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436448837) (lf 1603340847951945764)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (lf 981901281160872082) (lf 132507057823917))) (node (node (node (lf 1695889) (lf 141304224522429) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 12483354682) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 999920078253867210)) (node (node (lf 100615985488019) (lf 3162383) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 109961363914776) (lf 132504104607917) (lf 132504104607917)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023605) (lf 139650460008506) (lf 66524816023605) (lf 66524816023605)) (lf 8707854109071898132676) (lf 15973761222)) (node (node (lf 55528894275619) (lf 3375485) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 138555109113976) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237781) (lf 132507192090831))))) (node (node (node (node (node (lf 548883) (lf 140203907735759) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 3506557) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 990910679573217428)) (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 14227767303) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 1810525)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 125354526933016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 13893165251) (lf 1144036915530023070)) (node (node (lf 14832607389) (lf 3457353) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023593) (lf 123158187999296) (lf 66524816023593) (lf 66524816023593)) (lf 6375989323) (lf 66528037642341))) (node (node (node (lf 565253) (lf 13577312605488510795824) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 11274616837) (lf 25841275035683) (lf 25841275035683)) (lf 139100905971885) (lf 48934106505241)) (node (node (lf 10403094675) (lf 141304359002305) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 119307817394325) (lf 3211553) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387139475112755220) (lf 15704850472) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119311039013061) (lf 123710025113761)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184565) (lf 139651399532616) (lf 136902151184565) (lf 136902151184565)) (lf 53331750412361) (lf 129207851638955))) (node (node (node (lf 79791760533807327459983364) (lf 1728691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 14630469637) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956063) (lf 119311307448473)) (node (node (lf 83417800140907063963435012) (lf 141303419248833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 13422362641) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 139103053717709)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 136351522422836) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314784459) (lf 15369789635)) (node (node (lf 123705863954585) (lf 3391845) (lf 123705863954585) (lf 123705863954585)) (node (lf 1414164371881812010) (lf 16912449622) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 132507057873125))) (node (node (node (lf 1679517) (lf 140754200232120) (lf 1679517) (lf 1679517)) (node (lf 792726454291169416) (lf 1187847) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551866551) (lf 1558297154224209946)) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 16643981329) (lf 35737416605737) (lf 35737416605737)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813353) (lf 105565599039546) (lf 31339772813353) (lf 31339772813353)) (lf 100344827939109294114947140) (lf 125909316706469)) (node (node (lf 12013838499) (lf 3539313) (lf 12013838499) (lf 12013838499)) (node (lf 846779546229620890) (lf 131956697071716) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531274456747122708) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597573) (lf 16040943791) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 5973401623)) (node (node (lf 139273) (lf 141304358887647) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 53332555816989)) (node (node (lf 48930482233365) (lf 3277079) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170899) (lf 138548666662936) (lf 12148170899) (lf 12148170899)) (lf 48933166964805) (lf 53332555735073)) (node (node (lf 4228128799) (lf 3440973) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719541) (lf 136352327729216) (lf 106115288719541) (lf 106115288719541)) (lf 14027448523) (lf 66527500738601))) (node (node (node (lf 1613957) (lf 132507192107217) (lf 1613957) (lf 1613957)) (node (lf 11342766243) (lf 12214255621) (lf 11342766243) (lf 11342766243)) (lf 9298023808194401697948) (lf 53332287332377)) (node (node (lf 12013723795) (lf 141304358904033) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 10200743953) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 6789122479188201341064) (lf 3457315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995733) (lf 139649252048936) (lf 103915996995733) (lf 103915996995733)) (lf 936859236700815496) (lf 141302345474257)) (node (node (lf 53328528793625) (lf 3391835) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288604825) (lf 125358553464916) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 1062978719843958954))) (node (node (node (lf 7379454313395251101828) (lf 991287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582280) (lf 15301640197) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705567) (lf 136904298930329)) (node (node (lf 117108257235091) (lf 9482761497348356702400) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 704529) (lf 16040468655) (lf 16040468655)) (lf 46734412161093) (lf 9298167940976811344028)) (node (node (lf 120407060603027) (lf 3375413) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (lf 129207314768067) (lf 1859747)) (node (node (lf 123708011454617) (lf 3539301) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559979) (lf 15705260122) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906933904) (lf 139104127639781))) (node (node (node (lf 385041) (lf 208915598770236) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 11274616839) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 121510733439179)) (node (node (lf 47830836387863) (lf 3227913) (lf 47830836387863) (lf 47830836387863)) (node (lf 91880723694654925561987088) (lf 17046683665) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 4093878293) (lf 3408193) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558553) (lf 119859250413626) (lf 35737953558553) (lf 35737953558553)) (lf 15906480331) (lf 125909249589412)) (node (node (lf 12013887651) (lf 3424633) (lf 12013887651) (lf 12013887651)) (node (lf 35738222026797) (lf 16108044400) (lf 35738222026797) (lf 35738222026797)) (lf 121510599237843) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335443) (lf 17114718383) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1105925) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 53332287348821)) (node (node (lf 1187977) (lf 140754603065566) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15301640199) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 68725718605901)) (node (node (lf 84628054252200188107194376) (lf 3473689) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550824099) (lf 102265856147496) (lf 12550824099) (lf 12550824099)) (lf 99135754527527676485877768) (lf 12986944728738332016672)) (node (node (lf 10805829783) (lf 3375445) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 13422477384) (lf 106115288719529) (lf 106115288719529)) (lf 13893198023) (lf 62129453998121))) (node (node (node (lf 581639) (lf 1153054011731837136) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 12885426181) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 66526963769417)) (node (node (lf 7748434236364146507923) (lf 141304224751841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 12080021521) (lf 3288719403) (lf 3288719403)) (lf 14161584323) (lf 121510733455517)) (node (node (lf 7969822190145161576584) (lf 3375401) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 53330676293661) (lf 3318163) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084382990303170461848) (lf 138552693194836) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 101553901283135817486237712) (lf 62129722662989))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 16107044869) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 1117015867454554264)) (node (node (lf 99516339658901) (lf 3260675) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15033171985) (lf 12819226791) (lf 12819226791)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 120409073901723) (lf 3506485) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173263995074) (lf 57731139018789)) (node (node (lf 8265006124671624741008) (lf 3285391) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399583387) (lf 139652607492186) (lf 103916399583387) (lf 103916399583387)) (lf 14295916691) (lf 139104127639725))) (node (node (node (lf 9961593105864873607174) (lf 1711436585126035516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 12214255623) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 122610245066907)) (node (node (lf 87421443301523) (lf 3260685) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607919) (lf 100065759117336) (lf 132504104607919) (lf 132504104607919)) (lf 8412670172895966150788) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3522881) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136281) (lf 131953878499386) (lf 66524279136281) (lf 66524279136281)) (lf 14832738501) (lf 16040878247)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 121510330785941) (lf 1648386740299874350)))) (node (node (node (node (lf 1089541) (lf 62129722695761) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 1089553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 53332287348809)) (node (node (lf 1204243) (lf 140203706269886) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 53332555767837)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638464533) (lf 11274993704) (lf 31339638464533) (lf 31339638464533)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 12819095707) (lf 3490133) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 15705112648) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 130307900334283))) (node (node (node (lf 1630343) (lf 1153054011731607728) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 14227767301) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956091) (lf 123709622493385)) (node (node (lf 29139004497941) (lf 141304224555201) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 12482723857) (lf 4228243499) (lf 4228243499)) (lf 15235342531) (lf 139103322218709)) (node (node (lf 50031738724379) (lf 3506473) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 123157382692916) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410416455883) (lf 9445746397715736690848)) (node (node (lf 88521357631641) (lf 3473761) (lf 88521357631641) (lf 88521357631641)) (node (lf 1531963) (lf 15301640278) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 68726792429645))) (node (node (node (lf 1286277) (lf 17181909176) (lf 1286277) (lf 1286277)) (node (lf 97318121808009) (lf 16912449541) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117039) (lf 1558297154291458122)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 1916945) (lf 1450033) (lf 1450033)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3424567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552431766) (lf 131953610063926) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241787981) (lf 1603338648727093284)) (node (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (node (lf 102816351084699) (lf 136354475212896) (lf 102816351084699) (lf 102816351084699)) (lf 1744981) (lf 139104396091597))) (node (node (node (lf 1302663) (lf 139104127525053) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 12885426183) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 999920078253867162)) (node (node (lf 711652314142883974) (lf 3211535) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607913) (lf 116558433779736) (lf 132504104607913) (lf 132504104607913)) (lf 12027628456416746422278) (lf 1144037465621479630)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 109964048269376) (lf 31339638497305) (lf 31339638497305)) (lf 1695823) (lf 15973761190)) (node (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 139654620758136) (lf 68723839311925) (lf 68723839311925)) (lf 119311307415701) (lf 132507192090799))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735727) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (lf 95509714816837451367415836) (lf 972894631594852500)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 14228185172) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 53332555817045)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 15704719384) (lf 12282405043) (lf 12282405043)) (lf 927851487757353094) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 3490121) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023577) (lf 125357211287616) (lf 66524816023577) (lf 66524816023577)) (lf 7449731147) (lf 62129454227529))) (node (node (node (lf 1122437) (lf 13577312605488242360368) (lf 1122437) (lf 1122437)) (node (lf 10846892702916925472774) (lf 11275378728) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139100905971869) (lf 66526426882073)) (node (node (lf 12013707411) (lf 141304358969585) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 101715094446217) (lf 3244321) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387141674136010772) (lf 131952670539816) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 119310502109321) (lf 141302345490593)) (node (node (lf 8191210140627843104918) (lf 3473751) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101716973658265) (lf 14227783764) (lf 101716973658265) (lf 101716973658265)) (lf 62127843434569) (lf 1071986469458690250))) (node (node (node (lf 110512261243017) (lf 15168323762) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 14630821978) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 34638576148527) (lf 136903762026649)) (node (node (lf 83418980732527781374738436) (lf 9482770506747171700960) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 13422960712) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 139103053717661)) (node (node (lf 102815008792731) (lf 3457325) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091763) (lf 138550545711156) (lf 105015777091763) (lf 105015777091763)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 123708011454623) (lf 3424613) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414164371881811994) (lf 17046683734) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 139104396091627))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 828755251310133384) (lf 1187975) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 16644186232) (lf 62125695672361) (lf 62125695672361)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 109963645616186) (lf 31339772813337) (lf 31339772813337)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 15235063971) (lf 3252619) (lf 15235063971) (lf 15235063971)) (node (lf 855786745484361882) (lf 136354743648356) (lf 855786745484361882) (lf 855786745484361882)) (lf 1531272257522401300) (lf 9298240007368016167084)))) (node (node (node (node (lf 1204359) (lf 140203773485263) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472891) (lf 52232641372183)) (node (node (lf 270353) (lf 141304358887615) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 51133398294605)) (node (node (lf 84628054252200188107210772) (lf 3375385) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550856883) (lf 139648178307096) (lf 12550856883) (lf 12550856883)) (lf 99135754527527676485877828) (lf 12986944728738600517712)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974313) (lf 138551351017536) (lf 101717107974313) (lf 101717107974313)) (lf 14027448519) (lf 57731139051561))) (node (node (node (lf 73735) (lf 132507192107185) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 12214902838) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 66526426865737)) (node (node (lf 14161207443) (lf 141304358904001) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 10201735192) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (lf 972888033719779464) (lf 141302345474209)) (node (node (lf 53330676293663) (lf 3440987) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184553) (lf 15705210964) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 1071985919098699946))) (node (node (node (lf 237585) (lf 1040471) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 15301910628) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405495) (lf 136903761928345)) (node (node (lf 99516339626131) (lf 3162371) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 1187926) (lf 11745452199) (lf 11745452199)) (lf 55530505183301) (lf 9298167940976811278492)) (node (node (lf 120409073885339) (lf 3391797) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (lf 981897982156300482) (lf 15772442819)) (node (node (lf 7084274890716363292816) (lf 3309933) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609772716176) (lf 130307900350669))) (node (node (node (lf 647185) (lf 208915598639164) (lf 647185) (lf 647185)) (node (lf 32438613270563) (lf 11275395112) (lf 32438613270563) (lf 32438613270563)) (lf 7084410014100092207262) (lf 121510733439131)) (node (node (lf 47832447000599) (lf 3178765) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 17046839422) (lf 132503030849709) (lf 132503030849709)) (lf 7822338331541218279556) (lf 123710025195727)) (node (node (lf 6241361941) (lf 3440961) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023607) (lf 123157785346106) (lf 66524816023607) (lf 66524816023607)) (lf 14027432133) (lf 1062975421309026468)) (node (node (lf 15235113123) (lf 3449251) (lf 15235113123) (lf 15235113123)) (node (lf 35738222026781) (lf 16644915320) (lf 35738222026781) (lf 35738222026781)) (lf 119311307530437) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597587) (lf 9372026984762365821102) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1089543) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 48934106603593)) (node (node (lf 1319057) (lf 140754603065534) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 15301927012) (lf 4094009381) (lf 4094009381)) (lf 106115557171361) (lf 68725718605853)) (node (node (lf 101715094462613) (lf 3490073) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 105564391079976) (lf 12550824083) (lf 12550824083)) (lf 99135754527527676485861384) (lf 12986944727638820388896)) (node (node (lf 12819112095) (lf 3391829) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 119860189937736) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 66527500509225))) (node (node (node (lf 1122439) (lf 1153054011731837104) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 12885991488) (lf 11745419427) (lf 11745419427)) (lf 35738356244535) (lf 53332287234073)) (node (node (lf 1220629) (lf 141304224751809) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 15235326147) (lf 139103053766861)) (node (node (lf 7969822190145161560200) (lf 3408169) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (lf 50033081294923) (lf 8302034753247350751392)) (node (node (lf 53330676293657) (lf 3375457) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405433594024) (lf 139652204838996) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 114912858317001) (lf 62129722662957))) (node (node (node (lf 1286289) (lf 1693419987324829752) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 16107217008) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 1117015867454455960)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 15033573472) (lf 16040452263) (lf 16040452263)) (lf 97926681079912863791333380) (lf 53332690034775)) (node (node (lf 120409073868947) (lf 3522869) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 123157516910646) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436448843) (lf 59930162274341)) (node (node (lf 8265006124671490523280) (lf 3342703) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105015911276715) (lf 125359358771296) (lf 105015911276715) (lf 105015911276715)) (lf 14698569923) (lf 139104396091621))) (node (node (node (lf 1302673) (lf 141304224653533) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 12214919222) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 122610245001371)) (node (node (lf 100615582834835) (lf 3293453) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766697) (lf 102264782405656) (lf 106114751766697) (lf 106114751766697)) (lf 8412670172896167501956) (lf 140202833862815)) (node (node (lf 12684861595) (lf 3547567) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542185) (lf 136351925076026) (lf 35737953542185) (lf 35737953542185)) (lf 15906480325) (lf 15235342503)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 117112149942421) (lf 16175194347)))) (node (node (node (node (lf 73733) (lf 13577312605488510992464) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 66526963769431)) (node (node (lf 1543675923) (lf 141304359002361) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 119309428007063) (lf 3244315) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 119858042454056) (lf 33538661720085) (lf 33538661720085)) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 14966579355) (lf 3539285) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 131954818023496) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 130307900334251))) (node (node (node (lf 1122313) (lf 1153054011597390000) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 35738356211759) (lf 136904298930389)) (node (node (lf 46731190542357) (lf 141303956250849) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 12483436602) (lf 7449468971) (lf 7449468971)) (lf 14161633475) (lf 123709890928797)) (node (node (lf 50031738740763) (lf 3522857) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 125356405981236) (lf 846776247694688404) (lf 846776247694688404)) (lf 129206509478091) (lf 9445746396616225063072)) (node (node (lf 106113677910173) (lf 3490145) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638710399003) (lf 1917014) (lf 34638710399003) (lf 34638710399003)) (lf 123709085556937) (lf 68726792429613))) (node (node (node (lf 1417349) (lf 140754200232120) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 16912523388) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 1558297154291458074)) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 1917073) (lf 35737416622121) (lf 35737416622121)) (lf 125907571876035) (lf 53332690001999)) (node (node (lf 981886983952621714) (lf 3227961) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855784546461073558) (lf 136351656640566) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241755205) (lf 1603340847750348836)) (node (node (lf 1306066984232058915) (lf 3457393) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 855787295844221098) (lf 138553498501216) (lf 855787295844221098) (lf 855787295844221098)) (lf 51133264076869) (lf 139104396091565))) (node (node (node (lf 1433735) (lf 140754468831452) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 12886007872) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 999920078253801626)) (node (node (lf 819738705199775878) (lf 3260687) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7084346957107568115856) (lf 10201251864) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113812943986883) (lf 1008928926708908190)) (node (node (lf 14832378013) (lf 3211591) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119913) (lf 116561118134336) (lf 66524279119913) (lf 66524279119913)) (lf 5436465227) (lf 15168225446)) (node (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311917) (lf 139654889193596) (lf 68723839311917) (lf 68723839311917)) (lf 121510330671253) (lf 17114734831))))) (node (node (node (node (node (lf 1204357) (lf 17114718443) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3359103) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 990909030104334484)) (node (node (lf 927837191354318982) (lf 8523735135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 704519) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 53332555817037)) (node (node (lf 31338296188951) (lf 3162391) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 131951596797976) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 53332690051105)) (node (node (lf 1302559) (lf 3539273) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 15705047104) (lf 66524279021593) (lf 66524279021593)) (lf 6375989319) (lf 62129454227497))) (node (node (node (lf 1220741) (lf 13577312604388730732592) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 53332287332425)) (node (node (lf 14161191059) (lf 141304358969569) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 17046683655) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 119307280490633) (lf 3277089) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 136350717116456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 972891882211819716) (lf 123709890961617)) (node (node (lf 1318945) (lf 3539287) (lf 1318945) (lf 1318945)) (node (lf 136901614280873) (lf 119860995244116) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192783) (lf 1071986469458690218))) (node (node (node (lf 6198790635083801870468) (lf 1040505) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 15033171973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705591) (lf 136904298930377)) (node (node (lf 83418980840616371454885892) (lf 9482770506746634698944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 14227767313) (lf 11879702695) (lf 11879702695)) (lf 55530236715075) (lf 9298167940976811344076)) (node (node (lf 120407194837147) (lf 3178801) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (lf 129206509461699) (lf 1925347)) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414163272302936090) (lf 123159932829786) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855378520966094717072) (lf 132507057873101))) (node (node (node (lf 918828892453732484) (lf 68726792364093) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802173576) (lf 10200743943) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446957) (lf 16912449553) (lf 62126769446957) (lf 62126769446957)) (lf 125907840344261) (lf 52232909938767)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136309) (lf 116560715481146) (lf 66524279136309) (lf 66524279136309)) (lf 13758980293) (lf 129757741859012)) (node (node (lf 11476983971) (lf 3375481) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 1531274456545656852) (lf 8855504637150434525356)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 12617996333166656798742)) (node (node (lf 401425) (lf 141304358756543) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 15033171975) (lf 7315234859) (lf 7315234859)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12282388643) (lf 98967321215016) (lf 12282388643) (lf 12282388643)) (lf 99135164195684672269221896) (lf 12986944728738600517664)) (node (node (lf 6375858207) (lf 3211601) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 139650862661696) (lf 101717107974297) (lf 101717107974297)) (lf 14966989007) (lf 66528037642313))) (node (node (node (lf 188423) (lf 141303419347153) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 12482723845) (lf 11745435815) (lf 11745435815)) (lf 9298010295745849426076) (lf 48933972287513)) (node (node (lf 12013756563) (lf 141304358772929) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 7969822190145161576596) (lf 3309861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (lf 972891882211819656) (lf 123709622460577)) (node (node (lf 35736342732825) (lf 3490139) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 1941613))) (node (node (node (lf 368657) (lf 1040439) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 1916933) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 1117015867454554312)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 14630469649) (lf 12819226795) (lf 12819226795)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 102815008776339) (lf 3424565) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841239) (lf 116560447045686) (lf 105015642841239) (lf 105015642841239)) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 8264866511433774596240) (lf 3342701) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399648939) (lf 136354072559706) (lf 103916399648939) (lf 103916399648939)) (lf 14698586323) (lf 130307900350637))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 12080021511) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588751483038) (lf 121510733373595)) (node (node (lf 84022336846697872777953286) (lf 3195149) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783081) (lf 92369177608216) (lf 106114751783081) (lf 106114751783081)) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 6241624093) (lf 3473729) (lf 6241624093) (lf 6241624093)) (node (lf 31339772715033) (lf 125356808634426) (lf 31339772715033) (lf 31339772715033)) (lf 14832771277) (lf 129757741613220)) (node (node (lf 8338730055520019054755) (lf 3473785) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311931) (lf 16913350780) (lf 68723839311931) (lf 68723839311931)) (lf 119311307530389) (lf 1957999)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1106053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 66526426882133)) (node (node (lf 1450129) (lf 140754602934462) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 1916935) (lf 7315365933) (lf 7315365933)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 119307280507029) (lf 3522841) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 109962437656616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 14966595743) (lf 3424597) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 123158724870216) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 131407546245323))) (node (node (node (lf 1237127) (lf 1085498367919390896) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 13422362629) (lf 12282290339) (lf 12282290339)) (lf 35738356244527) (lf 66526963769369)) (node (node (lf 46730922074131) (lf 141304224686305) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 12214255633) (lf 7449485359) (lf 7449485359)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 1269787) (lf 3424553) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 12080300084) (lf 846777897163571364) (lf 846777897163571364)) (lf 50033081278531) (lf 9445746397716005191840)) (node (node (lf 87045020344130017658339344) (lf 3408225) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150418326558640242840) (lf 14630469718) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 123709085573321) (lf 68727060930637))) (node (node (node (lf 1417361) (lf 141303956054201) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 16643981317) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 1794139)) (node (node (lf 117110136316053) (lf 3326211) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 15301640209) (lf 16040583343) (lf 16040583343)) (lf 97926681115943859833552900) (lf 53332690034767)) (node (node (lf 837756402579759250) (lf 3359031) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530070) (lf 125356540198966) (lf 855785096552530070) (lf 855785096552530070)) (lf 5167996997) (lf 1603340847951945796)) (node (node (lf 1335331) (lf 3375473) (lf 1335331) (lf 1335331)) (node (lf 105015911276699) (lf 15705309280) (lf 105015911276699) (lf 105015911276699)) (lf 14698569875) (lf 132507057823949))) (node (node (node (lf 1433745) (lf 141304224653501) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 12482723847) (lf 129204227498147) (lf 129204227498147)) (lf 96716463925156082222497824) (lf 120410684874907)) (node (node (lf 100615985504407) (lf 3326221) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 105563317338136) (lf 132503030833321) (lf 132503030833321)) (lf 1630279) (lf 140202699612367)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542169) (lf 138550948364346) (lf 35737953542169) (lf 35737953542169)) (lf 15906611405) (lf 16040648871)) (node (node (lf 29140078338083) (lf 3219847) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237829) (lf 140203907735787)))) (node (node (node (node (lf 172037) (lf 13577312605488510992432) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 10200743941) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472877) (lf 53332287348761)) (node (node (lf 1812111379) (lf 141304359002353) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 88520954912905) (lf 3277083) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674337476644) (lf 123156577386536) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 114912455614601) (lf 123710025179297)) (node (node (lf 12819095703) (lf 3359063) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 136352864600136) (lf 106115288703145) (lf 106115288703145)) (lf 8781650092566125297862) (lf 130307900137643))) (node (node (node (lf 40134926082057) (lf 1859795) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 704517) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 123709622493337)) (node (node (lf 46732801155093) (lf 141303956250817) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 12885426193) (lf 4228243495) (lf 4228243495)) (lf 15235375299) (lf 139103322218701)) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 15704948788) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410282221763) (lf 1876195)) (node (node (lf 123705863954589) (lf 3514795) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576050203) (lf 16107044950) (lf 34638576050203) (lf 34638576050203)) (lf 132505178579145) (lf 13429734148748914294828))) (node (node (node (lf 1679493) (lf 16711876792) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 17046683653) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 12765570287955624935450)) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 16107044881) (lf 62125695688745) (lf 62125695688745)) (lf 117111747289283) (lf 69825498701911)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 13134568226422339960868)) (node (node (lf 11208532131) (lf 3482023) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221082) (lf 139653010145376) (lf 855787295844221082) (lf 855787295844221082)) (lf 51132995510293) (lf 139104127590605))) (node (node (node (lf 1695879) (lf 140754468831420) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 13422362631) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 990912328639266970)) (node (node (lf 819742003801809030) (lf 3326223) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8855234388183685070992) (lf 119856968712216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13490512067) (lf 1144037465621479582)) (node (node (lf 12684861589) (lf 3408201) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119897) (lf 12885606464) (lf 66524279119897) (lf 66524279119897)) (lf 6376005711) (lf 15973531814)) (node (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 990910679573217476) (lf 16175194319))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x288c5198ce5144e0dec67b4ce581ca28fc0768a2b0212288c5198cf319c125361f983c491bb0d7c010801f1a76237451383771466230445a88a9117e30d45238a5b14be294c51786df07e6342c1928a3b129a190446d8a37136e23962d7871291bb31ec68f838119c9042630580e5147e03b4515810911ba21644728c9514652396010801f11ca06d4523863d147633a45138ca9199d2396011801f003a044c486890f11ca236c4d4899519d2289c68a8d3f07ce296c44086830bd228ec31e86b1148e290c6a1c6d50cb9237646e8cea9a7f0fec68a48dd945634fc42b8d431a3e007400f8113122223744b68d4519c20d5c513830d1a2a0fa45174d45886611ec4268a5f113a118c52d83ef145d34fe69f8d43836a347a6a0c8410f4d34fe68f8a2b1a5a289c68a83fb1927296c44e8c929a7b26544fe89b69a770d7c42f4cb19962254a69cc3051881182e3058a3e9a6f104c4414d3582aa0f92699c7d700cd34c620e8880927b238c49e4d2f8f8620da49bc9ed126d34b61c8885e9a570c9c660cd2910d9042651f81091981349627487669a031f6c6804c9b88b2331a084c109147e182c0768a2b01ca326c2198ce1144e34945198397186a0d6c51783bd1a2a0dec6724d29982e253a692c433026e0ddc68a83e7077a28bc18683de993728fc0768a2b0212182c0728c9b06be349452f885b193622a45198a2386ee0e045138a23046231ea685c6991a16333a693cc17132d34964268a3e9937007400f8113122223744b68c9b19d2289c48788db129a00841914c35889a30d2691c2310ef53486186846307bd326e64d8d1f946622a46494c9b826e11ec4268a5f113a296c64d83ef08c628ba68ec75b138624d268dc59b1075346640888929a2f0fcc64e4cb3846232ca68ac021003e007408983271a27340c4874d1185a6021a687c35f10b5343646e89b89a17266c43688e1140534261c8885c9a0f340c4b54d0587462172681c9fd1299270e4fe89c29a031f740334915937e245267fc61110b133f6274876a99f723744f5491993ea246267cc9eb13da25b264dc3e707f60fbc5138a2f14270c1c1ef491b93ee246a084c0e5020e042451f80ed1426326a677c30d081a0f7a64dca33145633bc6798c9a99ef336c5114c9b948e28cc51581370042007c4248a57072e33841ab8a2710860c3464d8a2f197a296c1f98323129e23744ff886d0d061a245218a4f0a9619fa67ac30d06ae125c1ef4cef946628ac0d38cef19e711646494cef946628ac010801f1092295c1cb88c119c2128451383e719de0c9a678c41307bd30d61868356942730d40da8a47147e03b45158109020e008400f8ce714ae284c52d8ceb19d2289c67783fb064d33be4a988e11336333c51d8ced8c7a2162675ca47114e324a509ca13192533a61c8885a99cb08c45114a1391662864509846908d6021c3798ce499cf212451f4ce5912620345274ce389d6019a61aca3f036a291c61a8c9299c30c141c8835699bf0fbc436493992a2092446fc8df127130d64248a57114e28645098897112a1bd461a8a4e99bb1f840334cdb875a216a66cc39306b5335e3fe889499ab1b0c43e4cd393fa27ea668c8c110b1333e011801f0bc93336453885899970e8c42d4cc988a6309a663c30507160d5a662c39308b20d6a661c7ef0ef532ee2e78cba9983212452b4cbf8a961a0265ec8b510b532ee353867a92ab238c4aa4cb985f6099a65bc41f00cd32d64fe894d064532ce182838d06b132c62f28caf91c2266a656c8b510b932ae2f289c7938e277c4cc4ca98646329e4cd8ca5937e254a651c9fd132932861d3885e993f31144a84a079412281a46ac8d502853276344886c9937284c00d8c9986220c3c00c4c97916a32561cb885a9927213452f495f91ca257a648c7fd0efd323e451887c991b008400f832299170e5c42e4c8989d214c2643c93b130b23844c24c858f9621fa641c64110b132061d18c7f917e216a63ec7fd1075250620e84a691ab247c46a894104dd31ee182839106b131e645e885898ef0fcc18f4c758ae6019a639c4cf0eb531c60c186cd0ad215dc3d54c6f914e192c42e4c6d81a2180a62dc56918b531ae3b587690aea1f640334c698ed61da42ba84ec98c3166c6304c679026166c0434c6585021eb2631c7f50f59318616b808698bf22944494c5d84f60f9262dc56b10f9316642183d10cf5315e3a2884498ab200c44f889298a72c0405f8b3a98a302d42f14c4f83e21db2626c0ab1089312e05a83229893060c1ef4c4782aa19ea622c8df138d310e3d0889498831d1c4224c2d800a08046164c3f8bae175400c4c3d8d6a019a61dc417185530e61898315003130de3d387ad055a15ac0334c35901e203404348fb91f623be02988d191a223ba466c8cd000930ce3a6854b0f5530c63a6874f003130be0028c2d80a623344fa88ec92af28244ab4c2b8fa61f440334c298a921bdc33c4c27860e101c1ef4c2590823042611c7b118430fec4354c1f899e2e5a60ec4fd183715142604c1991f601ca60bc8dd13fd305625a84b10f49304e115877c982308c43be4c0f840a0cea606c2130ed5302e1bc8b4a98132d2c603c383162130166028bb90c662e4a602c61d0c422e5a601c36706da2cc25ffcbff18022e9430e8ba8980318a430b8bb897ff2ec45e0861317b5) (q (ReplayFast.packedGroup 6 0x1a0c03a8a650da619945668e151c422b846ea8ae51c562b0470f8ab918860e441828e2f155a17ac38c888f15aa338430f8e2d01f626dc06888db067227ec71345eb9c3e2ae462183051baa2b941c88e2b1c2a199470b807900ee01d402b80551a1218f42fc85eb0dfa0ce419d8669085a2114231889503ca0f943d082849887387c55c8e2b1c2a385c03a805900ae01542188e33157a348418684630cd205646e886cd00261c6403b8057108a0f7462182849c67385c5748e2b1582387c55c8dd515ca19947108ae1159a1b4c3418cdf13f6236c4db8e3315aa18f46eb4e339c661c3438785af036a2b1455686411c6138ce308861f155a38c61ce885e9c5f025404983a90c8a383a716c09501261c3438785af036a2b1455686410752383a715cacd1c2a37545728e251b9538a63d787689c4f0f9c70b8ae90d0621b2712c8a9012e025422c83970949388e1f9886c9c4338545668e21114a373a710ce151c37026404b8e1a9c3f21445664e198f5e386441c4e1d91b627ec4344e1b907638663fb8adc9c2f199403c80750d621aec37e4e158cca01e403a87010d4e1c0a709ca0512aa0c7a708cdfb1571383e06b81349c1b0fec705c70f1c1321b4703ccd3136d381642c885f072e231a319c5af0c661c32470c8e11379380e219881f1c031fbc44a4dff83fe1d626fec84715c937ee4278aec9bf318ac6ec4df7817e0c8a6fac6271be716bc386495b93da256a6f8c1ff063e327c6394def8e8e1e92686c84715d9199656686650d9f2134576466580b2015433286d10dde1b3a332c07500f2343437e8667159a19946e78acd1bde0c3c6e54def913a2b74403884100ee015c44a87ad07aa0a0a470cda311c227826f6c057143a078c10b46658cca37aa08ec129023a02ca6f5cc4115b937a605f83911569324e64989949b93372456e4d0d959a1c5c6864de7860a379639f88449bbb37545724d0d9bba373a4f5cd0d13d537766eb8ddc9bc700fc0ff8ce69bc307fc3ad4ddf85d2092a6eec07900ea016402a87010da2376e44e88589bb306d43874dd78e3221626eac84915991996566807900ea016402a86650d9e1c0c36488a10e2e212442c8ae49ba71eac56e4dd180ea015405881589b9f21245724dcd80aa287405380e09b97214455c4d7b80f201dc02b8895112621fc43e8dcb07960a0c0f581ed1af61e926e5c07900b21ea43d38667097e15326e4c099012e1fdc3e288389b8f0ba440f4dc5899e17826e1c6ef0e71370604b80931b7f0e6c6b44dbd8bae055a6ddc39b06b136e61f388829b6f0e9c42d4d83812e024c1af83731b0536d611b87809b6708dc3be4db18d562202472c1b511c936be2a786809b5b227c43f4973913e21f2471c8e312e536ae34c85e31a4e21c260bcc17138936a604b809510a2213455c8aed08b222a42524da787220c1419b4da58b5e20726d1c5af104d36864278ab89b3f212c55c835f07062ac404b80930462097a6cec4cd0ead366e34184c30c0d36663d788829b2f0c2418580189b2b22c442d4d93836a120247dc8fb00e5364614a82910901363e1d382689b1b02fc2f24d8b87d211ea6c4c37907d20c7a63ec099012e227c63e4d878d0a1782476c8ed00a5361622984a29b07099c1188ab89b0302fc2f148cf99561d5a466c8cf119935fe1fd886c9afb02fc1904d7b908a12f46af866b10f935e60ff8d731aef327c3ac4d75887622226b9c0bf03fe0dec1914d7193ea2622215c4b10ace13ca214c42b00c210a21a6c1df069a0cea6b7c5cf0cf5335645c8d6d196e1f6c66a4d6d910221fc3628d009ad70e4c6b4c23104cd32de2108cb69acf15c42b687669acb20046b1c2350ef535861c983549abf316c2a64d5d8aee019c36087ea9ab72e4c6acc6471771355e2b984f29a7f34fc6aa8b170f0e2e626aac7930f0a2c826a9c801107535465d1878d17d134fe69f8be29a97351c3ef87e11a95353e014802b14721e345268d4d8e7e1daa6a5cc3d00ce352621088809a8f21f443f841f187935161bd803f022534fe5ce878d164930f635b8c3c9a77200c2dc883a9a57116444b4d1f883a0ce268ac5010ef1343e41f86049a1713743b54cf785ea09a2649c8db136e1c3a4c1c9df1305296e3d7876694a71b543874a3b8d7613a43044a378ffa1dea519cca313d1289e15480668c1708843bd410794ae182c0838d0e8c1b08841ac41078c16295c306835f020e287c5138a33118222d445488bf148e296c52f8a53147e1b7c51b885e944f0d7c0838a1f147e217c30886450c9628ec5238c9307f6342a306ca570c160d7c513885f0c221832305ca570c16041c50f8a3f1a2a216a675c7f718bd182e52b8a3f19d6182c68f4a378c2228da305c60b144e041c50f8d2b0c8a28ec67b8c929a57217c0838a1f1a2b0e744288a2a99ef0fec34c8021003e34aa4d1c9ed1345333e1d4885a933f28244cf4a378c8a193451d8a37199e1a642d789971a1a1c32305c107143e0ea442d860b0c1b28fc0838a1f0752008c00e884d14be31bc44e88a5148e296c529885f0c8a193451d8a37199e1a642d7899511b625fc4db850f0c1a1c32679c3a910b9339e174824c99cb084c3b44107820e339c52b4a238e82211247fc7fd112523761f783c491b30c1c2038336821301cc46c88fe820f28fc0768a2b0c160394084810711ba) (ReplayFast.packedGroup 6 0x3fa07ec03701f908ee01c823a820300dc08044ed805613b2071c02701c50c0604b8300843f00a410f41d1812a0742279c02b09e513be01584ee89eb00ac27a421d8052087210cc0290431086e014821a842f00a410b41cf812a073a77fc0271dfd3a462b38e90885700ac2154f3d85360c0279dc1b506ee11ea79cc1830da23cde03284309e6b01140994f338a9219e2798c5490f493cbe2ce858f10753cb641a859110793cae4268ba49e5315243a388090f493c9e3a387809e4b12bc3be4f23808a04d2790c22109ee1df278fc21104d13c763cc87689e37384c4354f1989ce35324f6c79f0cfd253e4f6894e9e2f08443b44f1582e21282789c84f169d3c463e687a50ace1d9a787c19d07bd3c363e387c900cd3c2e615887e9e1309e41ee48f991f201ca26bc2a1050912ae28985150956135a4d9c69f080621b247ac053136623d2783c689174d1cbe397883c9e0b20d42b8883a93bb27744ef89ba9dc3065c2524d4190a22e924a4cee110392346175805311a225224fbcd4107b925e64c789f712f13c0e206887e9e0319344304eff814605cc0704efd808a04aa77dc1e903ce0f7277cc8410e821d1414283dc9def1a244344ef590a22d3a779c64d10bd3bc6403889a9ddf16f439a4eed85020f720e7c19102e2073a775c3931db53ba63d88ee29dcf23044304ee5861a3b6a771c81f1dc321ac76fccd313b13b7627387669a670f941ee8175186d1f963e587a68fb31f6469947e38fc601943f24edb84620d5276cc7871b8d3b5e22383c49dab3b3c769c84f1da321445e24ecf96a23b364268b609d972d24764c85116d13b1e4248ec590962d42761c23706b93b0603180610fcd3afe2e786b1110235bc75ec679055a05d462d80669d771cfc280877c9b671d2c6d94eb98a0a16342cd88369d6f0b441424eb58d8a1b0c0334eb38d7e1b040334eb1892e12241aa4eaf80c601942134ead834611ba755c6130bc13aa619d833702fe0372753c45701ee0d5a752cb7107de2e1a634cc691d4700ac3b54e4f8ae21712285c41d1c9d142628585090e193a861038768932b27f44ca85e09a2300e46884e9f900a119444a4e9d804e00ac3024e9b8c4e371274cc46b112d37264528dc89d2f2a840434e958cf619f425e854e9d2705d433f48f993ea23e2748c4b10a9d3a3e5e7864117293a36013817f1a013a2e013802b0c0d3a2656686651b9d242e03980ef11fa274c48549c78bc2271c3ad4e8788c60d72742c3d702ad3a0e44e88929d03229442c4e7f8b5e1ebc73bc2e9104d0cce199876a9ceb0f9c4384e5d8f862b72332cadd0bd6199473a8d978d9e2b3261cca1d14ca365a332c6651cee2b743a38d09159a17ac02a80590da2173c4228c391cba190442f8e7f0d9d39763a38a6500f2141461f877898731d1c02b80590a961a0473083db1c56318c3f6466595ba1d1c6848acd00ee015c50e8a650cca2ba43e58769187230fe40386ce98731d1c3bd8c3f1871199656e8e770e8e342456685eb00ee01d402a805910ca1b442e78845109a2bb4403889311361de433288a91cba11b2697c099012e1fd46974e7f9a122b743a3805500b239dc36885cf108a17ac03b8075100e224c44d866511520d142364c898c82322273bcadd159a17ac73b86ce9cfb1ec42678e7b90d239e669385e0932f27b44cb4e77914e396a70ec81d1c3a276273ac89d1cb539ce30f8dd8987f077c61f4e718f0a21a4737cc170eb127164f689c4922327b44884e5d9cba326425b86809cdb22a442e4e6b917e2162734c3b310bd38b64ff89ed1c5926064f68980987321143d287a70a9607ac61c4e6788b23882732c7a307c9398e3a38adc9cc301d402a8e5f815e055a64cca1d14ca326272ec07500aa0c3418881569cb7201c4494e59860a211272bc30d1089395626785e89ca728745328d97108937f66fe8aec9a1334246ee48ff913e23fa728c3171089393e209846c9c8f390c4b74d099c8e342442c4e47959a391c726c89d0d9d37ce30d8df29c2b026404b87af1c2a20da723c5eb0132342404a805500b2391a725c22b0ef539261838a228c7318e442a4e478d9a1cec722cacd1092213457288a715d9322604c80931911390e4ef89dc9c8316bc2864e3f89621d9a71ec307108930e661c8282946728cc2f04e3b91421cea71cc30b108938de3ea8099012e22c441e4d099a122b32606c73f181932962f1899b933632941904d8389861782684cd830e5217ac68486ce9283025c04a83a3128138d600980170bb126264fa89890a71360e02a80590d9a17ac6ea8ae5159a360c3674e158fea2b726c1c89d1a13310c4494c31909a2b324f5c1b50e1e27ac42a49fb870e360c55849bd914634aa46dc9bf1379199668484631572016402a88db0cca1b3246dcd0908c62ae446d8665914e199246dcd090bd6299402c8055143a1b442e788db108a30e41eb8e1491b734242318ab908a6223421985eb11b6317c33248db9082015402c86d10b9e2b545748ac10bd61a0c5328057143a2b844658add18621d040aa8ad90d021ec43d183e307ce10c44398e2f13f62ab446d836b036a25ac23d4e33802a05546d74e2d929e0c82715c8430a9630cc1ed86809c4f0c34710c84b1571385e27187669c2b1a042a58adc9a1317ac44d8c43900e2b723d0c7b10ead19964258ae48bd7))) (q (q (ReplayFast.packedGroup 6 0x6d408850298d0e409e2d4870ca04b1dac3b390238556085a810cd670b89407e1748478a03b0fc480dc1fb063d40661748a74a02b1f2c80a8eb510f9405e5f585af173540563f0874110fe0aa414f876d0f4e1eac27185971abd404e69e85e0a023130c0f88d4ca01f060c364500d8476402e00b81df18d140268048ba90c2a2e5a804c6130c362e42803c2e906ea11e27facacd14823fd2802c9031239400e2cd8504a00321445ad4fff8e7e1de27fec2e91b453fee2e884e309813fe639f87669fef21041ab4ff59fc22ef27f9c85d072e0e7457b4ff18c8a3fbe1ce885c9fdb03941ab413f827e30ba7f5c6451fb53fa65308aed17e23f845c74fe78b5e144a7f2cb59145a2ae47f04fe3812202343894fe19f9e1b143618c2b196e21fa7efcbd517761b545e44ad195a20044006800f12c5001626a800512f53f7626a8989931225da7edc3af10b93f667958bb49faf21345db4fd597d23f4e4268bba9fa30e7442d4fcf90fa22042108c2a9f9b316c26085750ae621f27e5c1b711ae249a7e4cb390daa2cda7e3cba9174e1b545d24fc5900e2ef27e1c3e915193efe7df8fc1178e1ba45dc4fc18db21b7c5db4fbf97be2f1436a8bd29f7b09cc3d44fbb97b61a245e74fb98b1e16642974fb7886a0fbc23c4fb5962a1e1c5c44fb3850234ca7d8c5ad0b4e23ea7d7c523106d3eb606c841b06713eae4258b609f5306740ac4fa797be1a245e94fa589d61db27d1c2d105aa07ba7d0c2350f013e7e1408f0d0f4d3e7678687a49f3702142ca8f998f5a29e41414f978f1627aa7cac5990b2a13027c9c1a101fd3e462c785ca9f1f2f5c3448bca9f1b10ec2238b4a9f17213c5ac4f89833a055a7c3c84f16913da67b48bea9d4700a47514f858b5e00fc2894f8381021c027c0c029004e0cea7bfc74f0dff0c2442246fb8dfe020c37d4f7d80fe01ec3804f7b8ba21d344224f79834203ea7bbc4e50a513dd626d85289e8f3d447a34f73834204027b8c7490ef13dbe3c3879117c93db6184884503ca0cda025c09300953dae7b58b1106d62bba7b5c38106d22bca7b4c7b117c13d9e30f870e9ecb001c00483169ec72d5c5508b2c9ec32bfc0768b529ea33d445dc862516013d7e00b81eb0a9a1eb27aec74d0e9e00627adcf590d9a17fa7acc605030217fa7abc30b1eab174c4224a998bd61abc54c4f5385361e9a7a8c61d0c6e2bf27a7c9e50c3a29727a6c9630d1227927a5c4b109be2aa254ac01306162a527a4ce2310d21ec459e4f4797b62f0430f8b089e7b0fcc3d88aa11b5734a44354cef807600e43c04aa98f4a29e43f64a7183c229c2552caf1073a2cb2550c1ff18ed2a763d28a790fda15d42bb86089533199c3598a7900cd2a560688a9186760ce41548218951b0dd4544c1ff063d2a1621a836908f12a062a584c094fb190442f4a798f4a0a843d64a75836a0e042404a71853a085a536c68916d529a60fe875894cb184c6d5401994aa006252eca4114d1291651e8a64941328d450449fd945a27f24faca5d13e9279652489e493bf29644ef49d394c2274a4dfca51137d26be51c89ae935728a44d549a9944226a24c5ca4d131525d6512897492cf28c44b34963948a258a50ec44d19dd021e50e808692c328744b04035804a00d250bc2c51e79012e012804a808f00940234049804a0122021c08b008501060458040808700b40214041805a0102043ca17010d00460088086801f003c043400d801a021a00cca9d003129a6544801894cb2a1400c4a0994fa00624feca75003127d6552801893cb2a4400c49df954200624e9caa9003126fe54c8018935f2a0400c49ab94e200624d4ca690031262e54a801892eb29b400c496794f200624b1ca8d00312586532801880fb01f400c407b80f6006201dc03b003100e601c8018806b00d400c407f80fe006201bc0370031014e4b38052800b259c002407393a601ca46bc9d311ad234e4e988d292bb27944ae490393ca240a475c9e511d524fe4fa893e926327d4498490793ea241a479c9fd11e525164fe89aa925727f44b04929941226a248bc97512c523f64ba891691ef26fc4d7429993be0a620eec9df03b9158e4c585628533251414c41dd92560772479c92903b901ce47e807280a723dc02948f191e2014a46bc8f300a5001646b800491a7234c0024c658e9e31926f8c78d1be139c63d88e709c2f1d2470b4f458e921d9a75cc03b1d7138ce2eb8e329e231d04788434d861e0d326bdc89d1af533d62318cf49e870ec47804ec3861e3b0a753c3951d4d33c61838cf09acb1d2c6b24c678076319a078c02f01e1318e3a38c62836f02340db41b9811a06e2062c01f0189031e00f80c685d7023c17542038042080a077c02f01dd0896018822489f700cc27d44d580461352269c02309a516c604885b09e831d2c6094043803a010a020c01d008116ce04885b28187007c0614f03916a3c0a79fc3a311b13cf604b8f3c928322d44a04e4f8132393a6abc02b1aad172e04c85ca8a0b00ec28244f1805613c2025c0350095173604c85cc8b8b02642e245c9813217222e3c0990b8d036e01380da81bf009c06f40dd804e0372070c02701c10bfe04b82fe85fb025c17e4303812e0c0a0e6c0950399074e04a81d2808f00d402341d5812a0752024c0350091318601d8c6081f700dc07d40ff806e) (ReplayFast.packedGroup 6 0x1f9a8c6c80f14a1462e52080070012002c74289f52312068c8c5808708d228b28c5c891108200247cd8a50a3132274420805d0056017c0148e83112e0b5c8c4880710221ff4043846b1eca21fc3b587e6a313227444b8e8305ae119c8c3c087101a29428c2c4531152225a742d17300b6017c43286cd10861b4474e864114823a148bd516b861a28b2742c8431082016c005800722d61de428280830dee164c44d8e850d0145ce5248a411086002c00480071d1628f4309917313ea45c48c28a09072e216c454917aa30b0c345188009000e002c18289ab147a1a6466f89ff132e17848178a21073a460c52684cf1de626ba8c1c8411d45460626884c9185d45fe3d787b10eda29328bec84d148145ce520917322f72134530517990123e628bbc5950cfd45d60138025038203dc095517380ba016c44e888122e20c141868c95084d45c65208a2d90a228b27b2cf65065245b28b7c19b08d945b644e885aa2d7201c5285169832e07428b3c7cf0f9a019a8b2c3a922c7035c19c47eb80c601843f55161884610940334c7590fe21f4211842518e9289e43f887d0ed2060c513515f8aea21f28aece930d62220443e8415082e15d4033515b8d0a40ba8acc6191b19455e0a6867ea2ab1f0c41951538c3202fc4cd85e4a2a3170c297514f8c3236028a6c3df053e0f928a5ca1307c60b3c26b514985d21e44412514783fe45028a2c845014a0c4c01d4a698b6229a44c7514387fe06bc2405141938a1d6289fc391071e3d1a89ec46307b9134e2ab84d2a277084c3e787cd066e0cec0bf806693cb2b54007800d13c930b60fc8c2ca07f1d1c81f47bd88021ef4435513987220d522c3c03311de161a89bc3f30d1e329289ac811113544ce3a4874b137d161e2c3818f831e3062898c23107360992897c8bf1929338e30186050306338a7ccc8411f3144b60078011006d44ae3fa877aa253009c0158608a24f18f4645512589d61d9a891c0910116145456151218f062c82714c1f11c5141de4608fea820f007c00e8107191a41dc50f511f9182322a88ec8f50f7d446e4fc89290cb5245e48b8a04a2330b8423c4d7d86ee35f288bc8b310b144561568426a227173c3538602a223164c282510f8c8e2162882cfcf0d824412886c0b50bc9442e048808f104933763ef8cdca20f416c0ff8ad6a207441c8815109804e00ac51e86bb0c11441e04a80990bd61cf2882cfcf1e16107c7595103812a026439d510194822b346a58bb69323014c4c850ff8d1a178287ec37d06ea2e2a87dc3e9203d43e67e18bc8947718ec51d50f78c761a9c2e79072a19b0e0484d47b787ea0fdc476869d0f6e21a21fbc69f07ee21b2853c30f214d409e2d786352062409c389869f21990fd61fa90f58f7221aa879c4c31d550b0615b82c1049543c61c081b508fd43be3a387cb218343043d350ed8962159c2774a6994d223ba875d0a50c0d424e21d9092a1d3420c7114d0f8c8213a4687876a91d723ac47850e791c62702872c1b302da1c3a078c09d01e1438e2e786b10c0501ce03981b8a1c334a471150df86f635f286ec5cf1f7d436e34490d99c463ec6703870c939b02447d847bf939a1efa86bc37720c143561d78ef2a1a721d433c50d1925226d2867c43b200f0fa480350298e2640a4866c1ab11f5432e2c685c89f133e2433f50c98c8241ca856d0ad0cf1431e3e18766a18b1db4861ca710f5543065388768a17f175c1888844a17b1cfc3ea8768a1631a2c85850bb887642e61f48f3aa16f186c2d78df302d21c4a85ac30f21671d3c42250b182761972857c19d016542b60ce867ea15706dc039c073124d42a611c8780a14f08cc1aa50a582e6028c06d50a3925625aa7f3c033005a3f9c53f50a18f96220a84fc9111371427613587a6917322e452a45a387ea21ac14783c289f3168c27c8512a13710ec84a5099819e061284bc5650b8942561f79093836a11ea848cab5001a004400789aaa11f334c7114f078d323c1a846c73f1a490aee15d826ea1171a9446b89b0a113003c4ba5087813e0312842c00f13bd420e50188db0e1d409e34e9026a103076c146826ea0ff305c435507d8b461c4a83dc64515f941e6420877aa0ef254c48a810ea0eb1d1c3bd507389d217fa838c1f3185d41be27185fea0db02e42f14ff38c223fca835c0bd022541a6440887f0fc230f2385c953122a32bc4a88983017e18ac01f84cf1b8a35143858514a0cf130c3b550658e821da2831c1e70505351e6a48c2b1a8d41861f4904ea0bf2e3c21a8b60a0bb0c3c18889d2a0b7022c047824ca0b30adc1608244a0af184c2f15055899e1d7a6a4c6b71a91414e3268858a0a3207c40e82df1f61413e05f8f3b1a0e0c82826c74f04ee1e9a825c011001a00e2811c76b0ece077c81150498e7e1f0c3b450478e821f3c3b65045807e1452821c73f0ed13afe0ff875e9d7b220443e8ebd0cf53a4e358888110fa0ab42e78e8b1d7e3a4c3e587df00ce05d40bf867f0c0e41062ca8e909d271ac4440887d055a173c7458ebf1d2605fc0338c5b0cfe028c7c44e93855a173c3588e8b0c06181c320857509de019c2588e92a07f1fd43bc503d8986179281dc7cb17e140e634d869711dd40de1be901c994f329c2f45035817e32a481750338f1a31ca818c5af0c6a1c32817c62b1b0140b605f8aeea057)) (q (ReplayFast.packedGroup 6 0xd140058009000e021c8be8a6108b20d5c91289df243e27a46698a31112a225c0d0918694634804526800b0012001c45688af00321ec49034a2d9f0228a2043c0270016002400389f5010e298465e91a2810f45c41a28459137a021c0d08356810f45c41a28459137a228c1aa889505aa021a4d5c2db1d711cb69008de11499009e0058009000e29740058009000e009c8d3460d81ca183208cc1b50219009e0058009000e009c5248119232227d208cc02714920024003800b1f0226ac51a9201149a1cb445e801922d604643c389748e5b45d451a872d147a009c5248009000e002c7c089ab07f6480452691d110b904669008a4d0016002400387b1184627fc0148a2c804f0024003800b1f0226ac8b89201149a1cb451e8a35004e0094382917d14c228c451091cd0c9a04645208a390256133c07b916d13ea0fec34c8eab132e27fc8ee8e2314aa259c452919f246128c68be8a610012001c0058f81135645c43968a3d146a45d41a2810314620d5c8f289f5113a3de444b4a31a2e210cc23190d71461473602d8027004a463a8bfc63d10bd1cb68e6800b000e0024914872d13523e044d58a35245a45fc8b689f4a2ff29248b8800b0012001c43283fb1d16476c3208a39245e45fc7118a5512ce26fc45287f72463118c44a522f836a280c50288db11c63cec3878715086616bc90e88a514a948b631e88a710b948ae22188faa453002c00380092361489e44f8896a43f45d49008a4d22e20d1442a878b1db6289208cd171068a016c08c81d1032a0d5a907d171191622d48ed472da2e2016c01380251fe2191409a81312252064c39691db116a07428bad175239b45f453051758012001c005835f239a29647c089ab22ea28d41ba8029144945d61af91cd14b245c422c88a9241e45d490f520f86be0024003800b1f0226ac4d4837b241e2892912c8a910b5021e2ce8086a447133c910c6990bc1483e1af885b114a483a90fd1871129487636988969f030d147c04029a2e200940149130a39b0d7c8b8802500524734512823104c9486e33c859d0f4948661648300a42f118c44d5215801600240038611242a00fc4d786470c82292451e81b5017e043290ac10f022202fc0da91091491484e17483fb1dc548461c8833aa41f22a48b5520d85d211e4905c86b2413334c4b55205915a48128e6c34506be0df48e652079d1621a2902c459112918964d4862514b9480e15f82b508f1480601580291a9945fe0058009000e21cc8ee917ea3ff104c19e517fa2fe26fc3a08a4ca3fb1a3c43651fb916221628fcc68f0bc547de17485af1049406e1fc901aa3eb0fe418f829108f147ce34c8e22a3e309fc1f248eb91d601028f7c96b19a635fa8f6c2d708e147ae13f846507c947a61fd8478a3cf0a141f1507183f641c26c5c361086a362a8d7c02b004a46ba8f2c3fb23c702fc34c862b1949478636e907ca3bf0b441f2499b817e18644cd8d80a3bb1ec44394e558c5e3952385c0bf0e15476e02d802b004e017c30291290b9e1b3287ac8bf10c540ce0ff90329e9b08ec3bd4401880243d22adc4cd0ab61432745c00b0012001c5248e8b1e994766015802723af1ac48eac5cf0c0d259646b8964a3a700ac01291af1a9d47460058009000e192c3238a41135228e42679152a213002c0048007148a18f48844e8b8016002400386991d16173c52251cf8dea225a8c6c0bf226d461e8c69186a39b3e0451451cb85960bfa0b3c47f02ce11e28e4c8a11125471e1e78282a38b228c43f51c38dde225a8e0c6d51be546fe45d8880a2ff00ac014917ea37b0fe418f51bb8a92021a8dcc27f0f4d3a2e0058009000e1a0c34c8e8b148946de4ef884914b946d611c877aa367211c5304345800e002c0048345236346944ef51af8b8614c28d6c1a3033a0f828d5c6f318a946a60cf812aa34f21244ef51a5909229028d1c84713bd468617d8268a33f201440180869a0b2304682519d930a25c28ccc77923071df4400823a8e1707fc3858322a2d7017401280291d47099413482c706013a761d8885c9d0b0ba41224a2da28e25d21a2c00b0012001c5208e85068a27d48cc8e9d147a46744d58a2d1352186405f9183149a45ac52a88bd10b2216c3238a39099e454c2f283fb133a28244aa83ad1d460c8a8b5c009000e002c8ce89ab1d0a3a7451e8a2d135202fc1a289f523321ec48b58dab9b560c828bdc9ff10d545ae5208007001600241a289f5233a26ac1f9916b12cd28b6520917b073a28b28bdce85148231bc8bd519da33a2902542c2e915093a76421863d1d3946665209199145246761828a2ca3330d7c74291991442466e325885ea333001c004800b1d0a0ddc1bd8a09144a465e4608cda868b3a14459834510b5464e26788ce868b3a144598345110229048c98a2ca32b07fc3c382e9228225b423c51938652017402d830d072e109a1a2ce85148222cc8c988590e2e002c004800710a221344fe8a61068a225a8c9ce85232322cc42d518f826a04c40c981d09d0b2904742917aa31700ac012805f231314b48658530a2e7184c649c1b519263602751c1ff12e93a16520916b22e6001c004800b1d0a27d48c4889d1086016c02f918b112a167440388130ffa021c37c86c91d3a19042828ea310b621047b2c3470ef93a8e44e884100ba017c7b2887f1d46) (ReplayFast.packedGroup 6 0x3df619d80a718753d3e4508a349b7336e423d4c7585ce23ea003c00718e93c36003915c9e17001c8b04ebd800e44b266ec00719b93ad600391669d67001c7854ea9800e3f82745c0072275289e0038a2699c7001c6714de3800e45126f0c0071d79370e00390689a8f001c6a34d6d800e412a6aec0071f9d353e00390149a97001c7cf4d33800e3eca03ec00700f934060038f7c99df001c7ce4a99800e2a6203dc00700f500de003803680ff001c03f4039800e00e201dc007007533560038cee996f001c75a47d9800e1f62655c0071d6531ae0038d32987b001c7864c3b800e3aa261bc0071ad930be0038d5c985b001c6804c2b800e335252cc0071a9529560038cb694a3001c61e4a4d800e31aa033c00700cd29260038c369483001c6154a39800e30ea51ac099012a370a2f5c8430cfe17ac3404a2d830605dc1f04a29800e00e401d88410ef928962ba84ee9443190c0964a1d8ace153250dc29f238d28560ba815692eb1ec43ac4963853a0a0a15ac2b51146274c45a91a2856b107415a887e917305e4251472d82ee05620c7c57f031d0ad64df82b5000e00e401d86258e8e201c3c042b5856a277c42389d2856b001c4b08c2b084a1f2c3e9807d00fe0ad444e8881187a06046af82e5060e0d164038f9885cb0ce419e83a704310ad600389d3006e00e463d884f13f900ae003802a84831b7c38641f5914221f2075c3fb10e5016e26884c9185900ae45d9104803707f40fa8c2e80170e4c2268ee4801302fc0154007a2e2002c00480070036016c51480eb07220e3c31289de81d7016c516405d9182449a02dc01b00160024003805b00ba277c30b8a5c80bb006c308885f00b6006c8b8800b0012001c1ce89a90c32297202dd201149a006c3089171001600240038a4522521a0c02d89f500ba03ac43489ff234a29648bf839b12ea451c3c391d314a903ae00d800700160024522805d00b627d43089201149a1ec452a91af147231e44ef862114b9017602d861123b5016e30891290016002400386bb1e9e290402e805b14b1017e8708c7680bb18440058009000e3d3c9078a5880b718448b88a490c3e28841ce91cc804f1d1c40591b88037001c005800922e2009c00d8a21073a46c2014c8071129009644f88948037002c0048007004e45c400d8a29072246c200dc00b0012001c0128a45003600a44ff805b00ba28d202dd201149a08048b8802722ea002c0048007072e0e4c4ef89750f1621544f489ef1a06237c81b896700b61ef44fa405ba2e211341a2805b000e47642068a1d02b206640c8835d0442091416d82e51172128a014c02722ea48045269171001600240038cfb005228241cb839313be25d43c588548053253c9008a4d003608048ba91bc8037001c0058009004a29148ba8241144a27d402f89c5122224dc4c091b7000e002c0048a4524022934014910912ea292400d80190f0e378c4d786412315006e0da9201149a002c0048007005225d40ff8a411436285400d91fb0c82485451c8d4f01d600fc6a2872d09f2092412680bb099a0ad447d405f84820176528896d000e002c0048025148a28944fa9171068a29044b1805f00ba0d742198f3b149244248d3405d800e00240058103004a291451289f508ea0c64013917100ba08c411c83b905fa32ac52a87c50fea22c441a405f800e002c0048025148a040c51289f50e8e29048ec805f01f6020c2a6884914b232ac52a87c50fea1e924b1c007001600240128a45144a27d452089b907ce258c8d34cb5833203ea4b1c007001600245228a4123b2258c013910914921b540da870f0d0644a442b88809957002c0048007005244244ba90191491289623a8a25195627fc6104cab88ea28940058009000e32ac52a91b710ca4804526800b0012001c0148975228e353c32091d323b532ae67d9175240229340058009000e28f452c802912ea29863c39146947b1e0c42a4a2590ca480452691710016002400387af0f6229544df87f50e8e348c3a387f522e20174005903f0ef608e417e88371d7214742e191da8483001c0058009240229348b8802722ea28241cb839313be25d43c581ff10aa27a4681831f07ce45d40058009000e009c8b88a09072e277c9008a4d072625d43c5885513d2270c12089f5144a46cc3d791c4944b48046ff8a4c848345d40058009000e009c8b8839713be4804526839312ea1e2c42a89e9128a340c4e181ff1542259c2268759000e002c0049201149a2a844b383e7068a1ebc43387b114aa26fc1ef83dd0fea1d1c09b827f0f4a14cc330896302a646ea012d201149a009c8ba917100160024003802514120e5c1c989df12ea1e2c42a89e91a0635ca012c0bf240229348ba8a2503fe32a405f80250bc900ae2678cab206500968ba80bf2402293451281ff196a25ac4878475004e0c64081823d0772002c0048007099e26bc1918951188a360434180250c8e215c5248e8b036a27d4089888110fa0f9c3d7848104821d62012c0bf240229348ba8a2503fe11d40138319020608f41dc800b000e002426789af196a276449a802b004a14c42d08a3d14aa170c52491e523f627d251ed201149a07fc8ba800b0012001c1748787104a09144df87ef044241d2518c8b3221d2896512800b0012001c8b88027073646da043c2e303fa0912013c02722e2)))) (q (q (ReplayFast.packedGroup 6 0x25444a5894f188a390c4ab89ff1b4620741a1886907ee0adc073869d225a1d643ab84c7003505be6188aed018e2b947128ab9250a4a449438e8900ee01d403c894122524244558803f03fe24e494540c7818e05bc5608c3115da228c7338adc82df30c457680c706522b540438ae10b5e4a4431a8e89036a0e1431c89f113e6236c47187130da605bc3d78add100e226c2198db882df38841948ad5010e2b842d781b50c6a4a441c2863913e2236c61889ef1c8620743f7882705c239dc558871513e6238c4c18e6304621e0427b855b02dd031e0438ae115d21ec43a8805700b21fb41948ad50b5e4a442838e6300f227ec31c89ef1c8620743f7877915ba1e9404ec4b70a09021e6188aed1cc61ff44e88ae5010e2ac46918e20810f4a4470d8c3115da274457288ad15820e1431c89f1122a27bc46f89e919a6328c1948ad5036a227c57487fd0c6a4a1c01f80870222044c124809d03fe2ad49118ac9018e337c55e8add060e499462040c786522b540448a190d3a1a7c46b8905018d488e1948ad50c6a488a70dcc311c362bb2948cc3115da1e243c28ae515c227464528e1a821304243f9416f904e2bb41948ad5011228640da82e70e261c543698dfd11361fcc21989d102de11ea733ce67005135ee6188aed0f5e38546bd8ae8a51f005c282528d90fa2ba2945c1ff18622bb4550831f15d20f9c4518880a51301dc03a8079060a0c348488fc315794a1e1109282947b18dc51e528586d60dbc1b98ac1156244a457252839cc630c45768c430ef54a06239849ca4ff182430185d109dd49f600a80daa4f70e5c93cce1f157149de34c88688eab1e3401f8381036a0ba42d78713137226ec49b89811c86093482287551b4549d6322885e85270a4c14b8480a0fb1b8c83e416f82de23ba939c6851b8949c610f81eea4df0ddc8f24dd1861a01d42e785d30ba237444b083e503ce0d541ae839d01f544e618291389c2b1ec470a8ae0a4db077c10c526b908a49a62eb85d512c1499e3e2887c989f1ebc6274e45816a0c8406b8ab486533914194526580f201642e785d30ba2153463289609e97138c7a551038026055a194c3291592440c31e8ddc9a5f34bc56c524187fe1a8c43644cb8d42132c2f04e5d812a024c02a81350266028407043299c8a0ca263ac2e118e90ca61949103159a192c6e74d819cba2b6251ac0b502550ca65668aad06522ba404c809500ee01d403c8e4518622bb4424885115ca2ae43328e250e7228d456086d324822b446c08993132e24a44ff865d23fa337c09b83e71a422af26c0c6191b0233a455a526381ca3382930cc7b08e1497e2ea8844a4bb02fc1934c478bae311a673c793007e0e04673525b8722368292cca0d1416265c6698a5b0bc1495e6bf92559a4e47e2730ce630cf621141838e60a4a307c41244f4f87de21aa701c3fd08f137f62bf858910390ca619488b3114237f26f4c54b0cf1372614187ac9a130ba4467ce0308f1142e1748480865337749288d092206184431e86470c962ab46cb8f4f11020f9c5628e631b922b84467850b15b20ca442d450b9b922b845648acd0f5e398c03b807500ae01643a884cf0f0a1f9c3ab8029139237a42858caf1b820c142f28845016a38d454848cf95922b143d7807700ea01e484880bf24aa2b642678785119d4956564807900ee01d48488acd1cc6216c1af92550ed6130c8a95255959a1d946e58e63204a37b471a8c5686530cbc194876b18d2494e25988449b9737046e54de9939232bc42885e51bd22ae2928c87d1a131aac684524f8676028461d524d91422202925c6b11a1149260d4847aa48f05541f141298252038a922c7b115c1490e1fd8320932326442d9524180ee01d403c86990d1e2b543778ad0a46f1ec491b8756a47f1a3c434523d8c9a1904071523ba41211ea91cc1550cfd386604c80971c3148de6229235940221a2919c4b509dd361604b80951b0948be25a8a24a4531294229842ea43f3bec11d4c4d815a313290ac5cf1089483e27b903ea40f0fec6d5520187a6220a8edc5d120dd47662618766a3a704d409980a10201296e2618a5b10d147465708d2f9a5e2b728e6c0d70c05471e22691c702e6309a8e3c38b06714716183830516960fbc5a451bd85f620d28ddc421148135de3c681ff1aee3f0a8dcc39b10b546ce209830707b946c600a80dca35f0a043d5519f86760cdc0bf919ea34f0c1c19b91a5881e104403351a386121d1419d83370ed21dac0bf8575233f0ab40334109821227524fec313062a27f28c5c3a70752011a7d4c3e502ea3ea28c3c5770306019a8bfc30722c545f68ba86c1195630b48bbc41510fd45d6440887d082e30b28b8ca41084a22028b5c5c30c761cca8b3c22f0ef51eee3dd8d9ca2c313fc3be515d88ba225a8a2c8a32277204c22d8894a25b0fdc34e83f511a144a64548cdaa24f2ae4007800d002227f2884c30b0e8e0c2466a83071f3212dc3bc5105804600843af4a1f943e2aac47a50758ef641d43bc50e18fea40fc3bd907589fe08dc01d506981a203640ac504b8b9e45dc6b750378c2603047f08d3d0bc540560568f7893532ab40078011001a26a27f0c1b30d361c3a7e7c84306aa0d640cf80fa81bf029c06f4fb382fe036a7cfcbbf16d2401c5bf4f9d912e3de41ae4f8180ae015422c8463084d) (q (ReplayFast.packedGroup 6 0x16bc289898113b639dc40e8ac10fde3ffc3bd8505002e08ec71286ce857f0afc42f429586522b542d78635007e022450c8294857f0d7c1948ad5010e2b646448ac515620cac5568635007e022450c855b15c216bc6848ac1052b06d41748e7713b627844f189371302236c471824b049a411428987150e26120423f9143057e0a542ae85869a13342445488589a130e5c708455b9d02156c7358ac08ab72bb42ad925b1569156e556832915aa06d423a835f010e2b646448ac50c6a2ac401f8665063230841fd83b313fe281448888e30226424c23d80b5157a10cc6e886028657199403b807500f238bc322909106562b846188ac118420fec1ba89ff129e217c1ce8e450ab530c645f8fda865701e403b80751c5e4244322808715b23224562832915aa16bc1958ac107ef0ebc42f43c991523faa195ce7713b2334c610408780ee01d403c8c3115da021c5568ddd07920cac4528ae11b9a38bc8488e1913fe0fdc6ee8c3115da0cac44e8ae9114a2b846848087155a386e1d8885e9c3301e403b8075010e2ab46ee8dcd1c5e42446188aed065622a470c8ac09b9b30c45768ddd0656227457488a515c234240438aad1b9a378e1d4885e9b9b30c45768ddd06562274574832915aa2b2434c88a515c234244548ac10792021c556807700ea01e48488e5d01d60ec44ff83f794c22ac2195cddd18622bb44e8807900ee01d41fb909106562ba41e48ddd0cca021c5568ae11a1237347f88feb10ba156c560835f016a481a6e6c32b15d22b846ee8d0900f201dc03a83f721220f240438aad06522b545648e5d0d320ebc1d88ac1156203ac0ff87871cdd34266ee8087155a0ca456a86110c8a19345648ac518fb1a6473e432b98622bb463e8ddd18622bb4332888107ce0cac73188450792021c556832900ee01d403c8ae107ee42446848dcd1bc6173c7f5885d0dfa2b041af83b1112e2ac421991949a1301e403b807515c20fdc8488ddd18622bb4332888107ce0f240438aad1c362ac40ff87871d120d7c1d79141158225b44ed8d089d130fdc02b8c3115da3774332887d00b21d443f3832b1cc621144408087155a02540498075025602b40808f810051386e6ee8087155a38561d8885a87ef37740438ccf15590f266ee86650f5e0f241fb928c879337746188aed113a22949228ae8865737743328c3115da0f24744832b1c2a1ebc4418ae90f620fdc4528ae09c2b38541e48e89065a386c5588307157a2ae46188aed1bba021c556912d19e6227445288a915d22b84560922987de3d3c911d209150944b61e48e89065a386c55880b5010e2ab46ee8e2f159218443268ac50f1a464a78dc4b71f313a260438aad1bba0f241d4830b1c2a399e04a809300ea2506080812a879330c45768ddd010e2ab44a0889d07922b041d7885a879325046ee866518622bb444e888110fa1d4402b805500b211d421383c913a200a43f349419bba30c45768ae9128222944548ae115821ec4733494195d237740438aad18622bb41fb8e6715820ebc4a04e6780f201dc03a90911c2a2ae43a8805706c20fec7338abd0626087470d8ab103fe3c6a70dcddd010e2ab404b80931c35399e1fd8e1515720d846ee8087155a025c0498f4f13fe253c7e1831f156207c470dc3b104d138566ee8665010e2ab46188aed0ea20ca456a8097012601dc03a805700aa01e4712839d060a0c3418783111582424455e8427043a38541a8825f15624a244a789ff1c363fc44408ac923e62ba270dcddd18622bb470cc89d114a2ba46118ae09c2b37740438aad012a024c02a8133025619140704de38bde37324b2c1e1043110164b284048ab7025404980750c06156c0964dcb8c86180a6dcc0d70c0d35ee681831e93f70a043d3461d8652187456a495787f6451c8bd4941812e025402b80552452129a49cc7af0eb1187630e8acc8ab7174c08044cd84620d621fbcc3115da1ec470c8ae082df0ca456a81b5060e0c1455e8ab907de0dac21a923b10d5039e22988948133228c698408782de039c0438ac518622bb40818751188602620b7cc3115da310c0438ac502de2ad41fb927918622bb4731877909fe30e43bd875100ae0154712823720ea0e4410c8a9110b60cdc0538de3113a10b20b7c16f15ca13346188aed15ba201c0b78ae513a22b846bd80e715921e1c6bc416f98622bb456e880701ce021c56281030ea2214c04cc3291cc6026404980590ef213fc32984f30a61039e56e8c3115da201c0438ac51cc6039c27f877881cf30c457688071cc601e402c80e71882173c2e9854d12c21eb40f3928281cf326493c40c7899e1a6491b4087818e2b949439291010e2b840738ac102de133655883f79b962b320b7c32915aa06d42d78635011228641c0803f05d21d54125893b11be24dc48a898512de276c08990450a2629d48788827104a05ac26682970586161a073c0c715ca30c457683f708a6039c55e8e1502de2ba21fbcc3115da22a40148adc81cf031c572855b156230c45768e2515724a144548475010e2b8494892871d12025c04a843308a62af40b78ae901ce4a2c55a83a3094e0f9c43589ff1302310c1fb455b986244a457643f7957a05bc3a88057010e01643f6832915aa2b842d792910c6a398c03b803f0a2613dc3c08add20c61e9a073c32915aa16bc53180891432) (ReplayFast.packedGroup 6 0x12cc00b8e6300ae1eac141884507b617aa04bc6d90d0a404c386409594322b7455a85071cc601dc02b807900b2201c60a87a50f4e13b42a685cf012a3102049ca19012502560f58961062a0a0a049c5070186024c0438ad91bba398c3b4816f012e199404a88b510f905be6b58960812f2ad402c8507018613b47318f54812b025c04a807700ea015c02a8c391932078c10b8961075a0c5421792808187021c56c8ddd156a398c04b809500ee015c00b84b11432030c56e87ab0506286c18383d50ed2085c1d6849c81872ad42598dea8127377455a8e631b3e005400b84b3096221144548e250cca015c02c8d851b5205bc06187e90132024c18b4da99cc6374a6c2c07700ae0a0c50d8d849b3f37744548cdb1b2e367c6f6808715b2398c6d0ca190ed1367e55a80590a0e13b46ee88a91cc621642f688449b2f22a46654d81807e0e041264d6b9cc601e400b81df0a0a1df2621ce6300f2174c2e8850512c2077c3be4ab5810e2b647318a190ecd298e1948ad500ee01d403c86d30daa2b449348e6094332b74061c08715b21ebc3e580c293a30c342318354852b004c06d416f810e3602061c08915d1024e451840d1b0902265668dcf159a022404983a31b5102266ee8ab5140a238c50188db13f224a44ff899713a20ca456a8ac101260c640b7829515921a64432808715b2398c03b807500ae015403c8089041a387c55c8391159a184c2f180b5067210b41dd884524d22b4436a8fe10e1e19740da81ad013e030c80281408113310c5588ac115920ca456a8e6314c6022450c8d6b07ce21146cb833b07522ab431581b514ea178c2f087150e1e11ec16e82e3017a1564477818e9b2f2b241948ad500aa02d419880a70bc603743138ef3158935ae564832915aa0cdc19e83a9016a2ab431585e293a30ca456a809302de0a54564869910d22b040438ad913a22b941c18ab10426367a4e8ca0311b627fc4cb835f1582021c56c832915aa398c03b807500f2310c5588381155a2b3430985e3016a3bcc19d8ac5041a2134576884524d22b444e886d51bea2b82049cd9700f201dc03a9091012e024c6d08ae506fa0d9c1bc8ab1157235ac5604da180f201dc03a9091052a2b241948ad50d3237045568da1205d370603c807700ea42447108ac106ea0d845588dc11571365e03c807700ea424414a8ac906522b5434c8dd515ca36848178aad156a27fc4a78e2115820fec18f81f11b2e39741ce92789b2f021c56c8e630c22365a710c3af1c3336a45664da1852a2b241948ad50d322af64cb89ff10d12ad614a8ac9065249dc56a46299c6a21121a7c1f10ed505be0b78ae5157a01e403b807502de2b946d09091156a2ab414a8ac906522b54314869910ca021c56c8e6300ae01541dd83f31ba210bc4ff8997129e0d3c18f8dfb83e2365e83385e0869f01e403b80752122025c04a809300aa0d7c1b3837915722b04188849d01c20d3c0954ab59b2e2ad46d0c3051c41365e14a8ac906fe02fc1a88abd9c4e2af21a8c3f31b5505be14a8ac906522b5434c807700ea01e40b78013002a029418a80ab06160c4455e909115720fcc43889ff129e0d445568941817e0d941904351810e2b6473180950126015c095812d0762193410b8c6882df0ca456a829515921a644a08307157a21a450288e3060a2ae41a88ab102de2b846c78ac10746216c4548dfa9b1f0fbc542416f860a3204560816f155a333c653c8a51da925061a8832915aa0a545648699010e2b64731807700ea01e48488ded12822ab431580bf0ed6130c6538e6306a237b40438ad9156225045568295159201e403b807521221dac86f83f3157a0c4c186896104763c924a0c07900ee01d4848829515920ca456a869910ca250456080eb13fe265c6c7494180aa038404b80950126015c1d7812b12820d3c186842f0939363e14a83511bda2b241948ad50d32021c56c8e63159a43cc3b5494180aa03847334351852a2b241948ad50d32015404b8095012601dc03a8079188642440708d8f15820eb4134826703e221a44ff894f1b2e2ab41a889409b2f02fc6fb832506ca0fcc55c830d1579363e03c807700ea310c848829515920ca456a83fb184227fc4a78d8f06be0ec48f28aac9b1f025c04a809304d2099c0f88325063e02fc1b08aad15720d461a8812a9283015462180e1012a024c03a83b11281310e0438ad9012e024c6c7458781ae0e9419d4295852a161c62180150ba2365c6ee4c439b42161c73180790a0a310c3bc4e1387f6384a708c0a51089304e2828c129b432bb414a884715ca37046d04d8f8426363a6e8c3f310d537361cf83369b2f021c56c80790cca365c30384e312c214147a04d97810e2b6402a8d970c8a17ec60680da9b2f015442f8ca10762036a61fc6451c35161e0438ad91912377214ac08715b22ac414a858715ca1e448e8458795620a540438ad919122b143c991d0852b0a546ee455b89c6409215fc1e904750a565588e6300ee0afc566855b09ee1df42c385ed052a08ec195c1e910890a560438ad919122b141958aad0d9e27447128ae115820e0414a4587810e2b64731855b09ee1de4566886500ae01643b38587187e1fa22adc08715b2156c8e84d098442330a2c3c9d11b2d156e558808715b22b341948ad519122b141958aad0c6a00fc731807700f2))) (q (q (ReplayFast.packedGroup 6 0x1a145e7405580aa46ea8c3c055230d462e02a918aa33f01548cf51a780aa469a8b8c05522e145f602a917ca2eb01548ba51a380aa468a015c0550055001e02a80069e1b01547864f0b80aa3c2a75ec0551d79337602a8cdc9d6b015475a4eb380aa3aca754c0551d513a2e02a8e8a944f01545134ce380aa338a6f0c0551bc1370e02a8dc29d2701547494d4780aa351a6aec0551ab9353e02a8d4e9a9701546a54d3380aa34ca677c05519dd003e02a800e801b0154006401180aa004265bc055196d1f6602a87d8995701546554c6b80aa31aa61ec05518793a3602a8e8c986f015461b4c2f80aa30ba616c055185930ae02a8c2a94b3015452c4a5580aa2952528c05514a1319e02a8c66949b0154526404780aa011a024c0550091318602a8c6080cf01540334a4980aa2922520c055148128e602a8a38a53f0f8c1ee872d83361cb294ec31f06461d6c0b5855f11e14a6e3ff92998a021dfa94bc84d17f94a5602a8079001a0044007803b0efd4a4e3e287a8a523015435986af00cd4a3642185d10ba60cec1028036a517035c0bd817d22c6210c301528985520872943c0551e1621fc155833ca10b015400890849d2f015437b86f91d2d4a1657088eea5072254686835ca503015465b87e8a4f720fc93cc5750aee181a935c055042633943b58575233d1cee39b873b0ade171a8d2c055234949a60c1842ca4cb0ab4155833ea4b7426c872d2091e9d264638690e51321492e02a852b0a4e1934023524580aa29043d3508980aa00448444d6d80aa0d643be8d6d0ef548be0bb8e4c9e1f068c787520790821df47b891e585aa08ea8f0c0550d721af403351d98d5e19fa8e8c7ab0f4a0b4414151af81fa06928cac7a50f521d3c89ec2cf050544ce02a917110f941ce02a84e920e61d9c3b58f590aee0aac033512d875a43d2857c841107e068485751258b2612dc2a650fb802e151c14250f380aa150c03386ad028e19ea870c2071f4542ae04080850a0a425e00a80faa0cf204c44d4e4d83323932831c14d07c524c6498892ca0370ff41738478a00b200c4494ffb833e02ca7f0c58b212d3e8630a8e7c9f370544761807a9f2f0a6c17e4f818f0a48da7b1c22b04c93d7e15483dc9eab15242a585049e9715a42a74f078c261b543864e8996de07fc5894e6f9ec62c42733c19f08d9398e340867902ee055a730c0610da139765b987b116dd394e05f83509c9b02a40ab4e4596622cb45788b2f1c830dac21a90949c6f1e1426786271c8138be02a800d1d79389e7838ba90d1e2f1a712c51b0a3e15e2710ce1f0d0219e40bb856f0da1387e2c585650b91386621586810cf237b60bb85730da1324e3158c929bd708b41aa4119817e0ddc08c4ddd82fe10c26eac1a11a19374e7e18d0721f5373e2348da89b8320344494da9901e22526d0c055001e004400689f49b3f14b4297856d09e536163d787a51ed135b60cf8c609ad707fc81a4d2f808a09a2688c04504cd343616a8078996b2d2c9378af280f3015403c4c998f622ef43fb8bbe99133c1c434470b86f61c2a621c383188527ae31b89ea8d9701540b980668d8f1b1c03186ca94d3024453440c78f0a031a385c78d0e15006e010801a80b7008402d4c438c6e3e5a61cc08d21552bb625a8f4a95d321047af49eb870a27aa572c61b23c12b861ba901a8faf1f5c89244f98c3613e256cc59d1f352b563a390e0959b20048b3418f8122063a564c74b1f412b163a791ae89a712b42694ac1861a44f255ac7431ff52ac61669062955b1d849174a1b83d6286a4b1c1e112c528ce3a39132943339f45a64a0980aa003c006801114111b3e68a83288ccb02a465a432980aa0034008800f19a905be1188b2681130e741cc8b1b10922c9a043c0551a2101e60078d6c80ef28cc42a407597fa21345e14055943201e403b807502de424493c805506f20ddc5728ac11559015656686cf1baa2b940448ae9113a0ca456a8a19010e2b640448ae91baa2b9471b8ae100f201dc03a816f212201545628c89159249e45608aad017e199455a885b11020e6c1f38ab1064e2b761748d0312d629d255ace63010e2b640f88da08c3b23f44ce4089a4f202243d7861d15922ad45568ddd158301545628ab9873a3bca55aca1900f201dc03a816f21220ca49378ad4943337545728ac124f62862531c40d110128665608dd51c322b924b0c6992069187602a8ac5010e2b647318d2482df05bc5608ddd07463862306c6991d5505be93c816f0c2218746968ae48bd70c1419c835507ce10cc23c416f959a373c182808715b20154562832915aa199464483911592216c7798acd155a06d4259816f1372265c2f58e4d15d117ae0438ad906522b5473180890d321ebc8ec8eaa8967004c1068c3a82df0ca456a8e6300ee01d403c8a630e1e1a149358ad08187244449b81110c1a092204ac3fb01270d8418f405984761df202bcf2509d9015602a80871a5d01560438ad9156a01642718a190126141c731805700aa025492588830ed2310c4228e5303c6109c18a8960812f0c4c422409581260ca404a88c7156a016404b80c315ca17b442c40c3812a2bb40438ad900b22ad42718e63109e211464c8ab8812f0254686405995ba01d403b807906522b5455a84c315c216bc04a8aed1592189c50c80590a0e13b4258809715a2) (ReplayFast.packedGroup 6 0x3a0267ec87f10fa1b0c7854cc58d0a133c8098f06993308c422c8cc51ac203dc4208c2518ce348a143c29f050d303e234906693cf070c23580f7034925ce103876a927322d4754450d8f9a3ffc3bd912503ce1eb21c1ccd319390de617490f086e7081419b4367910221f41a6c7db1e150b863bd90030ef9022631e8ee680e74abc2e985d114ba210c039808913fe33ec1c18bbf06f20d9c1af82e116a211641aa835704522c6c1be8387166e2bf406b834c86cf214c42a8ec708b208dc955835485c30d7c2e985d114ba210c1b3837306e22cdc57e8b1b01ae303a044c07301122f0c2e78bb71f522da42e985d114ba20fc1708bbf115a14345dc86891dee388c3d78b371272116c22e800f1006224c2ca87a5177924e63d788ad112a32645dd85f1841a1da2286c8ad0a1a2014401800f08ba473a170c07305c2116476342e19d8e01cc0448bc30b9e2edc7d48b690ba6174452e884305c23bdc4358dd117720f9c59b88af19360e2c44b91631ef10b865b488430f622eec5de82e117721a2464e8e2307ce2cdc1c5820d066d0b86457850d112e373c2ce92c480e717c449c88ab177e0de476382e113fe33ec03943798ba6174452e87830f222eec58d820719f90b862e985d114ba08dc2f8893911562efc0448bc316fe3ea45b483ef107e21ac3d787b1177a3f145dd87a51e4e4234888407381122f0c5bf83790ba6174452e8ec7046e17c449c88ab177e1c147d48b6907de173c5db8acb150e20fc4fc8a0512be238c7e2878112e62e4c28286390af64ac4219847b08f20f140c482e1027601ca4b9c5d3107e41d249cc5f10112214c2e985d114ba20fc46589e71d8d17c67d485d30ba229742e7883f0be224e47e28892927324e437e80851022166444a8781046e11b249cc1a31f8a22522f8cb7f01122f0c7d48b6907de174c2e88a5d108620fc49c87af10d627fc502894f11c60e0c5df8973177a1bcc01486f50be10e0e2e985d114ba3b1476343798ba6174452e837907062cdc58d82051c753b1641f89e7846e28da49cc5d30ba2297449c8bbc8be3003c0438469059e2d440f78a850be22c6a4b9c89711260b5c4b98811001d24e649c880f101a003c37a889712e711ac7624939907e224c3d386f30dea17ae13e800e8a1b224c44a81a30de6116c007408981122dfc4238bc511463fd2044d2af0bd614345dd8973177e1e0c7d48b6910a6174c2e88a5d01122cdc71d8ec7046e279c42a8f9d01ae17cc7e7833112713e763088843259a0cf419d8cb71e1644fc304857503e9279e4f489f31256238c4f34e3b90864ae24f3cb690ba6174452e85cf108620fc0f789e707ce4b0419e85f3110622041508a4111420a1c04280811f460b3c37e889a93cf174c2e88a5d107e210c0f7826b078610cc21a8b5106aa0e341c78b1b15fa3e7417488a114ea2ee2044ca5d108620fc96481ef04d60de43c183e92592214c421883f1d8e4b3c0ff8b1b25a60c8405a92ad12d2279c42a861125a210cc167846b08f6003c0d3810b10222bf43c080891e4616642c68e3b18094ab64af83c308660d54761808925594b4e76388531296340c4af89e90786215421992d186aa02247ce88a11e8d4b3e763826b07d220fc6c4894b12be0f0c2198bbd1f8a4acc761827d1136068419445eb8a1a2eec4b98bbf0f063ea45b485d30ba2297441f81f103c217ac59b92cf16fe36244a88c45108e2f143ac87af177a3f143d352cfa59e32dc20f82ab25a221fa967c5eb0ba6174452e81df0a1a210c967888125a3228c95752cf8552212c10f8b511ac2116495745eb8ba6174452e8209196e17ac5bf8099255d17ae2e985d114ba081458d8209196e077c2868bbb12e62efc3c18fa916d2214c421883f0706211c5e285eb10aa3b1c49c832f259735b41aa4939908622044508f47227e458a2f5c1f113d227cc4e188e30bd624e444145eb85d20f9c1978335150a17ac5a8497392e61f145de49738ba6174452e8843107e25cc65b8847178a36b414f82a925954b36421820908460cf295cc35f070a0cec06b8afc8be307c41028d89166d14362e985d114ba14341058cb7257217c45df897392e64aba2f8c5d30ba22974286820d166e081c58d837d03e2082c65b92b911060f9c18f8d0313d21e444238855178a42340fa8c048a1b143495c883f110617c43b6450da572143295ac8131129143641f8fa9258e2cdc95a8183217a2efc67e842116fe0de403085d30ba22974421876d098613a45c992c903de211c5e281f5177230142d7885513de260c28684f70c4a1e044098286a56b174c2e88a5d108620fc95a829f259707bc964c2371d8d4b1e9638423084a4ad2963c843067a4b042f98cdd11054b1637a800ea5870f8c0cd8158a583210c06c833ca57f102c2048066a57b105c95dc41500cd4ae63e58bbca56f220443e841719b91f9641f87e499fb20fc3c78cfca56b20fc0338fa599ba3e928bec4c30c1122de45b917c99fb33f45c952af908e2f127d4c5d30ba229742e78843108e3b1c5e284631d8608dc7d492b31c5e03dc95752b3907e204444d85990f013ea6231827b20ce3ea456052b18de644d2957c463255b3de47e2889aa5570e547a388af1f394aa62268354a54f0564033819b082a09d41ee52a5912a225c168859d00194a8e1ec913ca543032c6e551bb97b6)) (q (ReplayFast.packedGroup 6 0x334c495873f18420f0c3d7909d17794c4623586f511354c3e4248fc525894c3639f907280ef1cfc83580bd109201dc8128bb709ba42fc03d40778e7e01da985c19d061a0f94787829f050901de4248bb920d62c6c05e8b3706fa214c81284c309d22e945ff80769f0b2c2c5fa8f8517b94c263478d7ea60f22542349294a60b00e41ae530387e63744980c91707894bfe187807aa5fb04dc6904025900a009297dc0b50642344c08652f9845a0d7297bc46908d6004297ac6051eb2036a979c607022e17fa96ec6830bfd4b2627f8c2498230e6460852b98c2211a440990670f02225427f84af180a1c642ff52b18de6472294cc74b1089097e177825ea29307b426b506ba58a21247e28231109236427bbc46b01f20d727bac8112531364696c877a98874b3c3bd4c1188d627ae07b835a9363152c3d24773817e36aa398c3fb08f51a96686877c8c9f1cfc6084639889a0f7a05ec847109202f45e24419801a00444e9440598c21dea0d7c1af20d50a4e22b8087060a0e2c22a8e2f06b106a63ff88011c5d064e41d8833054e0bf205ec1a908d6061c32783051092214c57e8a3f150e0e140238b1b03262f0c2028b7f017a0d7411082930da6067437a86f919e23d1c5dc8bb716d210645df85538ffa009220cc1b5070e1e44174873113d6215421b8d9085272bf41c3885311fe225c44d8bbf11421fbc3b987770f223d1c5dc884510aa01cc4f786531c8645242d085af0a5e2e4a05ec40516fe2bf4235838516360e1c5438a3f030e0c1442980e50342066407c88ff112e226c67892e7177e22843f78b69108a1e441748f47177201cc42a81b50e622e944f789f113e610dc721891511c6452440f810d052602f44e6440588d6331c0d089bc832706a42358849070a193c182840516fe331c1c581a101f2064c1aa92e7046e00dc2a983e70832101c31c87fd115a226231cc84915fa2c6c1c38853177e4ae43c884a5115e3d1c5dc885513d2334c4358c9d0f5e2ef45db86318a9647422a9c4a1093a22b495c82a3066d101642481a908d6193c57e88530aa61014369819d0dea1be47a38bb9176e06d4344870f136e334c66f886d16d20f9c509455390923f12202c1a908d6226a1c2c305071a3b6a0d4c64f060a21249648c9b080a10cc231846918862bf451f8acb150e2dfc5b48a5d19660e142bd88110de6011c58d91c917860fbc0d492b108f225ac669892b19be3d3c2d183c50ac2059446b89b10aa614045c992dd0c71154e40885530f164bcc3bc45538de6204438288550c7218443188b93174a1a942db8f751eee01cc32b859f1882154a958c81105b60ba45df88ab0b7620ea0d4c3ef13d227cc669892b11c6337c7a785a3078611e423d81690ac20acc0d488faa26b0ba47714c43880a11a423184332592326c327884915fa2dfc5dc838519662c6c3988bbf226a1ff444986d325622f0c1a68ba514ba1bdc5db868518852976008800d001e2972958c38516d20e0c5db86f7252944d61c2884916d210cc446888f11fe2f0c1f79095070625ac5db8cd31256337c1e286830d3204dc94a904b1749101618292c906ba101411c92b100f1101618292c906ae0e341af835d1936193c18c8849080a44d26c8c9ef13e227cc34588df11b6238c12287131b222732202c6d30442214c11c80790af6204437b8afd147e2b2c5438b7f16363d1c5dc8bb7036a225497a8865113e2efc398879105d221544f589ef13e61a2c34388df11c609142408d91080a23bc21c843718314bd65dc8b7f17861a24621c9eb18864bc4979c73f177544d618292c906ba08e489a8078a5e31e543678b9287db0fb44e647318c6e1e44398837887070fbc84a838312d54bbe0c080dc8603099c13282a306014bb6406889aa5d7019c27585fea5d3389c43652e78e961d2401b52e598760374971c06104314b866698ef6a5bf1dec11c86cea5bb0c143c4879517762c6c96dc73f071a49aa96cc74717794b462c68504a593193c42480fb015a0c146208bbc9d7b0bf475c464f860a0e3c962864f259203dc96792d51d7a4b4403f82370e961dea96bc20d06754b4696480f70c9e0c141c792c525aa3af428192d0a5ab08e4969c46906a94b4696292c901ee3dc4967c811102638ba67cc50319f14b364658892a5934b141c7830506b2193c11b803906ae11ac15c808699f320443bc473199f22152327c38f060a03d41ac8357258a11ac043846901922124429823110224b2441f80730d9e012c39881310256224c38f864e8e63012c098812b0e62193a964c0c901ea0c141c783590462004c1828de715214b164238849178901de3428076a1e70d5c07b80f5047208dc03c80370573140c4088f70851b2cac5a38c0d17d1089637890f283b3076415c828d04494b06185830913a54ae616382fe839f15dc45a92b90946127c0be83af00ce0a841f083dd039e064418a86ab02b14ae62bb82a700ce05dc51683df058a0c4c17f87c505094abe22e8894a55b3a7c44a88031c5d4aae06983388cc31a3c330524d883610640334931926219ea8fac5cf1ade24c633c814d0a86019a11fc3fb240611e418f91f5047e089611289310405473e41f91118f5a29e45584ff588f23ea6683831e9f3b0e741cd80469e1310547844f278d764932773c6411d8b0e6c42f434d986e0d3467e4e3b8c82) (ReplayFast.packedGroup 6 0x4c5299ac84d17814cce2ea85d700f94cc67b4886aa65f2ddc5a28b8d1f862ca2996c06300ca10b2995cb8507f62cf2994cb5b10a22efa993c1a3033635ba992c2e917094c8e7c58bf09f574c8c7d58bfaa64701cc4278b5ca64309ec0f7531f88ca119c007531d9ed22fba98dc2d7059e1e9a98cc1a3033619f298bc46b08d2003a98ac17302ad30166028b9f1782186c5ed432b86561e02070c131026605e407053139bd24b3622c92cca61f1bdc33e52f1967e4b160ff8b22a5730e9c1b952af874e0cda955cbfd17861b7c5ee4f959f2a2eea94ecbf7177e1b7c5ec50a7a14e2f128ffcbc3220321445af50a797be18345da508797821b7c5ed506b80e62fb2831d26f1605416611b8ed4a0a32ef47cfc84d17e13e5636f8bd49ec721345df4f518e96025a763cec71ea22bec30f8ba89ea3184c30c8b009d8f2ee45d2862b15f939e634c8b829bd301cc5ae88511781370e20b80669b2301cc8424d8980ce150c6774cfba34a418a600c19f03320f92570c2d308e128fe0cc80a9020128f62ea8de893e7084c1cf833e8833003c20c49f188461f7443f49ef860e47fa4f4c5cf20963a4433f49cf80e62fea4d5c6b10b9e370c43e87cb19ba05d40bf904b0cfe3a44303499180ce493495548eb840a3d8a42ac84506120c2c01d47c1841a31a23cac8410675198e39f820718d118ce2618c0c8bbb083c19f4555836606d4475453580522d621cac7470f4d04fe39f877a827704ec09f407380e63b1a1a6c2d3047509f6215852a817b227c1a64077899e39e2039c849017a4b148358b37147e2b2c58d837d00ee205c3fe827d0da648145bf83950a6a225444f88ab17862ee41fd85dd17761dec3bc82390b32297437c8bb70d1235fc4ff89f91406253c67d892911b62b84190865b00e6215438687950aaa15f44c8407390a618446028bff00e641ca2eec849017a2cdc96280770ffa48145bf906b163609f41ca8535112a227c5e183fb11560df4429878b03fe2a344a88d03129e31144f489ff177a1d6c42a886d098618446028f5117fe1a0c56a80730196180229ac7fd08d211ac52e85990ef10e5642492d884fb212496c884920d62c6c96280770ffa226c234846b14ba4bc405e8b37242e2da447f8bc307e6224c4568b7f086622ac1be86cf0ef23014281885513d227cc66988e3184211e43d789aa80ef2124962906b163602f459b837d177e1e44987931300ee226c90b843308d211642358b691f3e2dfc1f4896d05d23fd467d81ff10aa2eec60281698e7e1b3a03bd313261e21245df906b258a02f442983950f5e01dc5dd87b117862ef43a387a70f4a16540b486fd14ba152c11c8469228a09f403e831106ba0d5407a83b882d321241ca8bbf00ee2eec5de8747261e1ebc3d287b1178602f459b906b163607fc3c8837d258a11ac37c81a1112a2edc76188a316fe0ba40b4824504421e041ae84b7062233520b4c849072a2efc03b8bbb177a1d1c98787af0f4a14cc3da80bd166e41ac58d81ff0da64c4c5dc879106fa2b2c51f893511be270c681894513de1d6c191831f253a196c3318855147a17740b58903210d01de1ca87af0da621249898bb9261e4b1405e8b3710a61cfc03b8bc3177a1e9429985951b2208e403c846b0df206840ce8895176e232c3448cf50cb62da447b8a031c4501de39f875126264c3c424906b16362efc3c881690ef608e411b80770d9d05a643283950f5e1b4c4249313177241ac58d8bbf0f224b1405e8b3706fa2b2c51f8b93180a16bc42a89e913e2340c46d86330e261a0c0b48561191e2dfc5708053139e1f021cac6d310924c3c8358b1b177e1e4405e8b3706fa0e545e1853510aa27a44e18dff17761cfc8da8849017a2cdc8358b1b177e1e441be92c50da60e545e1853510aa27a44e18dff17761cfc95c89db13724c4c5dc930f180201cc5d28f9517261b3c37c8e3500ed300642480bd166e41ac58d8bbf0f220df496286d3072a2f0c29a885513d2270c6ff8bbb2572276c4dc931317724c3c6008ba51b122e4c7cac5af1bea39dc3428b7f114644026c4c73f108a0c4483a4c01909241ac58d80bd166e0df49628bbf0f221b4c1ca8bc30a6a21544f48d0313864c3c600875917761cfc4228311061e0c345148b6909c636247ca8b7f14ba228c9574c0196362cdc0ff8bbb0e7e24064228311061e156c514463786220c3c5144395a57227fc424931317724b1405e8b37072a429a29ac849017a2cdc8358b1b0c224c4c4298bff180a01cc9868bbb03fe0df45df87910eb2272c4aa831f07ce0c8c0b580b5127a2ee431b8c012572276c4d692c5150e2b2c51f90e30c062edc3418cb70cb619741458137013e34840628b691202241409e88d720a214d482c88f8a5734c4c424906b16362efc3c880bd166e0df442989c519f621543088c0517fe01cc9868dff1775429e6e8886b1dee2da41f38bb7061a3c3c37b8a5c872b2194989930f109241ac58d8bbf0f224b1405e8b3706fa214c0428081047211a437e88951196429c42a89e919a637444358b6907ce0c344e88d2106ba0e540aa80faa14f11a411c88531ea22ffc1ca807325aa429c420831125723352989d30f109241ac58d8bbf258a02f459b837d26224c4c3798a5d04723642989c8931136485c8e488af08662da45e18b7f200e3cf41f9896b1776))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc474a54af8d0205dc75a513587de44d2a56c0f5006d52ae069833e989f340c6698dd1189e31da875d4a3252243aaa54c5d71c7152562e780d92929529e1f983c2870f0df41c38af0a94b4afc31cc30d0c71528e9488d6ea93f527c5d054a18a9e48e2a4fcb910d322e5a802c6f7200952761eb85450d01526e20a8a50a933118422f800ea48f0c5492354979a6e08545285495a522181aa49c5d50cf619e40a6853f00cd51fe0aa8c47229a0f7c3409291271e060c2b486d0983b307403f499194e251fc10b43a187422642842c00d210952462ea85d700f5523e42183e4a91b28b436849fd861a27f29c7c6a9271d3d7e7af8216a91715243fc87a4a91317fc30380d70ca9521e8a69290a90b15140084e6180ca3982a41ca1307c60b3c1425481855210c2a3fc2a907c151f63a18745006d5156a2a89fea8f7175400881530d0151e65c583fb168551de36f8ba4a8eb05dc3404f8d9f1a417aa39c8430cda4532a38cba90b5e2e42a37d1a5060e5012a36c94f012951ae5dc8b3b22a62c02a34cb2517ea2f8c5b98b41160e07fc1bd805ea8cf4afc1f049c7938e2f82978cbbb10a22d5a4e3d2f1138d51061689440a8b31bdc37c9458a8cb204c8545463a28e27faa30c39d28311c2e3858b44a697334c9a58beea8bf167440a545d8dda1bc4008470b97422ecc5948be717ba1c2c585545b9cae3e2aa2cd2b50021515e5aa8699169d4d8e9b18bd6a8ab27145f09453967e3afc591545197c2513e5cd8b23177a2cfc5d68b05289600227c4c0631f11513672b9322a897185430c8af8a75b2e645d5862f1605285650a93aca8930ee41ab5447966a07fc58c52bb9106137c95d5445967e2eb45c38bd702322c12a21c3d1108951061668780981308b416c437198120db41b88b14a87f08eca15543d8b1e167441c543b8baa42b490d93cd002150e64528e9ea86f4f945ac4e6583da211233ac8410cea3992776c3131dd90f4e1e987aaa8430c4ca1054358df20c540aa91eb26c950ce0a983e4a8630c54422542fa24e50b64288a5ca85716642ce8780a6430c4c3a59321046a003aa14c845284f0c4ca1253a3a7462ca2a12c07d00fe01ec6c85407a80e2ebaa0fc843107e507aa11cbeb170e142c591542185020f92a0fc00f044e4c82a0ec67307c9506e0a986f10cf94c86990800ea8334fd407d4f83810a3e0aa0bc5cf2752180aa0ac84f16bd504e11c8354a8232d6c58890071695503e2e793a913d23a440419314a81b305c3ab52298f6248a2a05c30507224d3c42281e51521302e8048b9318162e92a04d3db1785501e5fa869917b1501619e83370752037272fc8430cfe42b472f51c3914e470aa01c86d26fa2cbc6bf8b62a7bf4df49ef8b2ea80303dc71753ff8c6e21129fec355022a0d729fdc0791c5e0d6a119c5d704654fe60548036a0bf417c5bc53f796ee2db434c8b66a7eb06849fa5087a10e2fea9fac1990cf94fce378867d03221ce29f8c0d50c05486e2a4921aa7df0c141c68336a7db05d472f53eb8a921bb433c53e98cf619fc37b8e90a7cf285433f53e590a22ef2119c84306ba01e41198038a7c72bec58c901916f94f865d48b3b1b1a2c0215dc3c705760f12910cb3524422cea9efc3fb16c53c560ba8f148467210c119835ca7bb210c7d19332917305fc45c4fe39fc62b4a9edcbb90d322e929eccb89086a2d6a9e8d3d1169d4c969928b20a7af0ca45648cd4a7ab028401b53d390a22d729e8c43516f94efe37893bea79f0e7c19d53cd8f4a0b443d553cb909e2d5a9e4d3b700f94f1e5b98e2316814f1640782730f4d4bfe18892fea7871ec46e853c1900e4cd29dfc67d0e6a06440ab53bd841e0cda9ddc30925310f0649583c0a7732d8c21f8b48a76f1d3c2f587a6a76b1d3c13b87aaa75f051c0a893af00cd4ece4279126a75319e49d4867ea7631fd46f753afa09a01ea9d6d31506794eae421835d06aa0e3c80a53a9833a4c529d3c23906b94e9687684ef0ae619e29d1c1ff16894e860068156a73f004c10c4e459c8a2cea9cec3a306714e6e0758b86a7330b3c16482aea3cf117c18691e6a72f09e43d5536f860e4dba9cac01726e22b640d18010922f4df448b539396ea388c5a153718baa00542a5937094b322d452c539197be2ed45a38b8f19262c329c7c6ad00cd4e360c0818306794e2e1c6934ea7132cfc7118b70a70f49344f953859cbe1a029c1c38f269d4e061f989179c46245c1e1537f9efe01ea9bec3f307de2cc29bdcb6f19be2e129bcd24d06714dde0089337801e4cda9bac30f062201fa9b8d3710d014dce45a8c8a9d4b3a94436537182ee066c0ab536fa34a0cf29b6c0870c493cce2eb8f3300194dae0cd807b0bae19ea9b4c03b0c494d9e62393510cf14d9600685952473175c91c53638d322eb29b0c5cd0b3d364640a83288c4300346c846178c42185c5c85357a6ae2ed29afc567096213b29aec07317f14d6e1e28b74a6b303440678429055e019a9abcba30c2a2f129aac3e907894d4e042846ca6a33a44258807ea69f0c1419d4e899d122cba9a6c4af0a094d2e7529330a6930e9419c534784360aba9a2c00d0031302e3138bb89807300c5ae83611715300e6018c0aa6870c1468f53418dee4cfe33c933d8baa175c03f533b909a2ef299cc011266f00344df533580e64cd45fd53158146) (q (ReplayFast.packedGroup 6 0x4ae24f3c6f513cd4a862e992a09b6b1d2c6da52818aee4a02870c74521c147662e791d8a38f0c148e34d4b8e9e352a7c6c3bb1f1955d623a9574aa531d14a9451c98dde4722a64c6b12991300e18c8c02a7bb20fc9ee534387164d0a9f6c5990a094b5e18492d6a1f7021487d47d78e7e1f5a1e8c3d127d928762588a1ca30f0ab48c34d2f875634baacdd02f0e1a1c5437081b6ab3302340478480ab2f1f2c83255958dc2564e0d6870eab2311ac6d7558f813e0aeaac6c7410f9655be3b3956f0ed1562e3a087cb29661da2aa9c83f0baa31a2a22c9112889553e21d95169a931aacaa78db110fa0ab46a48eaf2aa6109aac4cb0d168e435c5c75587907a3cb42e25517aa2e2cda830cb4f165a2d548308af2a137337c904909aab0b2ed45c78b4717fa55745ef55839182332aac0c56b0ecd4fbe10993eea34708348d1557f842649ac3b584dd258155f62b98766aaf7388c693914e9d3b192c74e55798c9638c2abbd35f218555d6ab3836b15e155ce5bf957190a22d2aab7d35f279b4f344b187aaaadb0ea4779556ba6a6226aab4caf7086a2bca944c3b11de53bd677a8ba49fb723043258fda8e5f0bec133826903be4a2410e84a705561cbaab3c36106ca2bdaab2cbab166a2ebc79e8b188a170fa41af81b521ae02fc21a832116be340c1cd896b0a162ca2831d0631679558e5c7955d168d2356aaf833906764cb446a55618552019a7e7c3050bae17547e795311875557e051817301b931466288338aabb49bc586555b86f62c32aacc5770ade20f2aabceff02553c4e7898bb4aa2f2da45d28bb916fe435c57e54d7964a2dcc5a08b892a2e0dd4a6b5555967a2c3c76c8b30aa4b00542eb95250d01554e0ba817b1d2a19f42c58738a7e7238c9f14d499b621aac6a48a5518b615c49f98dbcaaa310ec86b554f91661aac6d8887d1e1615ac2b893f329fd5536a5c94beaa973e1c5bc5549909e2d52931c43324c546761b1837b15e53e165fa82e917ba2c2c7c2919d14e90386717800d01c1474e460864b03960ebc39d808323a5551e1b18f3caa8b191c88f55438aee1fb2a6bcbbf175e266c58346ff8e8a1bfa97bc03b00fe535a2a2c305108a151425f92f7245e3382aa0c5cf0d4e18f42ff5345801e4d12259c309096554fe07f80b2aa7b4f54548553b899e2e8aa9cc6471a09262e006898aaa6f22a4695553583e202d49a7553386ea37c27f7c64b1fdd4436651910caa63077c01c552f909a2c6a6f0c5cf0d623782917c679245e1a02a96ca510cd61f4c9da54e9818253a2a95c45b08ba4212980c3ef1e9e10d498055298fc2082c3b6552796322c7c5878b1502322bbaa92c5970a9d548e5eb81b516094e2e109938aaa33108ca8c535381064d4aa90c4691135151604180150a8a055c34048d5855205d4033447b88f211ec159818911a9547e5aa8b4f165a40bc5794d479146351aa8ed4bf2a37150c3d25519841e4fbaa8bcb8907d22d02a8ac59b0b2e130403f5513915e4572798c80d1e61544614e8c32a95f152c51e94af0c61411e35992911d6a411c14e87a6aa1f152453c52cda59a226aa86c5491551542e524829f085954269bd886910da39743d883ef1711541e1cf8205067d4de61cf9378aa0b0e4c97f8354aa07116c22e8da0aa030bd424e54ff80c615dc6de54f588ce01ec915c5d72455522e10a9291291151d62b486809adf35bc8ea819b262950d6a7a8d6e93633a5c4028465136250d418a9486a55b152484e94751851097e2a4825ea13b30f4a4543c387de334c4958f4f07861ebc84e5283861a118c95692829317003c008898aa90f19a4a434209a3aa2a4419d820925214d8e9b18bee9ca3005400b84bf1ca136be9d080111b5d53f62348894a9f74d8c75254f988ca34cc03e54f7a6fa21aaa7ad31523a950ee3a6854b287553ce63b8e44a92b0184a4a4a818baa2a02a78cbc328122dfc66f8b68a9df1be49b554ed9706337c5b654eb911e4a8c3404dcb81aa372aa74c0b900b5539e35885cf110221f42098f0b0aea15aca72d3a923a9538e52086b729c328e444054df84f2491aa6ec15500fd536e32185fea9b3152c03e4dcb8b9e372a67dca41110527b60a689ed19f54d26441934901a62902a6bc5c90a51097e53c91f4844f089c12f54d5850207baa69c17902f60ce28e6c6432399534661e93b6a99f0c4c1f154cd859e0f7a6dec6791b7a19f2a65c27107b930de3588c3724ce21f46168e8d02ea27a48ea49e5802227927decc3d0ff63ef28abd2bf089e128a4efc091011a1c524d8cd330b9e26c44ef87c9187a152c9489156a97b4afca5e54c98b9e17fa207c40f041e0c1c19b54c790d237449fb53b78e9e522c9db800e8c63005c3a68630a76f1fec9db547f8e9a152c53c4ffb862a51fc7fd800c99f70c1c67d8066a1270e0484949b19a66277c3a689b09a671d3c1898d32a4570c54a3f4441888248aa8fad29123e9531618391a52979530e3e385430b7e13943578578a9830234047847ea11300348444dc3a97a3c246e154bf9e16220aa5ec3df07ba0534a5e4a818e9a2a02a5ec27900cd52ee5288930a973150c2bc4e0385c6380a4b2c29d12c948ae920922aa2d71a9c8b554b785260d5aa5ac0d123a952cea59821514a24282a59c2a90f961d041068f0b0a86474280bcbeb17ae405c40e54b18106) (ReplayFast.packedGroup 6 0x13b49a69206abfb1cfc6239581029a33743b487672bfa4d34b30d5310ef9560633e8e950ace5602abbc7cb2b2e55dc3b354938e7e198cafd8c472cbe524c3f095fcacbf141401c877ca6734c7c99c4c6f875231bab29c68102aa0f5cb298844a85b50b44fe565d87623442b1acdeb2c69596e3328356ac6b38bcb1a4e9d917a3a726f5c39b1bd5596603286a9126158fe8f6963f08e1507e04080852666081ca0f5657965a59564288b36a1c30c4c8708d32aca71d0c3a2807eaca3579cafa564f983a137403f4d35862a34d2b26c5bb0dda20ec17c848f271e1ce2b25c6ed0de25912397c8bd0e5e3a74024564984fe31aab23c66507c959164d49089131626bcad3959d2121590e17e829b054a0f72b20c2ab043952c69c79492a91f58e4a47867a84c7020404282d11a1a0f941ee8263029a52022e0c5c10e4e52c2b1fc2c9107558f600b9024ac7756ac5e24773966e1dcc57e5639988e09ec138949300f958de45e93058c962162119d22b260a03ec11955d79182447c22683970e3e1294aeb82c727f558d6186839b2ba2021c1ab56339166538ab18c04904d158bea0d87670ad6019aa4dd38f12614c1604b830d1cae1d0ca3e9304a8371dac15587669b630d8471647338d56054c915942100f51aae04080832b99073645986ab1b62526c5318417257a15c462d87390e66506c32581ccac5b114c44b55c5810657127a4cf49278d58ae05f832495b7018c03087ec949f2e6c2678bac82530c540aa800d016653340bf812891f7293c54b8adb11f558a65258a9315ae23eab13c5770fd158961b28df6ac4715dc3b35467810602040a9807b28f60a142b49466839f22d40e78a62ac4311bc9fd561f85e208b413340978e8a025aa66d4cd07c5587641e883305960bf2b0dc8b1293645d435b8c2cac334d8c43650b3862642caa22d44513fd585e45891b8ac2b58545c8862b15f15856313863515f5584e297852d0ada1722b08c1b515dd56265bc905f176a56245ef560f96da2ea45c18b0116760fa46be560d98f6021c670560b80f20c02b04c8db12a5581e14283e09e971a047a5867a8b9b19e42cf86b50b99581629684b51b3d580e5eb8beb17362c143aa8b229bd70c3422f8deaac030d841b48b0e9a27344c08c55ff9bea2e6aafec7671106138495e55fb8d6e294466e8f16abf30aa410f555daaba2e3aafbc2cb04cd57d61568430a9c7538ca4d55f3806e00e41ac55f1abba4e5aaf7c8bf19b538b6716886cabdb2cac6b58b0cabd72164af4c3af0ca1573e8978b58a55f084c9575523a41229d2a11cb872a46508aa6fc46101f23382930d1eb001e4c7cae74f0992ca0864154924693db0c1c20989ed29be3c2401c807d00f600dc93049ed94a234dc3e889eca9eb1be4a7a55e780c6579aa37c7690ed615d4a3795e780c21fa2a6ac741060e0834a6a55e580c2085452655e38752577aaf0c3a724d5577e18391a5234e0ce410a80d300cd525e3a087cb292e1da2aeec66f07c13a1e6058ab91d8d27f603c80111c5e449c4fe8e86a9d71eb499e94eaabb74534142555daaba2ff2aecc3fb2031575e1868354abab2e8c55c8b6091cf239c476804303f60932ae9c84d1619391e37c8467112d1a7634f869d18e9207e40f8e47090106c60d8870eaba30c346dd549b90fa526c43f54f988ce573a8f5d4f9062a05548f555cf82a6508404086f929ea57362a5947aa9f3203c13f94f90e9a572e2a587acab933984aa155c7965a213c5a34f0f862a3c3c8a68ddd0165497e3a6925eab8b02040a9867b0d0215a479c8e610da20f8c0c08ffb2b8a153c00b8284ab8b152c140807aab87191c42f4a5b8d32328c6698a5b0c19431e3a090c6ab8321445ac55bfa3720e6c42f888f27f61934116835b06aa0c4407d55bd9c0e37d2addc1b5210556e623495a89cf33d3c73c8868ab6f1aac45987cb10f921861d68860a07740ec5f4472f875a1cbc89655b5971e35f458655b3970a35f45814ee1917e0eb417d8f2f0e02068c77055b18f96565c4b187a69c9f20ec72788349b53116c6d455af90a2449a87ac3af0c9a43d2ad6d14f161956ae4288b60ab4f003400895a6ab5322944028894935f0034008800f135d569e0078a44ab4b341c7e155a387d235f47e18aee90730a9441c55a191623852acfc64d1d01522e00a8017062d16262b885c88aff16242bf8822a8ab10e49aa469b81821a6c2f154278182178a662c6131989245e18c891682b7004c0ad47558c6a1d528e3c315284d1556046855490f7068c43d41cf839e3c0a7bbc3111eed353e20891c6935726ac6a7531b900e229c44986ef0e8e1bcc44a81a3010e1e0419482cf0f5a4c6c2b5912494d334fca2a48c3a20a29a2397c8c30e5d27b64f68066a7c3173ca454ffb82aa3fea9dfd41b277d14363a5850ca09f0ddc82752f7806a4bda953cec727c1056e953815aa90718f488b54279082509a985c3072905155600e855486571d2c195487b81024c2a0e7c87b039d4a1e0329286a06f1a6c81b514b860e452a823c741208d4ab637b92acaa0b115ca824c1da67a3072a07c5fd281d4dae0d1936aa72b1d349ca42338baa08caacec62f0011198e00b8662823318ac08c5207802e481a783c6851e0d372e3598dca9f7b01847de54f9901e53e2a89c6f52a254d969b28c46a6e34dc451e52b98612))) (q (q (ReplayFast.packedGroup 6 0x12548d74931917e586c91589310b9a175460e8e6128ce438400884ff05e62004727466dac3648ac336801706263594a19800f0fea054c63ed14d07be0f940f081e70efa141463e806303063a5263ec431227231f41d48e2581fa07540d24c7d9de630ea336d61b245624c42e685d5183a19b425b947b0d0220040a6877b0da20b1c2bb856f106d307633c867b02a64384534c4b7007524c691587330d4a1fd461e832919aa05349998cbe8cdb586c730877d0ef200e44008d0d0baa0a140a98e3d08133ce41f0423397ae2faca498be0839f08cc0e7922b146610243368a692b4e30749a880171aae073c77d822b257e15bc4988c5d8a02492a60eca33267a509470c8c1b8a06306a534c0851cc24d4453496270ed21d9c0ef8573050a5232534c8091a663ffc2818cd48cdb41442048233039e19b4ae486a48cdb073c35287cd1d6a52f40a68a2d10861e7c34041cf839e15e645a8cda881308cc623962308123174a309425238e19b4aee85790a0231f22bcc3d30fc613c42bc493197de2f8498e83e7080e58645278a688af34d4477d92bf0af216442c687788cdb518462393512bba54c477d94970ed6139c95f440984660f4c623866d108617544989425183a1f8ca14966128661ddc40a82cb27ba0b44a4783dd0cee101c95f84091c4a087c1d68266a85308cc1e98931183a1f8c33685d5188e172c2829560983b19b42ea8c471262509411983d310864cfcafe9581286643540a6881527ba0b4410583dd00ce0f9c27387670f5e4cec5da8bc517be2d1c5fe8b0d017e2992531d4572a3d24c6336823307a6311c3998da10baa1732336cc470cf219b4a1486b5896e5982336c233188e28f449884091dda173601c803b0ef90f4e45a8a6284670f4c11988410e921d2c03f81552456311c8a68a5084670f4c04280830466173428086cf0b22516c336922b0d6a005c7a08d5724951ad699e8e19183919b6a2d83d3010a4d44a5d95768b9b0f4c119945b2b4e17349158bf10d6a140c01d91c7253219b41ef83e51e72079c89c8f8a8d6b08cc2e695a717de4c7434188691402390c915808501061ad42ea94851c32130235ad1c700fe21147a0866d1a7e0f940f387810fde405a2e6d5a7010a020c35a8a5109ea51cc4228313062a471ca8a8503290a1732ad3cf292be25722a2dc3d328c2516a63ecbf118fa3e2aa30c08501061754a428678a8b70f4c623807f27af41649a851df976a2e8c5a38b2b161a56745f44c7d846e36d476183550b2e518262ecc47101228f4699807e87a70f4c9158a3307a648ac11993d72b923174352966109fe471ca128845286619b48ef88148d4b48ac39980270022003c01d86a498bb08cc1e993d72b9248ac63e8bf118ba516c2824c5d97e23174a2dc5d528b531768e39425108a593c3368c5d102931f691582330e66009c0088c7ca7af0f4c91588c727ae569c42d966109fe471ca128845286620549ee948f2c7205341ee832f290159863be877905aa2052ad3d5a70a0a12dc2ea8678ab4f172c1e9823327ae1f8c91595610baa395c422867b02a60044903822f0ef955868e3942509e22114b278815291e58e49ee814d0cee0f742bc9560a7af48ac3998a3d0d4a00ec6d0cd331016003a352c6a527ad31f6605850527ae202c00795a7135e27946d0898b18fa00621e9c3d32cbf1d1cb1186b51c6628cab11cc471465316627f920687a7588ca5d8233188e0f4c62c88430baa5094a1988152c724f741ee84152366087aa19c77b046a079ca199294ac9f1e049eb81e728654d9e623867926ce00ec01a8e1f0a5557c635a92bd14a21adc52082792be152ee7728ed4a43f217c290826698b3211433c867b243e471a1e9cc591086370c3e8854311060f4c33e4c59908a52ec62c87d311053b961cd8ee4ac472944a3994b99cae3b52a49ce37173551be5208e2aa43f12dc0a990e18efa34343bc46638a0a3d04b2f42338e7e198c463922b10b608cc041808526a25774870850120a6593c3678f41046e077c404946f0765438642d88590ca2525c1d48e151fa23ce490f42338cc6231c42d922b0e7e524c82990e104660ecc18388450baa57f4a6294b909ce588aafec73f28de0834a1254b9a98a139c3e68d67297108ce915873f046641d404087331029438633188c72456524c39f91b91b6e43847308f392bfa589c3b48767040e1374a1255fda4561ccc776942f00fa507e27f84dd15014386915873f21c256040a9942f283e08bc04b86790efa12dc03e50e1a4561ccc51e942f21c201f2a49c85b10b21cfc32883a91c2a3f4499f80170baa409442284e12cc54cfe39f85052cc231a2331c73f2926020c04293512bba198c28081690b224cfcabb924b188e139cb2792bd1df54cfe39f95fb04564cfa331c0850e7e198cabb9496abbb165c2c98778aaef1ad452892bd28e6395c90f5497988e19e42ea95312aa54d463bd859b0ef9198e39f86632bf64cf4623867b0cf205342a493512c5d524e39f94932cca55dca4b95dcaaef1cfcabb8a51283651cc26e91c7108955deac0814d19ba1d9cabb8882abbb538c3e595972bfa21e453895dd0f55599639f95fb2bfa56040a9814d1b223374a0f8767012e4d9aafec7cb21421d9cabbc4e72579524e39f94932cca57f4a4b9576accb1cfc35a8a5128e6395c422941b2cc7) (ReplayFast.packedGroup 6 0x1bb413d850505970b2c04389310efd0b2e16592950efe01f41668d348597517c1688d3500f909ee071825d0b760d2c376873f0e8e1d2c3a488410c8e216442f88b304f61dc401d929502aa48e4a6690410a9e14c48c58f3684f714bc2938035085648e212ec0e304ba09ec45f82cb02a6068ca5c91af192a5084991471b810201ec18a87168d6f57a442d42cb84ba09ec45f80e3039e1c040e786b5001e0b2a35ac80105e6354c782872322ad09ee071827b02a6068c8289421292252e227ac57309e917064b283e284f709ec07185c1039e1c022e0c6ed080a43846d086ed0b820b2a356ca4f13fd09ee07181cf1b2210142db827b1086507213dcf5101c6073c2028d910b6e34d416390e104ba00ec38084b7118209ec251871f10b109ee12e92bf0d52510c33f425d81c609740e7827b1aca003c0d181a11d863b52339c7af208509ee071825d039e586c8d78e3d04f61fd481f82711b12053433986f10d6d19ce20285c1252909ee071825d0e36073c202827b0b9a00342db8d3484f7073c008870110020b1c45e85bb10750976071825d0d5a0c4c94c867304f602040d19421102a50ca356c6ad0d6a038ca5c85d5284a58cc6804a4f930208ce1198bac8e432fdc5f4878517451ab612e80e30d5a210c339872104f602040d183e52842079c40a877a84f7003c13d840507c91c868d786ad9ea21ab412e80e30e021c843568e3d01c6054c35bc1a3149e17342a590ad1e721adc1ef4a4f8342068c787473990da1ec499547218d5a038c7c1825d01c6364438dc87b26451c5eaed83e48d5b097407186f121c21014165944d0b83202c13f87ad1a6a152c01d42cb8de2517400685cc858f0b2c163877a8b771c6c39088588b6f0b34168877a86971c5c6eb425d81c6073e2cc859d0ef10736142924681c7073c0e6825d107e1d243a587470e7e038c45e88590c8e192c1a595ef190216dc242807d00f659122dbc07f0ffe5934915434b917a216c3a3874b0e9220fc7fd88bd039a020c042807f0ffe16ec915819308e20d241a595d081c7073c12e87470e7e1d2c3a48841107e17044608cdb1ff60734041807f02aa48ac6238f09089a1ab46ab8f3f0b6e012c8e980e32a7d170612e8747107e3fec0e781cd04ba1d2c3a4883f0106021403f81552456311c34084710b2e164c3bf834910b61ca442f425d8b824f5c12e46a597c62c1c592959d173916de2db8c5c8b83097499e808526a2145c72b823a8a2f08c476a448fa8961782241cb851f6a514a1e8cbb52b5a2f12131d5b3175509760e7825d117a098c1e88013002e0c4c6b2800f02a6216c42c86470c96170433185050efa36cc0f383e307ca120c0ca83b30e721aa48d243d1a35e52e2131c8bd0fea40fc13894b104c509c613c87c90f4d09760e7848f04e2005c12e88c12cc2098e42c86470a0909761388313091e097413193210102054c40a83e303ce1dea131c31303be07843bd893107b909760e78271002e123cb3085050c8e217c00981cd07a209748d28411065e462c35485bd26424efc748853084bb005cb30850500260974afc93210102205483a8ed484bb0c4c115877b102a0b2c7d1893104ba098a1e8c1cf0c8e005c00981cd2bfa59443b487670416520428b938f02f61cd2138c48f039e07348d79661090a00ec60e84af096e13fc341938f28f61a0404084050d4a073c9c7827107a20f7435bc30d1da90f4604083d11daa0d741aa839d21551a961388e3d058e08bc812931d0fc6086c69f82af07ce2fbc43689ff138a2f845279452891f073c24781cd0d6e1a92399c5170e691a963998da0892b33542a58aa8891f073c0e691af2cb2526c247840524561a942e687cf0a9600444058aa8891f46bc355943100f5073e24a961b039e20fc3a587471466055462384850d023984042853b28cd12160aa8e33188d073e24a81cf28e6004c00b83131aca471c04187ff26a21b3c3bc822b046e077c0f392d1009611c40808f3f117e20ec247848b090a218c1f195570ca151d6a3a8bb2a90b3ce474a8f3780c63cdaa3acbdd0c262f0aa39c495235e471c3ff95dd0ef21a0428194dca38f073c2028f0388c23b5224ac495010a471c41f87490e961d1c03f8155188e1a042b48f0328df3984a33c6d1050a060c9234f03892a471c41f874b0e9201fc0aa86810b26165c70f873f188e355c2b486830e8e21040428083039e294495e924709ae0a747818471138f1dfc1a48231066e217c92586111a7e2eb45cd8be1099e271a8e3c1cf238e113476a54618a92202463251c7839e471c24a8085010611c4a2dc23726a150a62cb85931b694f7613a83e2a38f073c24a933d0d6a2114a4e807e892b125441f87471ff728ccb1181551c6751d47194495839e1adc24a4efb971e407c5954495839e12542288404892b12540e784051df659847fd91af8baa175c2e64ffb82a638f4ae28681096e471a77dc1530d5601ec2eb8efa880b438404384049df738f433d86811e7215a42a586d10b9a060418a94cd1ff51256b2f849492630b5c40a4495839e125435bd4991da9125624a86b58bae50c224ac5cd0baa211460e83d70d6e1a04a3786b4839f073cb0d922b146612543ff93510ef2140c82c807e8cdb302c5f085e30bca133ca4f4495ac3648ac33688bf12620c4c6b2800f02a60f7c64a885b075e)) (q (ReplayFast.packedGroup 6 0x391c36986f9243e00344d48a0913ca42244d7898b039a0062723d3bf1b12173c875889700ca0184ac842898b9e4e6c10d94c90bfe181497a86af214a0c4405082890dee1be40068469274d0a2600a8d490b9e3d2ca92808518be0a2418187e326b115161c8839d0682118c186854510ae362472393bf13f915162e794c90bfe4bd4a43922a845b173c9cd92750092151439f8de7217e173442d84e3204a08b492345458b9e49d49cd854521da217c2fb89e90cf242b49a08665269a216c870888f1fed15162e79275264601242a286f70df2216c447888b27f608e483c941280331d5400c53bf88d24ad22a2c5cf27363524607885b113a22943f1933706064efc1829495152a1514af953bf88524d1c875539b861e4a629a3c289268d4ce669f9016a66f08c4180532388c6395c186874b06ae4b5433287169ba72e345948be716ee374c5a253219e7a2c52972c66506b94a961ba8aeea48f43ac1088269054e1dba875c5cf21d5490e05a8e2c845b1bdc37c888f27f608b41ad835506223de290fc6f70df200426d8c3fb1b61477625793a484bf173c37b880d0a92097c340874d29b92b960e8817902fa180a34ec5af136e276457287130e2a368c370869ca3a71d04839447b87f61cc4a53894d0366076c04f847aa38f1e1c91b51858f9e1da28b3c5f72835457600a8017062e3dea8abd60b1a1a57da855c6451bc540165dc8ffb90a22d527d9c64119413e165ac8e4116093cfe9bd93c70f6239a26d0c9ff140a253c4718da11c893ce68f48e449e1f4bc43d893289e1347fc782cf0516c60d445984f059cd227fc502894f11c6490c7224effa1da39443d44e69a9ee03ac5974e51a1da2ab43d6440f874e103a448c46d1122066c3408e511e9538ce4b689ff273639126ebcf0d299136861fd831e9b23173c35894e711023c347d986069a9322a469a913b1b1200440068079001e4da46a44d898dee34626a4c8a922764ddc69ac8a90df24572680c80b22cd33e6404950c98fb14148704c4398d2409410b806509d93076118839b159335b476d4a4f916635224e3cb6516e61e4c58949bfabba12dc8704873a5ca2a42168c7af0ece4c72165c80b0f5908ce01d803900fa17343bf8747102904a6071812901061be423381531c8e461477891c3113a48ac11980170e960c4c63e423382a6119c37c8081010653d438b85d5060e19eca428e612c0d04a60718129114a50e480281cd8ffa4a52094c0e310e604a41198341061a118c4df81cd002a05541688d3507be1bdc95289fd113a4b548f58391059526fe231874b1d8608dc62141cd90e608cc1a080e3039a1bdc4fe881300fa08e43a4877a90e7038c4548453230a4ad4a2c80290dee4cda356cb8d16522e845ee87551615102600b800f0a0a204c564427b80f200ec31289be8467038c11986f7081209ec00691eb286d10ae1d3921e88131d2c189800f263e204ca19427b81c608cc37b827b0e7e17348d790e11c7a004463384af0ef608bc812427b81c608cc37b827b113a21cc23292b484f704a407182330d5a040437b8873102611948f5933300fa3dc444a8749096e1dec2db8e3d045e012c204827b28a11026204867e84f7053477f827b22d210aa439c0110e4728cc2e646ad81c608cc37b942d0cdb204c03e84ff1ee108ce09480e304ba0b4411943cda9a60742168c0e304ba004c2eb8155188e003434088110a9214ec741946e84bb11948334233839a1d2c071800f10224d44aee889b0d9e077c11995532ca508ce09481cd001e1d2c07188110ef21b3c60584f711364d440f381df04563a0ca3095dd06260974168867d07c61a0c1f383cd07520cec05a8be1263a2fac69f823316fa2c64a388bb323ba3b7c73b42338cda26644c18232879b34fc98e83cd0d5a21ca35acba927c62eba1e6cb8d16523e145d042d1829a0f34a02425d839a003c3a580e3102204049a8822b0d9e012c0f38e832bba3464189812904ba0b440a68eff04f60744215c85702550b4633e8f3907c509ee0a68eff03a204b212ec6511cd107360718a330b9a33e42029067002104a6071931b114e1bbc8e18d1908ca4ce2071c0e304ba1d243a587470252054c0d1871a825304a40e6912f04f60734094961b04ba1d1c3a587491082038c3808f831a0216642c7859d02aa4d943bf87171cc208c417e91e7230e20da13dc1cd0252097439f874901c61bb445e95d72af258d4674827b2c96141440082390efd0736094825d0e96038c0e682d1117e57bc42d8859075e1c047c1865104764a6a168c1cd04ba1d1c3a5884101c628cc0aa8f8308550b2e79b8f3929410736094825d0e7e038c45e88590c8e192c0e695ef19021ad4b2541cd81c604a42dd88bd0dda58fc0e6800d1a6a0b146a941cd94660972094c25d0e8e1d2c3a4884105a204a42268397282657cc0aa8716825304a4168825d0e8e1d2c3a4884101c61c047c18d010b3216740aa93650efe1c5c11d83ad19b632f42448e61039904a612e80e30dda0b44aeb88c10e8e1d2c3a4883f1fb60b2c42d8859199603fc094803a8e3f580c5c3442b88e21c5a1a5cc5b24710b4607182d106961664380434b85a2097439f87470e961d2442080e3059602142c7859d00fe1dfc0aa93650e2e1a0c6ab847104620d24784885b118e21e44e342d184ba1d1c3a5874901c6) (ReplayFast.packedGroup 6 0x1be437b8da123d6498490f8079001a4da233ac6f90dee36842e786b123ae19d49d4854b26b14d9e0528a28a6b331043a38807014a28a46b183288ceb19d4a71533986160ce2997c73f28354c8e2c984b71e953cd61d58f34a5ef018c29f807b02ad27f62e794db2401273623294ca9097212c4fe41ab835627326b1d2ad1ac515762ae85590e194bd627f84c0a55b1d243a5807ca48f28f433c867b0a86051c61e93ae84bf20342a48c6504bd48062e7867b214a475288ac8a31d51427687684ef0f5215b484e46558caa1ea284ec2c5106d0fd61fa92092035411e1c783569b8705fc78446759116223c35886f90b9e47ac9b290b3243e28a44228dc30cea1f443d492010cfd3c7e17a8f1e85ef0bdc10782689f13012c0954f3f8e8a082c3b44f0999ba019c4418f0585521da26b7c2f704d20aac41b4ae5874a49aa566cec12229195614d8836892b05447a541718b9e36840b886a70dde32ec6148a3d1de2066c282936c82e33684403874702e22b9424a86b3208e102484e934d0ef112566d08f0515ca3bc49b888070e8e173c6148e4682e3368440387471e0a173c0b88ef126e24e9424a92ad1c8d12567788d6f0813201c4498ef10e8e006494886b12a1e1954465845d065105c66d088070e8e3c1400c86f91d2e2a642048f3f159a05c487544098dee1be42048da10e8e201c54c8f050b9e43842828f09002a152c7c484949d231cfcaee8e910ece579cb17478f8f1e2e628eec89b131647743a48404a3bb226c236898b05a614143bf5089810642228e3c89b238e11a411892950b261dfa8e3c46d1316156a7c9c78517c9304e6f08c1300f537863a4874b00f5195640990671126116c4654601914237820b8c04b0b9e00543a489bf1ee21dec9d4867f095e08e43008157147e52241da865502e204aa79fc8ad22753ce66818cd31d4a4cbc5f34c37913e30da2adc813045e1dec2ad877e95cb1bdc37c84090e7e2b9427190ea9e1f2dec5a68a85162d3c262e793ed095e12dc9d491d69e0b47746d04e978dee1be41944c1b8e92306c0084e45862628a2719c73f09c6025c42283150b99368600c906a95cb1bbc37c86f700321cfca0d876b21d643849f08217243e319c117813e890701cc74b40ff80e62f6a00cc0190c82216444e88a70b9e4c3453e835f1c76352432b80ff09061d1c4038c410ef21dec27f8501068e07a401c80a51eae02ac30286030a361a0c9488a9905163bc42198087032a04b48ff8f0f2ae6121678290051e7e27e45028da112be238c72283fb1e7611ec57a448381fe006453e8d4909061214408898b1eea23761a4889a890b120c00c85cf0c824c3442c889d1c764c7407f88a714fa0d7c6a484850986136ca078f4b1c9a180c09b868325223c240a8800d15ca204c60790670866021c3bf851b025a4ca47198fb311ba2e345c291c7162923768ff8ea513f2257c46e8b6f238e2c4a719c7e3263a10a48ff9399271238cc0f88a05129e368447194f316c53c2632085cf14fa4c3498e8485281e180c948868309b63d2c7268e910fc60d7c97a8e630e964a640f5939b03c607a40c883090efa10a428d82af025a0b6c5c38bd723fe4e2450288e31c8a3ce41fd8481036a55a457a44838032173c320930d10b2227471d931d01fe229c53e8d490dee1be44459295090a136c241807d0e964a64334c1e90ef5120e32085cf14fa4c3498e8485281e180c334868309862b94369835f09063b9c696839d28d23c245c68b851f6a48da784d469263a2fbc9c489ff140a27144718f0907de3e4c1748481238e2c0c0da8bd49f272c7c58d8aef161e06d430f90e89e13491c5b744838c82180c34184c3261a4c7453e835f1e1221040598f932ada386c2418bf5171a2d7c5bb84351ba5120e9c489ff138a253c24192f71cde2d2297bc8511d962eec59b8fc31635491e744875c9e134a5442290e10ef63d5c055851b045e28841d9448586be19042e785ff0c0a1a0c35780b50b9214c48c58f9d024a3c2207fc0190c8221644538e3b14fa173c7a891dd248e09742428083102214047ba86cf242e3dc411d884126ce01fc70d825702aa03fc29685fd016512162e7848525eb4bd426d80350076584a97ac5cf0bfe1abc97b85c909fe149a923d1dd0b9e3d4400c864110b21bdc37c888f11164a54336831502aa521c4f485fea4572d7cb008dd29ecb2c54aa38b309c9b48bc2a78f4b00c6393200ccd4900323d943a3880723ba491c37b86f924560ca49a694411ffe39443d35247900e1d1c778898b26e2391a915cf6523ba173c62088070e8e1bdc37c8a9908120ca430393a9014a53628eec5cf1882201c3a390b323d60c5412f8cd5243e5732875c6f70df231f2844c89b03363d2c3409079896e3dc27b2c019286d391e282877893172044ab5455b8e9214122a2c8a510b50a263fe8c5e845b4ce44ec8cd301d62cfa00cc5cf273600643a38807188242fc72b8cd50a963e6453c8dcf2b724a4444e8aed29c900662e7939b045a0e6c1c880190e7e42fc2ad85cc803308b42e7801921da0a242a286f70df24d344c580630d5e4764a0b93a110ae4efa4c5c4ef2466519490f4545a3ba4e943a48f6510890a2687685cf27360d0472b874924664e9435786f70df248e403e89fc80330e441cd839d0b9e4e6c6a495410a8a0a2442b8d89277e)))) (q (q (ReplayFast.packedGroup 6 0x1e3e40986f7907e1dea2dcc08500321bdc40980ab20ce0b4c04081290b7204fc7418c5f263a0b24234845b08663d2c09b93150f1e10143bf88410e963b2cab9879b17ea4c045ad483190a22dfa3cdcbd70f3647fca7d9303260228145798b2d11c64254215835f15211e6eb2e8ef32ada0d7c6e9930326022cb23c7c0811026419c234845b23b91bde05582af20d519b63cd90d28ccf2d9c5b68b6f1c6e2d9232ac7830f1d0db61b68c0684fb387c13e45b9802a1d243c085d5096e398a055c6f70df202ac90f827a8ab71cfc87042b18fee455213dc00d001e09ea055c019015647ac40786550e8e199cad4802911522274334866d10620ac460585b928ea156c2db85d70f4e38e43d794f7140a238c1e1861316fe2d445df8d8f16350f0e5c183c317b120c63a3880f23690ac60558655003219a43338029113a22a4ad491eb10623b2c1588b7f29e22d445df8b1b07de488a158c8310da602ac8f586550cce56a401488a90cda3b2cab8900107de19a43a3880f05620f0c34c8cdf13fe280c50289971346236c471860d1fc656546f9870d0e1e130c78785a10b4e492c0da84f70ab6183c04d8851005e242a1e1cb55163e10d41e18d8e906302ac32a8667005222748ff466d81561d1c40791b5003219540558667005222a45be95a9175e19a458c91eb16ce22745d983ef0e8e203c5a793d1150a0f0e1e1896a8cd31d1c68046678e8e1be437b84048cab02ac3a3880f236a37a2055c0ab20d622a489d442f893e129495f924d055a05ec217455b9026358c33640ab8dee02ac402906b2b52229416982c910b21dfc727851d1aa50ed634c940285f301cc5d842ed97761e1c58d40af9f6a2e12055d06b01560be45f540ab8032204c37c86f70e7e3ffc17684050ef64ad411c822f046a22748129333269a146c28c88450cda139c42f80ab015e02941d993e9025a05f436842f985f2006483581290df21bdc5de8b8717c2156c3338b71170e2cfc32a83b51645156e5f08bbd003204a45b886f70ab62c8c32a8b3f0ccf0bccae0465585d20fa40ff83751e7a3fd45f78433113a4ad22dccb6d0c262da2241cb3717762c6c79e8bc2876b56fcab99289076a10d44289516876b4a245aa8b2d076a32d444e8b5e876b3d0c95a8af30866435a17cc01917590bb600c881302521be437b873f05da3ffc20290eb269a4ad42ea89bf0ece506c44e88452bce589c72f42f387220c1496a42ed8e7e04fc11a90e1266613fc42a427381ca183a12fd471175d05c64408acd10f9055e2f18ba8803305c40ab80190dde22ac8b5401982ae36843fb82f90d664a4461e8019115a0bb200cc2f92522055c6d087f70d6630f4826947f04e605c4a6185cf0032120c03d93af06160344059819f1135006617c929102ae36843fb86b3187a4134a3f868305e609cc00c8171186e097c241807b00e6226c219819508d6399c604864301960ed2241cda1003205c40ab82f305f21fdc94886b3187a18842dc85490ca910263a386ce84bf055c3fb8c3704be53e494a42f98b9e3684614801905e609cc0ab87f7248e1882179c2731b420abe04080851de21d1c20242738032368413982af09050bb617c8834855f055c456817129861fdc2e782f308b60bb441d86b311724754291860284e700642418da102ae10242e7827302e236847bf82af09b62a6403e42af8b9e3dfc0b894b50cd909ce6d08157055e09cc204d2910cce3ef2157c019090509ce0ab81711b42530c3fb82af05da372c0ab8da10fee05c4a6182af05da30dc4d8842904e6136c37c81d310610bb661e806705da20d2157c157186e26c4214817104e6136c37c8da100320abc20481d300e62f043348831a10a212a334c17102ae136c204801929861fdc2e78c3d00ce4edc7d793c500fa180c42080a10cd24f4a204d2a11b96534403e42afa98620c417693b700ce01f46e581d3210909ce00c81571b4209cc94886671f7a120a139c019090609cc00c8da11b9e37a2139c0190906223c0ab8c37136210a437c81711b42530c3fb801919aa36bc61e8067276e09cc9e282af0e82086c2048de8a10b052c84c4daf9b4226c40ab87f70b9e181c9d480cf0a96358c03e4cd58b9e20c417693b72876019c03e80cf0c0d26c600c81571b4201cc4d84495802a12546d74c0997b62d0c5ba8bf917162c249c99209217128861188f748ceb4c8c340466988d219a21dac12f144201141da46698cea5122300cab3220e2aba204c2f11811055e20486ef02e232ec31d81570146444a0abcda108121bbc65d817121ee18042e786a7185228f40ab80190cd24c9c7784669801e46da0abc081101e055c03e874f24c11026334840893fb1e2c59246699b4227f43348a998dee1be4006880f02e2173c3a38c411532029466a86029d2f2f8c5ea8b0316424c9453a8b849b272db457a8d9316c5335628c877893fb27f4204cda10b9e1024778874718524c9c20249fd82e2368433484db10971d1c4038e971ac63352334cda10cd210243348da10b9e30a451e867b13fa5254a5a815710964dfca1a484b8032054c425908482af02048f5815693fb19a44fe81708cd300643348da10906203c3a38a98a4c3018c0308aa90fda152c9e4467588d24be2334cda10e8e201c74b86751b42201c3a385cf23aa31049d480a50a9619a403e46758cea) (q (ReplayFast.packedGroup 6 0x14ec1fa873f235e34d4094853f0f5e1da40f8820d170e47fc5ac9403167e198ea3689fe8a7f02ac1e085b902a211ec194853b1a6a2e1c00c83c11b9602ac144815108f616e4194853b07ea210c39f91af0a7e04a42a791ff10d227fc5028997129e238c331932916b2363c337c8511635198e39f8b6d16d22d2430684c31a9a30dc0f88095165d153e5d98b67169e2ebc58c83ef1b1e4824437453f8e7e08ac10389730ed207bc2ba82a10fd114ee39f86cf18ce156a23dc15101560f04144847b0a4f006439f82b926a20ca463490bf2a6111ee00c81510e7e16e418183f50baa175c99f43f58032372c0a88e910e7e02ac33c86811cc2589c0a3957d00cd0ca600c81291b1222a44c54303802231f20a8c3c1065234d46e58019025202ac0a88897112610cc235830310b60d7c3fe931d170e414c80293290fde0fd48ff94fb1402281472188e308f64254582447b9b422dba1fac85b06be2e1c8298db71d9636bc830430380320f04055815111261ff46e583290fde04a469a808307ea20fc2ea85d70cc60c0a1fac019078204a419480ab02a2225c69a8083112611ac2dc8e67112105461e083291a6a372c00c81290a762234293883f235e054411b8ec32272039407b8bef1d8e5114a7d41519b9600640a88ef517ae1a648ff415180320f040948dcb065234d4452931d170e149c2eb88430a7622343f7815101562eb41fa956d1d8e4ca4802854f11aa215c8c583a723fe3a944ff8a011406265c72188db0bc2130c29885a110461c54174961087eb00641e081291b96229498e8527065234d45c385d70a7622343f781510156195c29f81370a9e3bcc944835f26523ce45f78b7112d6276475283ef2aaa27fc4fc8dab00be253c4af8bd71cde10d41fa847a8a9f020c07e8e25034a018c0be8e948a4f14ec44681511b960f044528329003204a40558e191c42149c041854f0cde39347cd8f4a8cdf13fc3a48c1d2495153e97f92c909fe492a293c3c1114a02ac00c8dcb1c4238640a883291a6a020c09485271e9604dc5c3853fa63a2fbc5b8930116b1149e45284ff0a4e19349a5896b170e40147658f8517dd14ee1e0801902a222941948d350106372c09480ab1136422454c843308d620fc42185d50bae1deca98936326522e1c5d6853b2ada3b1c0238c3b23fe215c75289ff132e17842f184c3016a14c419e932d0b9114ee79c896b1d96120ca088b2c89075804428848282a3372c1e088a5065234d404180190a76054441f85d50bae198c3f78129060734fc2a7422da71a50120a8c53b111a0f0445283291a6a020c6e58019025216e40558e190cde08b4341867b215a02740a8422d8032372c0558e190fde0f041948d35010604a42dc8b870e1605447a586810cf61d2429f86d102fa069407b8651263a1df46968231045a2fba0a8c7e3033205440a38ce11d863784214807b09824bdc0338303184a3072385c3c1065234d43f780191b964c745c380ab0eee19d489c819906b60e741cd822d0e1519be29d8daf16b10d0e21a83610685153e98e934b13b2405a29dc329010602ac844883f0baa391a194c3290b7202ac68c9376865326c46e583c1003204a42dc80ab11522294446846d06521b3c94a883f144238647108c5c865300641e081290b7226c4454846d111a14ec41f85d50bae0ca4a2d807e8a7700641e081290b7226c4454846d111a22946e580ab1c32306c29d86830cf2242ca1493168a7700645d68019078216e46e580ab1c32306c4528e21025226c4454846d111a3dbc6da890b0a9e4dd42cf807f0a7619bc368818101660d4c3bf454f801a3d2c2a78e6292171f8c00c81290cf619e498a854f00fe14ec0a580671216502c214830292170064094890a86070c0c9a3454f801a4bdc2a74f6f80320f040948dcb114a302c7b785b90156386460d89b1115211b428286750b264dd498a8e630cf248bc0098e6124d20b947d7839d07363e4c581870b177655ec59e4faf86b21dd485f4f93873a0e6ca274f6f96e62dbc5bb8e7d16c926c62dc80ab1362226a6e5c3c101563a0c403889d112e372c23594369ccf333c70fc65110b1374e4288b4c9b970f040558e83100e227468c85b926ed36be4288fc49b433b645894d47817e38b265ac1531e9519b673095430c61199e3338b72878316e4055906b196a01cc5ed8ef1100e1d1c4498daf0a923ca4a878d630f5a2fcc558878109ee14045cf93130a921eb4135843316ea00645d88d471b4219b443a8b8b1c6e2d0c987897f07d204dc1e04dafa0d602ac2dc8cd51bd13686ad88be49ac715243a38c632a1e2ac43bd487983ce08ea336c80d1a8e152444d935311264dc49ba80831ac620fc3368c290d021ea443c931512c60cf26b1c549101a020ca8787ad217e29444b18a15942a4c3a66acef1100e1d1c2358328996b02ac83585b91de2201c3a3846711260ca42a494612a1e53aa61bc7671d223534a0d9627041a46bc33c4c1f8e962a42485c89b08d6288448591c726812b361828acc9813193c1188c071822319a603c231027d2b3607b90469533422441f8e4b235d27f60da8af8936320449bb490b8e9608ac9a848b990aa2fcc4fe8be290ab3dbc8908b26909719545f98be30f122e7232ac6551f262e7a3cdcb9f099e2f923c7cba9183e2f522dcc0ab20ce0b4c3c782af0b71) (ReplayFast.packedGroup 6 0x19a734c64d1cd24cd273dc22f05de099a73cc24f0ef939d62808e6f8b6a14aa733ce67270d39a63268c991bd1399e2738c0c9cc7389c3428bd09cc30eac0228f230a5e14b40e3856d0bbb49342ee80669c4b006437e88989c4355b44e74e1981e6372e0e08efc9b5f3b6c1188d6c9a6b036469a864109d2343c7ac820d1b1317442e989d29a6b34d4696963a9a6b36846d78b8f1a6a2c345d180d900c6184431e8bdf036a3b445b0938b07222cac19c8d89070200fc78591a517a63efc5fe8b790d121c3c4dc89c11222238c0889263212936266d08dcb0c7a2f7c5e28daf1a6a2c3442d8d89118d372ea4a80d900c63c347858857067136be1d18fad1b430c1476a4d89974618d406c873f1b121d9c3b484e3041a4b044e985d31daa1cfc6728c8100c20e4419c8175016603e463e81a9010a3af47ff4d8999022e3c0da870501b21ebc3ea8bfd1b121d94a4a8bd31f7e1a24428870f16c226dc1c8830519a639d419c4d8980c6353427192c1233e35261c895aa9a6b30fc0258d1381b20ea4322928b0269335617e82c505920f7261dc7671e5a20f42919020986f0ba43c987050e7e1d9c3d78da313c2236c7df8df49853107445a887e982722cc43f887d15d31afc7854aad90be298e1cd963a949f0e9cabf410d821a03945a38b79197a2e3c1f48b0d0e0a2ed4ada8d0312d63654ac48b8f06ee06d45fb904f090210cc174835b04622caa086cb4716f232f45c783e9161a0ddc0da8a4f176a3a4c35885cf11622fdc53190c9174618d42d78bc52b562ab43039201016a1b4c086909f0e252ab6271905d108a2a663a08bf094c732f45e28b4716f22e3c1f48b0d06ee06d430f92fb171e56ac5a38b7907d2293c5da85cf0d62298c87191d71d5e190491990ed217e42b49f34a63968e2de43828b8f07d256ac5278bb51d261ac42e790e323ae22c44418641155a211482e830f09c612c472f90ad0cf23b0456c8700949f2e3c5868d132b6929361838339234e03641558066942b07ac4208ae90f4e15ac3d649b187f60ba48f78478931711d418c9402912300645b546f986ee0fec347899a8ddf21345b446a983d2210c42093510ef6202c3cb90ad001d19d63a08eb50eda085410691d10ad2019a318d5110c61121600c8bf0878700647d54329976a54ec5f440ab8f362ec200cc485078602ac37788a71b120f0498d801906524dda242cd490785006600c83c30156229c6c486ef07820a24094931b149e470c8b7848501560f0c8e1801902521bbc45383c108da1aa437c88930fde362498d8a4f05124c7433a85d50bae21643238c131a7e2e1c4c593288ceb02ac00c83c302521bbc98d91c3114e0f048b788931b123d2c33a80170e921df411d8db71121262e89a8b228df30f0c055801902521b4698d8b708d5302ac1e186ef003204a498d8a4f17dd121642c873f1d22560432386810d524e3c2ea84ed28350f0e835807313161b445ba80ab101a47245fc86ef010a224c4578b8b0df22814471889b010611b44558bf308661d1c2428c072a1e2c9c9c7900707862d0a4c5c0ab20d61bbc29f8de8921705fca85486f8f923d4c41a470b842a1da237ccf4f19be1ebc3418f31107e30a2368c549101a02ac3778c65267a526c340947f29b916e600893448a9f203ca90453f9de211a466a45279c86168473b450b99a63a92241caf512822cba23dc21114990fd623188968787020c05586ef0e7e262c72c8305217e4cf4106942914290f06409889286531be474c4151900a53f2055c0ab0b720f040a8880707ea3ffc1e18cd506510f0e2808526865300641e081510e8e201c1fa877b0156224c4548dcb025216e4241823b03ce077c3d38d4d0f5e130c1948b7d16fe2e0c5c68b630c1a349c73c432987820fd400c8151100e3ffc09480ab1de24dc419485050e8e1dec2dc84830476077c6a684c303ce1e9c3d7889311520a246e5847b2ada3bd48ff850b27ee1a641e1450b9dea3b1c73d447b87820fd400c8151100e3ffc09480ab1de24dc419485050e8e1dec2dc84830476077c6a6851910be0d7c26181e70f4e3ad43d782bf1882473c3358893115211b40ca916f0512372c2148185016a47fc23d850b28124fdc9be83c306a2299459a450b8bce153a241c0190782054440383f51ffe04a40558ef126e20ca428285b9112622a423687470ef610cc6e59289045601ec9b591af1c723984a8b8ab10f4e1ebc8ff847b10a2298a23dc99713fe53dc76543f580320f0409485b9015605447788807112622a46e58289090a11b48b7937108661d1c23d877b0a164c6433d94ef0a86210c2eb822b03ce077c3d387af0fda0a2c03082ad280a04a432b93290a7e48ac1fa93f70906515a29fcb8d16c62d2c7b28b8487eb48ac1fa8ef306be14fc4ff8e688a7f253c76584831cdd14eeab28b668a173984ae48ab10f4d12163a38ef119aa11ac2a48f2929fe33e223dc019078202ac0a8880702523bc49b887470652391a1facf6b0909054600c83c11b96054405582891d221cfc09485b908f614fca9b8e87157242fc83a88110a760fd42358843235e3074761823727ea44e41aa86831cc2589ca6b876709862e1c285940313fe28144cb88e30bc24a9c91083fb27c5142e5d98bdd16ee2c2c2858b448a7f00646e5936300320f046e580ab0512054423d85b90652))) (q (q (ReplayFast.packedGroup 6 0x3d5c18588450bae229405880ad014e5784640828d1dba1ddc1e6832f067636661c88ed4879b0ea4ab683cd1f110cbe363873f03a60614197885f0ca21b3c11c8ed4851b22f4458873f0b9a3d5c18588450bae229405880ad014e57843a88c810632020c04085052ada366411d8d2d29be338428c84331ff21ebc146884d17862bf45bf8bb916362da41c0925a851b2ff45c78bdf17a60a34791cb0d16f20e041c14d99917a55b476388b11a5e1b1c4528fbf0e7e1dec63d882920861d9c26185191b32217c1978185034e3bd4786d0130e1d3b763bd935110020032768cfff0ffe156a75ec84f17bd3a4e30e81129cdf1cfc3b388010ffe3394af284af09ba1384008877d0096019c11d8d2d07220c14a698e6f01ee3a4a6c3cd871ffd3ac673a8bde9d3303dc0dd8e9381a604aa73ac84d177139be70b8e6989ba1942722c84d17bd37764288bb89b33216445e8d878fea2f5a639c77b106e0b1c11d4975a29a37741ef48b796aa2cb45798b4b21762d223d0c31327b90ede9de806686472c341b283410632253c4e28b2b07660edc0ff84751bee0c7c1918bb507ce02d47358bf70f0e2fc43d088b5091a2ff455087b116f23afc77684c31b1218123d0c78703fe3fa44ba8bfc8083381c6f9403d939e141c1948bb517d2265c6cc803d00822f7c45b81ff0f4122de4cb8be9176a141c1948d99007a01045ef89c518e635443d0cb2b0bca178405f8699161a56845fe4041807a141c18c88b7171e1cbc7ed91de807b3664283832917d227145fb8721007a2f7c6c387a117f900f64e28bb5130216bc28a8c73007a27140f881ff04022cac8988b610eae253c4cb8aeb14be1ebc3d88bfd0bc21a0c81c888311d20f9c4a080409b0f2ed45f888b300562e3c6c393051c89366628393569b0f2fa45da807317f6141c19483e707f60fa45fe8b791b0e1c845f88d990c4e2f7c4598a9d1ccf22043e98caa9b330f9c4cb89c50bca178418e86831b3241526c3c3e916f20fec5fe850706522ed44cb88b72c362f7c5e986271b0d22de45b8507176a2fa423a89c51c8a3a7459581ff1aa231ca722c94f2b6922de1fd83e917fa22dc5bc4e219e7e019a6c0c79305d2254446f8d809c3308540334dcb83be0b826d7c3151c890c9e27486412192182441f80b50ed607c41934d4583fe1e1c3d8914085c7253c6be8bb48177351417180bb11dd1a2e29685310b1a17246b3856f107e43220d8c68b036136168dd8bb09a5f389c5e88bdd0d0a2eca67ed615172e18bc5804a9d9166236643f887d082a32aa462d18719f913f61ce830517d613f43a38dae89fb23145fa86890ea22fac182839d0daa1c1427e8013002e1d3c46c91651fe2035c32283e7067621b4a9889f906aa3ac449488c70cb622342998a9c91b31d3c18286570c5113f63a888c517ea1a245f58305073a1b5454880b501ae03245d78f5d0c26178c4c98ca3125226dc32d8533109a2fdc4038d8509f923164628cf3113a236265cc0b5152131862728608918b23145f58305073a195c3a886450e8e211471a8a910192034c2ec8a41097a1e9440388d9909a2fda462cbeb060a16d63a38c1c8a5f217c11884cd02360c0227ed56d073a012cab68b9d0c361a2436a8ef70e1e27fc0d389971b8a13f47078bae89fb18443268645173a49cc5d744d9899e270c6519055093354d42f2448783421bf21d5c26704ca0bd410e42b58e7e348c327845718c1089e27f84dd0a5503fe0338cdd1db903ce1d5804501e616d473d88eb1cd2019c07f82fb197234bc1138079038204ac064852f09fe54c2113c5bf1cea1ffc2ba883681ff089c32185b51cd2019c0798cb3008a0eac73d864901fe0c2c0648e19001a399c77e85011cea09f42ba82b504ce1264203848709362ac427e87a9112a136227ec045075639ec07f80c91c3200340798cb31022202426ccf8b1c4112661d580ff01924ce215ac499067103fe2da8e6900ce0eac02288eb044e193415a80ff09fe46da15ac4d9236d03fe2da8e6900ce0eac02288eb1cf6089c32680f3236e13f407f8dca8247213420c40ff844e048c05a85b51cd2019c022852b0ae216843218649181a09f415a83ab1cf619343a484fd25ea3a542ea8f710efa1fbc07f8335049e1274253845d118903fe11386110c9a190c15a864901fe39a41d5804511d634bc46c833705b647441f3931d17d6208c4ed89d9132e334c08092e917650ad62da8e6900ce0eac02288eb1cf639bc74980c9056a13fc26c852a9d2b210442184c09d27107407983ab008a347c77e95070616070427e82b49cdf10742b785711105398606482b494a72ecc5e18bd10d0a294a6cfc0ff17e62ec45e78bf917ca2f043d891bb0daa34468418ef689fb136400884fd1cdd16d607983ab01a6071c77e452f8756011417b80670756011417d85bf1a2214ac26c8038844f089c29780f31e6a070402283ab0262035c2ad8e7b0022367a113c0f3008a0eac09880c91e6a0704297822709fe00ea297ce61008a140429785b500ce39a610782f51a5d089e1028227001d1bf637e80190e01398e2bb86c89cc30eac06981c71e45040673185e281e739a41d5804511d639ec0798e2f0a023984297852d01ae03249ea859109ba5814691810081e70eac02288eb1cd203cc0cf81c100f63c8c27f80d30a5e14b42b6924d2a02) (ReplayFast.packedGroup 6 0x45c7df82d30a8a030c08b8eb100ee51dc5da40778a8a29a46ca82d3022e4aac64080590072030c75888d52ada0c0c36f807691ab36542a282d3022e4aac640803914d23ac454a86df171e2de466f89ff132e235254ac2d310be030c3288d950a8a045c9558c81007229a475886d3178a2dfc5b48afd21360dac1c08b5116360c147e78c1d046213343a387492536393246acc8105a600e442f85451b2a030c08b8a691d621b4c30886df0bc602d44288b61060a4d3c7e788d506720aa4934867a94d3045c061854505a608260948fbe822f030c08b8ba5022e0b4c1048bb8946706d4786420999020b4c6ca80c3022e29a44cb89ff29e23204169803910be365408b8bc3132e27fc43683e70c220c1c19c8ca3136e10b406980c9177a28cc1044a6999020164169803910be36540618117178618445dd8a69060e04a42f08101099e02d45c983392ada0f9c704842c94d353c450188db00ee55b421645f9970a2c0cadd937a822f36542a29297022e55b402c80c30a8a00e41698c811c8a21345da832906063aac0948993132e2f4c49489ff0cb621a429987af27622fc2104d03f0fea352c5348cee822f15141698e45190215142fc85451daa00e42a28d9510be184494b81170e1e06d4ae94117860a0b4c42f80c30ca201643088545007226e44db899719a6337c4268bb516f2178c5f880b50e8e1fd456a8271269e30749cf40c38a8a3b540618545060a30743a39050818715141698eb119020164169803910be151493a8a7d022e3b541828fbf0c2208245dd8b7f163641ec5c9842d070200fc0da878d018508266408545041217e64268b8e84130164169803910be151493a8a7d022e3b547df8611109a0c145958d51161a2e8c1c081b5007e1c3c061c9b91222030ca9a8112822f217c93a854505a6016408b82090ffe200472380170022368454a8a910bf23cd476a4e47952a28cc53e8a950b9a416417042098b9e2a54104887327761732104c5cf002e1d247b8877b095e140ca4a82090dfa4854183938484132a54040823b060a3cd42fc8208822f016454a8a7d022e376683c88732bba391a439c74b1bc24ab403f9294822f15143fa9050807301646ec8391060a045c4398a950072378490a8f309e6b506498c8ce09e6337641c88d950a8a0b4c756884d1e473e9c5fe4ead97722f0c3448bb6807337641c88059022e21cc54a9275060a03ecb0683590ffe08dc01c85031ee121ce6ec8391022e49d453e80491b2a1514182868305a632041c28c1d099a587c0cf874725ce11bc9b28f8f00e9045e6ec83911b2a1514182868305a601646408d2f10e655b411c8117183a133479180a925cd08e641f85d5235e08dc17041179a5e04a418283911a5a502c08b835919c23ab411c819b08dd3ab66978129060a0e44341835919c208e4756867a90e70b4c6ec83911b2a34bc0948545060a1a0c02c8c8111aa3f3c7918f3105a61a0c6ec8391060a36546978129190223547e7867a81432a4405088729e630c141c88f831d5a44e467082372a7a00547bc4f23899a19ec33f8edd8b2a121a768c83f0baa175c2e6822b05c139bea2b8b5e9bb31a0c1698dd91daa47fc73790049d33317c0c984670b1e1bf2737c0191cdd3a1e3a484af233139be3448a109bb322c41b34a1196a621445db45bb975a1a145e543cd909e2de2197d4ed10d21ebc5eb87470fea009c3bd88790f4d01de6058bc317764f6c5d28b9300ee53c2181c329171e2de48538d2719bd0b4e45e8ce91b6e0c0c00b87491daa22f43fe877b04760b4c19785bb11310c0e45e8db7190221643238303079911b61f183dd033647b2181c50525a2021418143cd917a36dc6748a11079a3b543fe943904761dfa1e6c8bd19d232041e687fd18be22543bf86f505a611b2508c74b14221de26c3d05f1f1a4ee26b2cf61176d329e8fc85e518e72e842678be694231ff41e6c8bd051b33a476a4059851a3ffc3fe80591b32468a146c28d0e7e0164106876b061257846b280171902216428c92d10a0a0c0e3ff8192851b01648d18391194d016639f8059002a0a3445e83cd142234b41c88305183a31cc7ff813f20ea12bc28182390ca2012c3b383031d321f62639c28d117a01644148e6e9423329c14643cd851a229402c873f2bca1f5c27185d100ce1d9c7ac80d910ae181c8c38da106710a3602c873f190233a46db8859051a13fc28183cd0c7a4084197856d032510b657e8bb91bb22dfa1e6c73f19d210b41e6456d8ffa3b52216c0591b6e33a414684ff199e2164328873f04761ddc169832f0b76226476a40598e7e173418595e100b233a442c828d0ada1904323842c8adb4b44282832f04764d42216c73f0b9a0c2caf0805919d20a3442c8ccf0ca21474197823b079b28dc76a432f858e354a146c73f23063ffa02cc73f0b9a0c2caf095e5190222c445e88451eae029c056828d0fb2019c3b384e70ada0cbc63987ff1002141402c432f861634b41c8865106720f34a6f842c851b22f4458873f0b9a3d5c18588450bae34bc4528fbf015a029caf08c8100c60a347ff877d1b0e3b443f78801105208ec3b3839129be338474384ed067210ccab683e7065e22245078a1111b6238c3878edd24b22df40da8afa9dbb2c2c5948b8d21262dda197cbfd171e2f4c7918b2a851b22f4458873f0b9a)) (q (ReplayFast.packedGroup 6 0xb340f384d705ca036452042a189fa22c445a8a1700fe0c1c20988570c820cdc526804903c225943e88285059a099a13ac4fd045a01f469b88b1113a22d44598307082646cc1f1819b04ea0ce452690690fa215ac2e786791f061c04238945f0b323db47b895f284eb0c1c1f1819b0722215c2368ae10dee17fc30185750d9508b603e8d3709fa227445a83070826019403082a1149a46cc1f185c10722054c2e78471255a211203ec4fd1162227445a88b300fe0c1c2098875141a4a7c1168cb70d8a103c3618279053a09d40238337067a335403d839110ae17cc03e876f108a020c56884bb0b9214a45f08fbf2c0508b611681e1053a01ec505872d0e86283e9298766941701ec06e806705ca15cc7a244fd8826220450584fd0032283635880e29417104c43f88810aee279418380130e5a3acc033914b01464a1a396c06103020b9227ec41310fe22042bb89e5060e4a7c1508cb700ce08b40c081e105c901fe1838413075245fc19b83390252034c06485c1053a019c03f887f0aee220203fc89d09fa3b5203ec30702b253342388a1280f701fc03e807b0019170618384131c5d13f6458889d116a22cc183841307520ce406480d322fe04a419b83411416078414e95f300ce13f45e28bb517be2f4c5c78bf70d0a17044b28b2b09c230dcaea45c1a55e4a245f48ba30b5e331227ec30708260ea419c80d3066e45fc09480c914160a7403381e12be622cc44e8fbf09fa17044b28deb050a1d3452093490a821e943f7872d142610cc444472d8e5a2b340ac4a0b860e104c8d983e308c205622e0c30708260ea419c80c901a6170419b44fd8752104c18383370672032406984fd0b83577c1068cdd2be61d0c270876689fb22cc1d4841322fe04a444e8307066e0ce47df80d3016a13f42e086831a6e29045eb45c1977204a45e38a0b128a28344cb81570cba402409b92890b8113f620983a9116245fc0948a0f179a2efc27e8be2941f28344cb83a9082645fc09488b3060e0ce444e8fbf016a34f45078ba720ae2eda69ec30708260ea419c80d322fe04a43418d3714822f2c1d4841322fe0c1c20983a90672034c69e86830d0a34dc5208bac9a7b0c1c20983a9067202d4459884d0db22e94ab68c0b1726178c69e8df493eb27d46fa4a0f941e236c5058945141a265c183841307520ce406980b5066e22c4459865d026e0f8ca66896503c20a74142934900ce15cc2b78f650e1a3de43268e669ef3178c12f4f658c22302c733c0450a6138be96191b298df0c1c20983a725724ef419c8a4d01a203643e8914b02b202040cd828523652b4645a889d14bb28245c74a459f72584a504c84d16fd27d669e8e9a93cb0c1c209887f1102321466e87e102ee4e34106930a935f0b8425c877c935329a457e499b8f623bda4b3c1b50c6a1c52310c42310fd16e62ae85e088331f2c3a090c48023004446c427b8fa2546a119c6852069048e4218f6481c3003431040358e7e1df2008ca391ccd0036006801104f50036008800d001e08cc0e6803480771904735403588324ecc8978035007601e645e8cec80771bf401d8ceb26ed00ee0918a5c806b29740078011001a29140918e2f00f231ec8488a09007626a41bb80350022003c0068019114a4a0c5688967231a0fa44fa8a5d13361a0c933937680770e740e68f78806b38bc008800f00f2003431080e118de16e401a89a9285e3fc41ce95f306b6229445f830d08dd00d663785b9001a003c008861114ba00ec01a86230c3e26bc8a889e49ef30044007800d2be60c34b104c6f9ef2188463789af14ba188c4d4861b13ca3fbcad74f7998de26bc52e861b13ca1884453800f0022205c006823298df205c3108611001e0044006803b006a31bcb0988a7046531be67f862081c31884308800f0022003401a8e2f148a2974309861913ca26a47bc80e12c1a449c637884f08313de6310800f002200345228a5d0c3226a41ce91270c26279430a89af109e10647b7c8a7221d3d9622983de9ec33c9c35d82ad03e93d76030827924893bbe1d3807698db068407d901518d91ae635c8eee9ea72ed434c8bfc9e970c149354c7398e617822e2ce4f0b8a064a79acd271afd3cc636c8c929e1b3b0473140a1860a0e8c89c8cc7046e028274cc29b17a139363a08bca9c8f43947db4e458e7e3ffc704d1e50ef9365642091a526de1b2c1f194cd0f3a45226a5c0470a6133562b9833d271a17f436448619182191c4304c178ba2138c30391870ed9198600c8b5317022f345e587f72409160e567801915d5000e001809f0cc219742c1853895ab1b7c36a8b6100322d4a54ac869182e3afa197d14122f50c0e31e9112853701dc1d483a7072200e41698c8106060a6c5ef8b55065e3a041448a030c221b4c46d885108590a6e14d86d3051223522e2c5c500ca0bf246acd9900ed0a6e03b83911daa235400c8bb719020b4c01c80770752235454a8e810c221ff445283a71dee1ebc41a88330b421c344db894510da0f9c32d865d0a6604dc6f78ea5060e0f8c14d8cd4952b3a043088a0311b610b246ac07707520e4446a8a6990a22bca46ac07707223204ab8861f060601dc1d3839100720b4c64081b50e1e26dc6698cdf10a22d845a488a50ffa50e474c8894860701dc1c880c2822f018436640c3910a3b5203bc2d30a8a) (ReplayFast.packedGroup 6 0x1f8e3bd9351102906562178195268637a20cac19500aa4bbc69847778616347c0668a41098310bc83543b78bae175439142f796a61a145aa4195914610bc99a40998e8e03844df917880ab0e7c02a81950aea15ac2bb83b705ee026420e8337040a1c8c3a485d10982140c2e6c2931da910be45a8cca85ef01540ca85750aee0edc606839f05ee08ac102874b03de10bc3f187990ef510be17d8260876f03442e9860685ef0edc02a81950aea30342b5839f0e461d242e892f5149a035c19a804923420bda149c29307090ede02a839f06720cdc06882050e461d242e8884485ef31043f14195873e3eb492683b680ab0e7c42083090616173402a842f032a138c2ba87eb0bba035c1968a28832b10bc02a830b061221042e68843073e30343f182fb032a15ac2bb92f50c0e035c1969630832b10bc02a8c0d0fc60bec3f5830b061221042e68843073e49342ee806701ae0bdc02484ff25ea1de44df8829032910be02a830b061221042e68843073e30ac65e8777181a3b0421787e70bba0aac06b88ba885f210c420856b0aee4bd421748bb8fce0bd41348261009208bc27f92f50ef2577440a80190aa11dde1cf84e30aea3b043f385dd0556035c514442f908634c445d9488832b129c0ca842e80ab015419683091086036406b80d10e8e0e7c2e68a290eee019c17a8269009213fc97a8ad18f2e1de2514c57509b6019c0248cf68eef1d1c68088430ad6442426092f50eee012413240558e8e28a4680805524f206f2526c39f06724de48c385750c0d28a642185d30ba24f3c10285cc837b0e7c932938726f21fb43fa910880ab0e7c93287470f96290402a87d1196e347c19f9507149a210c1858a2912c6181c26d84af1ca21df4404824f1a1a06f40c2819b09392b364348bfc8cab1fd403187c7106e159432a4a27828e19fa510d2bf08a2128a50bc2310f11282e3478bd290372ec43478bce8fff20043ff80e08f131d1c895478395fa2c6c5c98ba52b3a2eea32ac74719dd0c464548c9485db2f0c7568afd166e2c6c6bf92092bb102be0548d230f0634fc83a86cf0622195423580f906ae33841cb839d112a02bc00c88a7113a17e442a881910360bb446e86890c3e1e2246ecb030f0e2bba40dcbd50f0e2c7a40ccbc90f0e2c723c4c6d50f1227fc5008a03129e390c46d870d0e1e206440d81b52aaa2c0c57783fb151921565f3878716511e264cd932b10d917e65e68bbf16822c1c5ec8bf50c3e1b540da86891c1902a63c188410e8e1d24439873f0caa1e242fc8d3f01523dd45df885510be1e2c46e485580322f34308864d0c8e19045838bd9175e1b54342885510ae0d2444a485580322f34912885b171222740da931d1a222fd22fcd129046228841cd885f266e0d6408d804881531e243c1874910e61cfc32a874b0e8e210400c8d3f1eea1404054845908c60d2453e8ef310be216c02386110c8e223c44e827d1a5e4c742cf85a10bf21e1c58f8b1b16522c6458e8ef71c0e3c1a2fccbd517ce3f7c2fc40a98032226c44a86d30de62274454878b0c22193442b864106ae34bc072953d01521c5c79c890f2a4e1e1c5ea85f917cd1e2e42f8f9d1f711e263c1874910e61cfc32a884101c24c447bb846b01f208c43ba889506ae34fc42b8f9d2c2519563c4865510aa08c45108f7701c11e265f98be30f161e2459280e104623dda3c4c78b0f122c945108b9c8f0702140408c0f08d246d437e873f112a229c505884917761e0c5df4a0b8de61bd40708a1714162fca50bc8ab02a1282e37986f501c2215411788130ef61d1c5f649ef915e44ea4f6d0ed0cf242b437e921b0aea33e246cc1df04751cae5c7801917011bde234846b14420382360cab10f59176633c90ad0e3a1c022e0d29129c915c607086f31b81105e46c8cdd0d82105c44045298f26237c4c18ddf1e421442199ca7d09d2320c8c585310e564324304883f0665015e3b4876704a217dc2b9805689fb1d043e5887d0ece15cc51344d78c5e133c6c6440f88d6038213ac8810d823aca131c31907d20c7c13195a3288d08b65c090f9163901fe9a988950b3a225a03ec08508e101ee03e807b09fa227445a88b300fe0c1c209822d04ea4b647ab4275976e2ee47df8ec7174a1a1421689b9132e178c05a827485430e4419c422d89fa22cc44e807d1f7e01ec03f830708262b444268bdf17a62c340da861f045a2ed434288510e1e2d844dc8391132e3142116c0d11a920ce203ec07b002a004c27e889d116a038c2e78a0d188e48e4a5a89ed208101ee27e88b100fe0c1c209807d1a6e08b4150840f06720374aaf8ec107c61e743cc828100f6211425c8f70881f13f4150822d025201f469b88b1113a22d403f830708260e9c1c8840f067a5014aaf806300c23b041f194cd1b2a1e641408f4c881f0c1c20982ab12ca08648d983e308da170400b81e50336018c76084710f5a02142a642a1854201f469b87e10f96104c183822d025201fcaaf930b002e176462b42a188260c1c27e889d04eb366419c422d80fa34dc27e8413045a33743ef80d9149a27bc42b87650c1108b6116807d1a6e13f44588307082609d4150840f09ae14a403387e701b20a04172452980fe15d42b894c918de352a26bc4fd1a6e22c426b87e70aea17fc41f85d105c1135e52087d101b249fa207c3070826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4092365d3510efa0b849a6963c8beb005c00995310ed1170e3fc87fb01c1036e3d78017002617ec3418bf10bea01940308f3f09de036c5f487b117ee4edc2e181c30de21cd22fac5f50f5e2fc434186cb17d21ec45fb93b7044a42b2365c5fb0bea195c3d78bf10e0a158400986830bb62bac52f84eb13a61b2c0af8cbb21161bc43dc93b717ed0dfe433868310ca3c8c3d78bdf0bea17ec05a8bf10e9e0dfc6ab817302fe03546a48b0d0642340c4b5807317f6211485a81e316c21da47208be9171e1ec47358bf686ff2fc42fa85fb06be363433f8d9501aa2c341bf885f17f536562a187af002617d42fd89d300ce2fa482687b10fea2fda6c6cbf10f5e004c2fa85fb02e6274c5f487b117ee4edc0ce87f5248d355e3d780130bea17ec4e98be90f622fdc9db90ad0a86019c3fa904c9a932de423989e89a7b22cc7f74d31992a3b5268fc8b51a211ade35b88589a233254b1d4cf9802636cc83a859b102933de88d886899df0e6c42d885f197f191c463407d810601f2637c30707c5315e41f87a70b2e1eaa2b5c7a70f5a15ac2a64c518b261eb2623c893112a3a7c0d180e0986f0fec92e4c2b90b2217c24684971dd90cc641f91a50662180c2b98604984b117c8f84ae985d21e1c122495b976a0fde32283f6847f2ed432283f70c8a34d45a38f5909d22d840be81810ea22e3c1fd83611afe27fc502894f12b6238c0498c3f1656012c0f9812d01ca38cc5bc8d87047e0d0a4e9c5ff20de13ac75a8e2113a52b861d78cac94eb020c042846e88572e3c17481b50c561c145e98fbf0e1e26dc4e0894511c6197453a83bd06f104363428bd281c7038c5da8ee71da9038e53185db085628c45ef8ae101c63bcc0864ae194623efc5708cbd171d10ae1d3885b08563ecc5da442b874e176c45a842a95c311d42ed885b1de622cc5ef842b27221a145e980e3021910ae03d963b041f01dcab6830519660e14118924f033e083c237921905ae10ac3bf4ad1984a1332363d13315d209d22bcc4331dc914be5ce8e9b17c5082609486c7041222742bc807b0d063efc2979391149b26fc7ec8fbf1cea21345268b7e937f213459b447187c60f740cd84708a5f04a43638209116215e44df830d1bd60ec429749bf82521b1c10488bb913a3b523bbc5692249082609486c70fd6585c802877702521a0c363807b0af208243f59617137e55cc45d868302521b1c03d957310a22b3659b8a4d99262bf24dfc1290d8e56843f5497389fa2fc245dcb2d19262bca3f5c8bb0fd646e45aa47eb91761ddc104857902521b1c03d86830fd63d0c8dc8af316962cb48b98b50917704a442d88590762194476988bb12e6225444b92b510221bf40ce89bf14530c4c4f9ce35253126fe363871b0e2e1d2427f88430efa3f3412b86c9257a17241138ec110fd25ce233846501c220447ba8d190b32163c15c8fff04ae355c29548bb900e396c33487470052068c367481b88ce119407047eb90b621641d886508eef46e477a462d93ba1c32104c6d30412224c44b82d708ce185e40880e08bbb16bc4b34579825215e436342f98c7a0be4301906f019e1c8a2e6d255247d130618284a78e7e35343b48575233d12762ea8cbe88e70a04a6743a18d12446c77b439f860202048ab43738ba61744391883f09d225ca16cc0e1046a17ac40582d885f3478497542ef8ed21d9c10a84eb00cd0a4ea1f80e084b70aac10c422f961a07064268afc837b210c7be41958e8e201c360862481e71d1c04288091b91037607981952572070406e815d8e8e15ac8928ad081bb03cc0ca92b903820e7c42f861119962304454874702ba015406e8575037a210c185872325ea19420dec7cd00ca4ae43a387af05ca307405a8f131a5e178c4cb89ff159a21a4a0a40dd81e6065495c8ccb118219a40ae8055073e06f406e83371d160aac3f640dd90be0c2c39180dd00c21fb47348c0c838f277441141c1999622a4334874702ba015407191af1c72211439180990a9642b42bb92ef037903ce0e080f3032b332c4548489070a3b52079c1c1249a15ac203918707ce0154079815d032a3ad41178e5f04b60a4c0e382ee84b71ebc17c825b26ba21ac4ff89970bca01cc055425b816a4d743d782f9109621ac4ff89c500e62f945cf905503e24f3a117c0f304b603cc149822f05df2e7c30a8bc085272ec430b8ba4845f03cc0e3c6170c5a2e4a0e0c39f038203240e3872306120dca0e3c2ef038212e40e3832d1881071e17785030526071c3a3877b05de12dc00b822f1b9a0c1c7cc42ef8e8e0bbc404877885df1d1c1d0877884b70be49ae807305dd072e22883dc83831d1c12d81c103961de4404880b01c1072e12d81c10396069c1cf815d032a3ad493295432a0e01540798473010a2024281859922121c8c6058f3305ca01cc6cf44738cd2038212dc39f02ba06542ee856b067e49943a3825b049e1dec9a883a1900e1732177cbf317ca206c73e8b9e84b70e7c24e950706721d1c1838305227a1eb40e3c8071da9065603180610836034c4f987ec82bb0e7c20e81950eee13043e88a410fa6071c06983a1067e541c9a1830706161c8c25388a310ea061412d849d2546066c239815d0a960b2a12dc2ef04b602640cc812a894f129c25082ef04b646a404c477790821d243a58e611a3d06561cf87770329) (q (ReplayFast.packedGroup 6 0x120c5b340f983d21f743e28259116230bc65b81e5105a03e444a8893062a216c24582c90dfa0bf410491b900fd03e645880f9023b46e476a40f984b207a43e287dd185e32dc0f2882d185a05dc34188b110b647ec46a835f0ff20bf416482c5058e28b441f88410e9221cc08e80f883cb22c442d81e507363b540f487c50fba096461788b105aa148e17887fd062b22540d1889285e3038437e880518bd0b567978c5483db2bdc58a959d16f507960f487c50fba461c61681771162216c16a81ed1fa232540f28859196e096461786830ca20bc4185c1510ffa23fc69d80e103462252178c35f01f30bc47ea403781f200da178ceb11fb20c2c178884d166e35ac57e430babda2d1a0f6c30d07be11841f191e706921ffc0f6877a85e32c545878b1315de554458c42d583ca22c442d885903d230b40be81770fba32dc52882590f8a30bc8c382d50766128c328856d107614743bc877f0e960d3216ac85910b6414c178884110860b547a883151c121c8c281856d1c9d0bc617880170e92211425c8e0885e30bc4185883f0e960474391430b908a38d470442d59082522c17882e10ef20b5415f41e59162216442d81e90fba32dc52882590f8a30bc8c38c2d0fb632041c8807b1b6e333c46a807f0ca207942a8884110860c2418587231d0e4bd20f2d38d0e5a079431444959f121942249cb2d16ae2a2458841e9892a22c443e887f0306216c42c849300ce3c2c52a92bd054a20f439395870c9a190428e8c3b0efa148c0f48845235e3d046d983b283d30d1c0f483168a47006485f8ed4892b22c443e887f030620fc42c849300ce3c2c95e82a5107a20d479687272b0e190491e851d187640fc3ff88011bc242bc24a44939162216c0c180652ab21afc361856f092658741048db7084d096645887d50a46216c43e887f03060a9424980670ae615bc3b782592c39148e3ea88b1107a216443e887f0e4e55640c1958700ce148c154876e9cc722a40734c13912e117407049bd914626f47538d8911290fb6695951318250fae21b843907d60fb2704ce090ef1398647085dc9ca347044ee8dc083571c3c0d5870c9c672204731887e98271bcc0704275a26609d48c38c1299772cdc7e486df00322d1a20cc419197538be0f489f29c4336dc02486511182386639f83a70426339413482a704263a8a507c8db2bfd1f0600b87450f8127f64fe8b7a89c3138403340f581ea51f450787229c234f34aee8a1c9c1b1cfc1098ce519ba21dca554e079c6a1bfa6f5c8b3182637ac2128cdc987721f4807887e8beb1cfc8218ff910b2443c28c8c3b0efa39e415185f5042d00d6128803499ab1d1410b4cab86120c2c3914c859956108c2128cdd190932ae4508dea93cb034c4f24c85995607d24f2c38f06711b2666a88828ceb006445086c8800f27943e59133190a001c0c186749bd721fc44087e11955033606687229b9b1f84385451f8de6147a6e4c6590bb9370e39f902510b60ecc8298e451886140c9a64dc18f2647da6cfc3a9233536262ce86fc9adf12bc7224d1b9c320cda2c8c22709fe17242c88ffe99771d043e58c8510fa060c782806693d727ac3a08129257a15348508597041229c43d349eb8e821eac9e68a71257a082485044198fa221f462d857308311bd600b84bd23a1147e37a80e085e314149688d1a84c316640d080e0835308c476d84cd033e35b40d492e70e961dfc07a826125a201246b7821d04c90986118877f25360384178961f04c2147cb20883693a70e644f5495b802e1d2c17047e5942e2fc23b1d20909010dfe3b1860681b72ff45ef8bd31e463bdc70391c0819f1f946c48ba316f21d442ed8859019e2cac06d87af20761f0c75a87cf17fa2fdc7ac83f31ba21e4c26189ff129e26041bf860323c22f7c46385af12b62c3431a904486ff02d406a955b0641036e067874106321d9c27580db17fa366435890e31b86428206dc7410ed207c40678b2b0fca2de42ed80db161a256c5c7837500be1a0c30180d50196274a06dcb7907e61d043b481f1019e2cac3f2837b063e017c4a7868313fe180c43580db00c238444e9423f917a23045fb8ce7171d036e3a087690ece0c6410b837f01b63662067c7e516f21d042ed8ec516c232ec3b3876909d6138c0f88211040e019c39180cf0c061a0c3628bfd00be08fc6cf4cbb9d8a2d843f28d8917462de43a887af20761f0c75a8bfd17ee0fcc6e889ff1406253c46d8cbb0d66180c05a80d50642367e1b28b0c9b1319048e94cbb94c6217c31e8bc517be3c8c7df8df28fcb1d046c48bc50fca081c3b585ed1d8a56aa3f2cb790b9e1d0418c8b2b0fca2ff41f98d990f5e32ec3b581f11b3e27fc4a7831f06be0dec42f86451619367e4358bfc99771f0c5fb87af1656173c6c484e90bda2e8c42c885f19761e4c4608b8f24261fbc2864d998e821d9c3b493cd14e2365650e85970f4d1f963a087cb2b2e1d9c9e68a71143a165c3f24c2b86322fa45318d490b9e36246c6844f20762ff2227c3191a92173c6c48d8d0f9a0a04421835f0e82355c1cb92bf18563bb40e585ed089e03843b588d926a1363614087410ece315c50e8ac49aaf2e3c1fd87af0f863ad45fb8c21140a238c77d84331dda05d4a104d498e8242cc5119025062a138c3914cbb902e216443288c70ff30e5c76a47359c66) (ReplayFast.packedGroup 6 0x2fe45f98bfb16ea2d0c5d88b27173e1a643c9862705650e2602087cb0f86003c79087cf1d6a1ebc3a08389088a101400685b7058e0b2c16c854b188511162a488090d824d421c4c101009600640dd807507122de45a38ed507e60e7407b8a351b210e2603a8c0b109a50245b48b3716362e4c3c982b38b5e387444390d8808301cc00c87cb0f86003c3d78041056601d20a3ceb5028e289c33d879727da3ffa159c7cb047a040c00c87c3001e3c8432b8eb502be1ebc3a094c713fe280c4cb894f11b60acc5538bf717f62de45ef8f53176a2ab470a92890c222f1485388c7174641b426184750b5e37cc3b5959b0e2a1b8436e81f11242249461c8c77123225741c48143088a4c0a159c00f1cea00647ec87af0f963c8400787c3298e280c46d89f912be280472189ff132e08f408186571d6a057c3a086ed17e62a7c5718b7505662e7ca0f8045109e2d741cc816f1a021cf4a8283008893340439e42b38d32189c2d78df520da1c5437286e30de21fc422488230566529a378cc191872246c21d814326a91bb634c87af0f963c8400787c3298e040494486ed109a2e4a376c7cf1da2280c46d80191e421d046fa86d3295e145c170404196822d145a18b3b166a4a2493b8699166e32ec0208b32873f4d441cf45238a462d92338c6ff0e4517060a58722844b033419c40a58b9e152c27185c0801f006499a87cf271e3c8475a87cb0e82003c00a85d7029619ec9f586f11c7231f4422910f014a230439284290309003e3e7938f0e82003c3918a3d0a9651742db82ca801f003c3e7938f1e423ad43a081470d52211433b8f3f1012473c9a8400f8f9e4e3c75a8741044a19c433e85490f2e37643bd8fff1e72191c0ef800f1a9a06fc39946718de21bb43388f3f801a17ac16542258f9e4e3c33f93eb044a1e5c0708f39846a04fa799c0cf168d3c867968f2102513cb600c93349e433ad40a687cf0b9e4a4433f854b1df736bc511473d81c22024367449f8aee128424f817d054e019a39bc7050daa3bec94e46f38e8e29e40ca45c78e6e1cf437985c69e27035435986029e1b22d47548bea9e0b17443618cb70fa64ed413b8c570a993bee00c8bcc9da7035c9c14ec1a1da2bb451287a49cdb0ebc7364ebd86d23af2759cdc3082a28e465b887c9b8722043628eb298cb191450686b121c6035467d410182023a8a149c747100e00a498d8e5b0ada0c5423282930dfa1654632452f9fa2142642c8e150e7e414c3228ccf1b86402c3654101a6523f440809329073a2744186846321e5040600c8bcd113a2fd44538bd90d122efc36a88a917122dcc76086110c9a215c3228b9d175e337c4ff8a03132e268c46d85e1020214bc3878509016a069c994860f1812039424a4ec190be0e749944ebd83fe384a660ccc1063d384e7098d7e9d473d8c5fb4e8d918e216a745c1a308093a1e3448d2987f635fc6948a8c9cf307c48984e6981ae463a733c3ad118d393e83f875e892335a424883848757256c1d5421d873608723aec75d15e62cb41bb8b4a95ab2d5456a8b509bc3217c1cd8ed4843b44c46b482a30439375e3238c7890771dec129883a9b232ed45ef8bc514ca2ff26bbc73f2bf534ee45993049a632e3c5ef8b2b1ffa2e8a2b7c56f1de5349e00c8cf3916a34c22e5c5cb1f22020c6de4c9f80323b5219ac17f05520cd42134a0d803241421a5c019141a04a46eb88810c8a4af41a58d908fc34adc65b87e122ed105e4598416985f2fdc5fe8ba317d2189c73e4a958f26133c54a4c2d97b221644528ebc95b3308c6a289fe952b1ec454a4a899c4e495a45bcd27205d08ce5ef8bb517a608cc58648b196ce2bd45b28b132b3a2dba439c96b219d20f6421883f183920b64168af7254a2bc2416c82d06f60ddc58a482d96620e045874805a172401c57748019e1a05c23fcc80d101e03823eec3b310b504360868bb48fb71d043e587672b2e56349af807b21851d76aba956716611cb64cb8bad17ae2c145e5915b167d1c9e5b58b6715ea456c59743b5971a2df41da8b828d7f1d1c16790a9013a0b2a2b6c7470052201c72d81a30dfa01fc56c85991b69148e57a863516d9135e26b8aee884321fc7578c3a86cf192c679430b8176306216acfc31a0e42ea12cc783166d00265978b6716de2c4c0048b6483d30e5ca1b40f9916207a461680f922ea0d9c440842110b20b5412c910f0c9a0c2c4428fd9109a2cdc5b48bb915fa55445bf430b8a4622c407c836710b607a461688810842216412c864d07661f743e28bf102a20bf418542c583fe08ca12cc2d51162216442d852303d230b407c888108420d9c8ba87c50ada0964325839d058a2fc212cc25911620ecc32891df004b46ac0128151081d15b6458885b110a15b42b7c39d1da915b645880f906ce148c0f487c504b2514416ac1e90f8a4cec29188b101f20d9c42d81e9185a220421088590c8a0ecc31e864106be3a343ee87af04b215b416a8be88adb15b416a8b2a8adb0d9c2b682d5168d15b644083e722ea07fc2b7831f0ada25445bd8c450f1a1d622b7cb7905ab054417e82d50ffa17122b6c1ff11020f9c18f8c9f03fe1d746bb84c31746181c0a887fd11fe20fc0e785c48aa3253c54440b381661c8a291c1e9116246e43e29436890722dc5b04025804a147c91342c5916201fc29141e59692))) (q (q (ReplayFast.packedGroup 6 0xd9c500896f070200fc1748a2f157629dc49d8937130a276c82285110b4a16ac27b8fff1c8a1fbc1c8830519d20ce445988a707ce371c5bb8b7908f21ee4220416d80122db41698b7316c618545898d9f15ea0d9c4898381007e177c08780ed169205b46744367870200fc39f88df0a52404467340e996d22d8c5b680e902db229c7ab40e996de133c5b6800905a62dcc58982e916d218541b38af5007e0e0407480e501da2d241c8830518f6088411b824b1522443449a40e9801203a45b48615099e2db41b38af5007e0e0405b82d316e6187405a816d0cce34746734667957629dc0f8801b095232ac9088eca81d31a0c350868d16ee2dac8998a0c816f03a405b861d8bca1874087400996da2da47be864b15ea3dcc5b286150bb63de45bb88b310b600241cd8eca801322cc33380089efb445c5bb8f798d1e2dac00c8f569eef23048874f738c8e445c5bb8f6d8d1e3dae5b58f65803229b279acf35229d000e31386851bea26e44db899719a625140014f57909a2de266ac1f12c49172627485890b9234943b7806519a93d363a180d09e8722948dc4f418bba2d92462cdc3118a44ca79fcb63222a2dc2754c8b51d513ce60158b709e433a24b1249798c2219344bc4ae18c9a2b82536c6ef16f125263228c1b0762283463286b12992438ca0b8335084e0a94acb8269008a43b2333c41916e10c5e5b28b2f16ee30844ff807316ea280c46d898107f61c143a88317132a2dcc2d7878512921fbc3bc8d2309ee2d24333884f187e2de457a801914da259a4cacb6513fe01cc5ba89970e0a3c845b58689132a3a6c2918c3f16cd3c8600c8a0d16f2285c7c3499593fe01cc5ba8a0311b6265c3448e9b16ce30fc4bccaf5036a1c3c448c6d516d10c5e5b289ff00e62dd450288e31406236c4cb8b77165e0fec23a87050ea21d1c3a58a0d16d61a2474d8b67187e2bd42918049036a0ddc79d85dd043a1c3c18b84331b0e229490e47b58e8e2dc22e5c89116f10b9e3138785099e1ed4173899513b2368a2d9d4bf2a9a018c2a185ca82d732ac19e4003945e1a142f1886d02d61784434855f15760a5c4768d711232196c256800280e313544bc85b28007197432d8003028201c429c4ea99d522dc2789d2c7041a0562787c237006d3c1615a8eea9d63133c8ac4e93914215c46e78e858a3e225a733c7490e964f52729ceb505dd015602a8ce49c7348b437e4e2b913a22526f7c2371bb305644224da99d26178a6c8cbdd0b5e2fd234ec61b0d39083e773820e84c711d41314099802e02626b1c7f51ac51fee3fd909c93630dd44d84cff995654f217cc15905f11bce40386f281bb3bbc06e4c3786ee30da67ec01915591026403840899df33fc5ff471b829e1c6a60dc5cf1e251c8e3918f0493cb0c144f245d58baa306a626c5cf1f9d30967158dae946b0c34612495d900e37ba492d5b714191c8ea9683b68ba74b2431b41598ba20562068c0d10e4505260a48722829f053c39140cb81961c8a064c0c90e4505560aa8722816302c439140a7814e1c8a0acc5d30e45028e0518722815b02b4391409b81361c8a00ac01502b1004e009815881f7004c07d491b87023a1245bd25523f9221e5838af715de401c57a47978d0a564a2a7c08501021bf42a74733915e0fb66e783ec8e4b2f4c5b08bb5171e1a3c1b08e128e032cdc5db8afd017e173237fcbd117ba1b545e145d982021762378c6d50b5e470438986890d511b866158f32889f040458340cf814a2f4c3e58bfd0f5e1b8453e8641089e033a370cbfd176a1a3c55c8abd07a1198eb0a8cfd175103ae59c8bd116a62e0433180ea8d7b22a46d48893112e203422e800c8d532f745c681b5161519c64548c8a8bf336946e38b7a8bb317e45c440fd989a03f22ebc0d50c8a04b22b8cdcf08d615c217cc6bd05f1111621a838287873dac57b8b1506de2d2a18bcbf517b22dcc5838b8927b20e0c5e6428d9e1e2d920a3cf571ef61c8a052c3170082003c79080190f9e3ad43e18741014a52a4222828d01ba0e8c665885f234646bc3918de70a96507c0a385d90ca2012c7b98701032e0604095428d80820c5c00c87cb0f86003c463828c862f01043a083c3060a379c2eb85d50e46083411b81ef0f3204fa0a5cf5317bd02963a085cf014a3d5c33841478baa52ba020c6e10e8201042e787cf1e4202942909291001e006475a90c9108a111435483170296528c0a387008dc31d0402085cf0f9e3c8405283c30a4342fc85a872280831f2c0078f2100e601042908bf916ea2f6c5a18bb116121a64abd8bc08a4300643e580750f5e1f2c790800f0082148437093f716ce2cbc57a88b710d11b863d78f210f96003c02085210de21b844ff46f19ba249dc59a46e18f5e006479080410dc21b944268afd0f5e006479080410dc21b944268b37132e006400787cb0f5e3c8402085211fb21bb634c902e8dcb2de45da8b0d16562d1c1bd8e528dc31f2c00780190f86010437186e10ca11b8e42f8e6710b11b8600c87c30f961d043e78f21088a19a4006941f1daa08c4a828cee8a432db459d8bdd16022ea46e883f3017e27fc1a8894f06be0dec1b2962b10be2c7c5aa81f10c9e44c42908650808300643e587c3001e1b740208eb08dbb00647968389a0a60ace86a88c68083010403980190f961f0c79087af0712) (ReplayFast.packedGroup 6 0x29470786310ed1089655c8dcd060a0e447a580ff2346011c03184250b22089224dc8b30d8d110e60e816d2af20c3c182804904390b761d6885e848326dc39f8a5a83cb296c4db8240821707947b68b6318f23a040858b7915ea213c0f28e311691079616e80bb03ca00243268af50c8e2db45b3810b16c63204597902f133a255489795ef1e422d2216ec0bb03ca00243268af50c8e2db45b3810b16c63204597902f132e27fc45f80f916ee17d43d794c683cb02ec5b281e50c962da416e8b6f073e14bc4528f56873f22fc35b42dd96da03e45bb80bb16ce133c306899713fe0b7418bc3af18fd0b7607c8b7700120a6ca0141e581f22ddc05d8b6700122bd402482dd05a62cbc5b4914f133a255418b88b10e5e2d8c9ef8c371cf2079218bc2dd05a62cbc0048af501762d9c5b4914f132e27fc4ce895501f22ddc7b68b6327be30dc438830b83e219ca16ecaf516ca18440858b63061627fc05d8b6719022cbc05f88bf01f22ddca6387af062e26644ce8c4512aa0b745b78b710fea46f48198b1285bb320459780bb16ce1cfc89782dd0ed10c5e05d8b67001217a472a84c31ff22dba185c0bb16ce320459780bf0012265c4a785e91caa130c5b7912f1a9a0b7666a8b4882172db407c8b7701762d9c14d926f165d02ee0048a2f157629dc24d8b2f11d62bd44e38b6306ee0e7c589810b01f22ddc9ef807916da06d44c589ff1406281448888db11c6364c79d82dd0616184432087150e1e2d942d480bb031d0c2e4e38b63073e2c4c4758af509362cbc1bb810b00f22db407c8b7727be00244c58a0511c6364c16e8f3b1406236c4ff8911036a011c18b8a2f157629dc7408b790886172c5b2852312ce41f42d4830a8b972164274908d105e14c2085c31711d62bd424d8b2f138e2d8c1bb80090b962db4a418b771afe4f7c4ff894f021613a4193932f23c1042e1cf8b13138e2d8c5b982e9062e172c5b6948311d62bd424d8b2f06ee2ddc9ef80091afe2814471848113fe253c5008b6506ce042c19045cb96e623ac1cf804716260c5c4e38b6315ea126c00487051ee62d9429183cd8bba0d9c4dd439f862e1cfc4e388eb079a03e45b4885116923b9c1188c07073601241cf43cd938e2d8c4758af509362cbc0048b7727be0f345b681b51316280c50288db11c63cec4ca8b731a3a18443878b690dbe1b542e54d1d9d8a3a046c3499596ee00244e38b6309362cbc1e68b6d1316280c46d83170e7e23ac57a8f3f0bba2d941b99072862f347418b83cd8c7a3334762954a862f271c24d83cd16ee34745978b6300122db44c583171dce3b2a18bcb7716de0c5c4ca8e5c879b34744758b6910a22d24773839b0092347424d885b113a0f345a4821d107a42d45b84d1d9a3a3b2a707c7470a41347624d8e8911d62c4c5978b6f15ea271c5b183771a3a383c4aa8f2516ee4f7c18f4e0f846e056424d89c7140a270479c80f916e63cfc5b88747108a0d1c707885c9a3b347450289c11e72520c07c8b73138e2d8c4758af500122db42ee8ea89e7f271c5b188eb15ea002431e86411e822db279cc9c716c6126c597800913162dda68ec49b165e271c5b18f251a3a3cfc5b94f25927a23ac57a89c716c603e45b98ce71d532d94641889d14d9271e7548f391eda2dcc7928cd116da1cfc4758af50936002458980471ee62d944e38ecb0a4600fc2d7831116f22da43658241046e26e48128981098614527b9c64109d214b429885010b91334631e8cd09e4b3c945b98f6da25e3b2a79fc78916e13c967928f39a25229b2792cb6f16261e1c24d8b2f16ee1ec40048e7fa8c621a2475c6451c6223aa707cb2f16de2dcc5b48b1316c6347444e8f569a3b2b645bb48eb987e2c4c24d8b2f00122d241b188eb21aa2d8c68e8b771d7a36c49ef8b6f1a1f02d466081f11a1d34764758c83169222741e648eb969223ac1e483cc91d72d9461f8b1309362cbc5a483630c8a00245b188eb16da34745bb8ebd27be213c6608d7f16de2de40f88a010e7e3a043b48e4316e6271c73f4d1d987e3e1c5bc889d05262dc2475cb490c8a213c6668b78893723ac76541d1872229f41828c3f0c8a3fc406b8ed322ca012c09882a91a26383c07b806709360744459932c91d723ac3228d2c91d70c14333815918822dc23e0c391060a0d5463d819f212d199e1c88305046e199a346c305273621143a480d08ccf0d5463d8529833e03ea004cb6900122d9c294863d199a3d5a2efcf7f01a114a62ef8b4916da14a45b980f916ee1a245b580190799177e2948b7300122d9c3da868316da03e45bb868916d6173c2208b708a5329b45b6800916ce1a0c00c8b6b0d122ddc44e887d0f5e2da436a8c8316ca14a43228af51e7e186c2d781b50e2621444dd8b491c8616948dc8b128b4b1e4c73b452996da00645b586891bb62dda220c521147a152c0e790ad0df9085e0ef8216801300243428f6a82db174c2da40e98c6e16d2004cb6d001203a43238d2d199a552a074cb6d01d23db479c8b7681d32db4004868301d232841d38db70c961c74459804916ee23ac3478b6b141a0edc3a38a3d19562112074cb6516d218542ed8b6316da00241698b731626271c17480e90e7e367c3e08af5007e0e041b3899902da179405a844119ce092c0f8822118d23c943b5444185a62dcc5898d9f15ea)) (q (ReplayFast.packedGroup 6 0x365c0018c8319de414c57a40af964602bcae0427d9e8204fa12ec08501021bf412e40af88ea01fc4328241267602bc00c88c719062164674864d2b0902be03f847510ca090499d80af1f7e3e9c4638c8310b233a43269390815f01fc5f5847510ca09043f78ab9008e0ae4231846908d603840b485011eea02bc98e834914fa216ca7d827d111e2804293859e857309043f78ab9008e01fc44a889b057220fc420873f0e9613cc733848728161e2c3088641010a01fc33287171d9513ce420835d1fee1dd442b8a4485732ae43f787790ef646d436784ff04c208dc31b8ce110f6211400181591d8e2bd203fc7ef00fe414479c8bee84af2f7455c8b0b0c3e1bfc5d98d2f14a645cc4dc89c1168a265c47185e3016a0a841f3901916521bdc1c2407f8fde09045f78f4f20a23a0c6ed8e2b113a19040d1885b0dfa02142cc81cf1eea0ae42c7874b047644a412b807f0a561fac8af84f29e9f09043f7873f1ffe14047a58ed49e9b55b45a34f4b9d063a2c7154f418c824c34274815903be353279fcb9317862e9473e8bba84832ef412095c091cb2e4c57e88e516fd366e4288b52848341443f78f391b36414400c8beb04822f5a6ddcec51a4608c479886511082046c6dd42419a5e302c5cd8bad17962fbc5de8e7d048247026cdcb9b17ae07a482889671e7e366c5824f3f83d22e1a79cce831c56227423481a310b603841a485990efd366e3f7896700923cc45918beb0c6a16bc3f782e9007e0e0479c8e85107e24544f089710b4a43c498e84331c5524561c0803f0f2606d431a85af122a261446d8113208a177405a8d9a9d0b1e4c74287789e731e4c39f8fff1d0b1dec27b82211d093cc68988d2304620e6c6b4884106aa0a8c90c4f25915257ac9124ea98e7e33920f4c1e91d513c862cc8e829d972bd40014ea9a6763aa2764cdaf19513aa69128bf09d1302fc8c94e858a26321c6ef4e79918e2162734cf8f1afd39760728137016509061208be08eb7230442d44999386328c24c875a9cab156c5f84d938c6a1b5485b90289a6f2e043448b8c9a270ea43228d131cd11a36346940a9a3b16543d6401191660042671c0b507ce0a8266ac7f50f4d1f8e1cd883d2736216c11888c71cf6124410e873f08821f8a65cc8430bfd234600c8ea28fc342944ba433f8676085467186050672138c655433b86761f8419f481d903a209c14882b711a11cae36a86df0e55000606280012b1d32a690a8128990316dc7cb8836982f40943b5876703be20a43bd4b779b5e3792150c30505411f864208c1719551b2665b84230d911f7e3a28f4c8d931b1465b8cdd042a1b2419e88411956138c3b646c9996e08543628cdd0bfa1f7a1bfc7e1060e0dfc65b86b110ea0854364833d0fbf1db4a948f4c86ff0c1c7898d3719ba1f7c06c936f06fe21125b9cb11169a37045a54b71968e2dae5fe8b8f17d22dac5fb4b6d96da2fda5b7cbfd17d20ca45e9868f246d2db65fe8b8f17d22d849148b2a82e705cc05d4b6b95b22caa5b4c17f07c12d9e3d88f4e96cb225444984650a3d2d8e44994fd0a3d29869588315260d229e4228a91037a029c97191b086130c244f9455b94c2229c2ad846908d6147c68c80e08ab74c6ca1b42518e7e1ff451b8fff04a24d346a644198702407a003c00708310dbe8ce8af106de2cb211ac6cb16260214040823518fa156c597c4af20492c4e80686ca95eb2f2c5d68b05167e2c8c536c37b231929864538a2fa56a3a124e3cf630006221403a8fd3137e1ec46e8884d13fe298458d4995a272369c14f8ab093171d1c1868e57004e05645628281285252640708c011d8525e65ac89678c8a38c2488cb99162e2dec4ab8b3291d70e3c8b148b1a47621b2397c8610e5d2266ace8b229123191442c46d180e61b445f647ff8a3e224a3dac2310efd1c9e3ff80870efd1bbe1d792248da33da45de87af10a22d647cf81cd914a4efc3fe828919ae20cc235858f039917a61c8807688af0e5c61a445588aa115c0704225860a52da0ccc51f1131039e45687fd01cd02ee05d8199002502ee9fc8199002900263c4886f1561000e0018ec91692042c00482250bd22ddc72e88691406236c7b28b6b01762db453686d10622217c4bc8b62817702ec2f48b77001208940858e5d10d227fc4a78ec91692000c55c8af516ce191c88788c11d8a34b45b18b2f1d1230da2f4c00314623dac5b686d10f6a17a2368c0bb16ce3b245a4800315722bd432b822506be0e441cd8b2f1d121c9c05f8ca88bd32db432b8ec91692000c55c8af510b632f444e8b631f7e08947648b4901762d9c00481030c5606d4649870f165e26e418283910cce265c60e8cb90bc508960018ec91692042c05d8b6700121cfc55c8af50da217a444e88b3116a2de45b6822516c62cbc7b28f3116d517a636880031d922d2455c8af5192a13f45b48b63141a17a45b546d180061bbc5bc8f6f00063b245a486ef16f20c445b1801916d62ddc55c8af501762d9c5b6862b0da234b4597882f817e2a22368c0031d922d243778b7906222d8c00c8b6b16ee1cfc05d8b67001225e45b4867394b626da001ca6d0da200645b58b6502162dcc05d8b6716da19cc5bb8891000519ce7648b49113a2dc42fac02908b215b22f4cec9169202ec5b3800919d2443c5978b6d0daa45ca2d4c2390a47) (ReplayFast.packedGroup 6 0x2fa41948cc51d562f4c4cc899d0252390c4c18955000634c46e08e371f861ebc3f784f7168e1e9c6da90a92a3a0c144b2899515224e5406444ed90ca3a32254c0b701f22ff40a585e9168e0fec25489ff10d912a65a38ba3016e265c01e90a70e7e0cfe2618323a0461b2a181c0d7067d0be63e68eb5249a03349ce423f800607261f98e2c838b0ba43c98bdf0c6a2ff40a58e610f620f345f441afa3fa338c8fc412d816a0a82076ce23168d033e0da8381022102de0968bf700f204b45fb88bd10b22cac0678ba30c962c3401f8bc50c222ed40968bf701f22ff45758a5f154e23545a391df017e0dec39f86cb0392408c4ce8997098623f44aa89ff016e18740768b61225e08dc5c78c4307f606bc61b84a903e241c482186a10f5e21c2096c0cf17462cac5f881c517d21d041538bfd064623045c7812d0c2218f432588570e3a1ca45da8b0d06ce26640e4823f09661d9c261935f0bc21a3c5e983b70cf107265e28b470d9645642619022825b0c8c4608b8f17e207145f482a717fa1d040678ba316561e4c096801703922d1c17c83030f5e1f3427690231986484a181c2f9025a2fc40e28be9019e0c0c562935f1ff10c0e17c8bf1038a2fa43a080cf2add0be65f881c503922d1c5f486e110bd07260968bf1038a2fa43a0823f0be104b60e4812c847f0c8c4608b8f17e207145f482a717fa033c5d18b2b0f5e3ad40078d9f1a6a2f4c5868bb50c5e1a3c1b39234825b2cac19188c1171e0ba45f881c517d20a9c5fe8741019e2e8c3c98b4707f604b43d78eb50f9e0be462190251dc612bc3f78f70825b0c8c4608b8f16562d1c1ba82e917e207145f482a717fa1d0411f86e5116e04b44858bd302522544181412d97e207145f48741054e0c8c59588c1171e0ba45a38375047e22dc0678bfd07f6012c921812c92a304a4353943b019504b61fd837505d226c46bf8433140a238c24081a7026a04b41ce8a3f13221da245bcbfd11822e3c5a383fb116e1da2485c6830d1e2ed40ac84e30196180a45bc1f11fea55e46c346e5838a3fe45f4423f97e207145f482a717fa0c8c4608b8f168e0fec59583750e82033c5d18b0d0dca1db40f8823f1af624d2372cb0d17e207145f482a717fa0c8c4608b8f168e0fec0678ba30dca1cec0ac88a789c63bea39dcbb5025202fc31788b717a51b962618bf1038a2fa41538bfd064623045c78b4707f62cac1ba86e5176a454c5e246e597e207147998be8864733b4191446d9cae0c347bd81590502165c62b8af48647033c19181c517d234445c78ed5178a2e8c5da8b0d0c5e2fc43a08b2b19d21b2c1b38b4720462664261915886473fbc76a42a79166001a0e2cbf1019e2e8c59581c517fa22cc008802b04ea000c5c78b4703fe3f0c4a888df19ce2c3469e8ed4838b1ec43a88bf1038a0a9c3a383230dca3b54228c391060a199c4534323902e1d4443280cf17462cac3c987b1038a0a9c5f887470652000c7ed8b8f16d62db41f79135168e393c3f781f11b4e242c9c142a78c7a0714001881710ca1d441538b6b16da34b45a342a78c7a07140018b2b1a0a447c83b8b47233a3cf20e2c0cf102e2e8c3d88bf1054e1d1c5e284510646202c0e2432397e221943a8954106460c1c61581471ef6018c03082810fda165a191c63d10ca1d445f88b4716d6230488f907710ba2d8419189ff10d621a41f386830c1217fc852847302b107160678ba317e21d1c40480e1178a0714228cbb50252282c7d041c58fde0a9c40b8bf1019e2e8c59587930f6218f40e28b47060e34140a38b8f05020ba477483e708be11b20e2c63d10ca1d445f880cf16d6230488f907708a2071442e8b610e760c8c0ce89ff284221a40ac92dc854f033c5d18b2b0f2621943a882a7176a04a45b742a7902e2fc406788650ea231741538bf10502056406787471d82395c404823b269a1df2153c0cf17e21d4462e90ed1dfe1d1c40487ab01c228942ba87ed054e174471e8b4716d623040e28a2098bb1d4413f880b1dfd30ae18381471a66146c5f5c19b00250cc6183874f0662034419e451b860e051c1408a4908e5033e323851b019e216228dcdd70c8e445c28d8ed5223e2daa28dc6470a35033e32380cf0a372d1c0e4cd2d1da9033e4608b8f17e21d1c323911717fa072455c80cf161a3fe4692876909862ed40f88c3712a632bc8ac8bc48393191c88b8bfd11822e3c1fd885f06be2cac6eb8bf705d22fc43a38b610392000c6c38e471c523fd20e4cdd717e21d1c323911717fa2cac5b083630632443c4608b8f16d61d4442f8c2b07662ed40948bd30e4a1a3c0f88db10ed21dac05a8d571d6a137472281c91df6146c056812c8b2f1e9c3d585970a992bd679b845f87ba118422f80e08e070214040870294a7193463c90f50c9a3a045c78f4d1d022f7c07c836107f62fc4863904909d207c47a98cc0948b29143418f230b9e4322522c3fb06c2343c6d847eb95723e2a159cc8305661e2e6418a7d118e0e8c1d680471ee51dd648a89e08def24544b8452b8bc2149e2618ff889e718bc7444241a676395403fcbbd20a2090403f95c1090b1bdc1cd85d31db50ae61cb924b18ba13fc22a863728260d541ab8f0f01c102be1cb870d0b42492c62e84f709fe115430786371fd901fe99d848500fe02bc120933b0fde2fc45c38e631152)))) (q (q (ReplayFast.packedGroup 6 0x1dac26e8cab067a381c06640b79b9a03fc031956d008e02dc6f58590816f373410680ff084a03341508ed4815f2cac05b8bdf021608cc18b8bf717e21d043728bb5015e1da436e84fd116a0bbcab6807b29662c34001810d08550bbe595831717ee042c1198bf10dba13f445a8b8f05d21d04057876903e21d9c26e84e7016e1b945a389eb05de000c1f48ff51b0e2ae435046dd8466042c18b8bf10e8202bc3b481f10ece137427380b70dca2cac5fe814b0dda2d1c53886dd161a0dec02f80030252165a36ecbf10dca2ff43a0876903e22ae436e90d50e491bb6085956d0dd922de1db88448ddb02dc0858233062e2fc43728bb517be2c343158741015e1d9c26e84e70ed20854033820d019a2ff40a584c30bc2265c4ff886d07ce0a84b1d40af816e042c119831717e21b945da8bdf0f5e1f2c052838917fa052c5868c890c5627fc5018bc51f7e265c4d188db0dda429cad58b47098633a405788c68dcb1d0415987cb1a490c5e119831700b22d1a18bc317171e172e897963a862f03e45fe82330216141c05b83fb062e052c6bf89ff05c62c3452995d4862f03e45fe8317148a2d8218bca7d0c823e742e542ef86ea0dec5c78ae1161908ce5958be905de2d1c05b8233171e0c5c07c8bfd0dca052c69446e597e202dc119831701f22ff45c782ef168e2fa459587890dca173c0ac8f23046e3af45b046e582160c5c81f84ff0e8e02dc11980f917fa0bbc5a38b2b171e0dd45f481ff0d5e000c02f8ed51c1e3c8a357cdaf10890c5e0858bf10e8e1abc53e8317108a3b549ff834722c10c5e357831717e21d1c11980b717ee2e3c08582ef168e2fa45ef8b2b1086056476a8ab9046e2c349a886e500060fa456e8fc28dcb0a044c58a3908bd1abe11980b705de2cac085856f0d432fdc5c78b4717be2c34350812900060fa4171896d20311a865ef8fbf021a4e4218bc23305de2dc2119c10b16562fa41778b47016e08cc87a8ae107ee2fdc5fe814b0f0e1ec473f423396562fa41778b4703fe042c05b8bdf161a0dec11980f900762ff44b08bb484672cac1778b47161a0dec5f481ff016e2fc418b89391a4e08ca18bcbf117ee2cac1778b4706f62fa40858bfd1e7a000c18b864114fa320c24684971dda05645f88747021602dc7028e090b67211427f8dae862f1ec43c38d7917690bbe085956d2c760e4453e85b317e107161828c591955042e0858b47165602dc18b81c505de35441d1807709b216a61d1807717e21d1c5ef8ba317ee16bc5f48bc512722ff43d880db0b9e211471e8cab0a9616a44f694951cbd16a634186af1c3a1fbc55442ef87461cfc42f8bf10d4219420e2c10b168e0c5c58680b717462cac5c782ef0b52016439f8bf717e20714350cd351ca516a605b82ef17fa2e3c0858b47062e2c345d18bdf16562fa46a885a905362fdc3aa87b121ba1a822d4cbdf176a052c46a8c2e85df2e3c0858b47062e2c3405b8bdf17462cac07c807b17ee2fc41778be90eaa3efc2d48ed50b671d1c22845a997462cac5ef8bf7171e2fa43aa86d30f26437435886a10cf21ebc87685b285df2fc40858b4700f61d043e5831d1a6a0bba18ed58d17e1042e5958ba3062e2c3401f80b717be2f1430d831906f6042c5da91df017e044c5c781b51b5204340a581292b1a2832089c39f09b1042e5f88b2b062e2c341bd8319174600fc05b8bdf178a186c2d4810b17fa03e449c87cb17ee2e3c45b81b5130e23f449e88e30226339c18e9018821716a43a08b2b062e2c341bd8319174600fc37287af116e25fc4c38d03127a042c5fb87930d961da41109250916f0c5c58680b717be2e8c5e2861b165622dc5fb87930b5e149c82248b78e822542372c8650b521d0418c8b2b17460c5c58680b7178a1b944c288b70f8625468248a7119a922de5ef861b17ee1e4c2d780db208a029429346e590ca16a43a08319178a2e8c05b8bdf165627844a9810b17ee1e4c06d8da5014a1fbc860410b8b521d045958317161a0dec18c87c32092431c0f88a7109c613ac63b810b0b2e173c72b963a8b532cac18b8b0d06f62e8c01f8bc5016e2fa46a881ff0b521b9445b893b0492242e1108788916f2e8c5e28b2b016e0c5c5868be91aa207fc2d486e5241e00fc5ef861b130a144c2d088b70f5e2f144288b610e8e1fd48978c810f4d22de5d18b2b1aa20c5c5868bc5016e2fa40ff85a90dca2cac0ff8317161a0dec5d1803f0f1208841248935138637fa372cbfd06f600fc5ef861b17ee16bc3d88f3d01b6000c37089850a2a144c26184f70e8e2a0476446e18f6207fc4e487588d432e8c5ef8b2b171e1dd469845a997be03e449c8bf7171e339c3aa893b21ba245218bc3171da913c62e886030bfe035452092ba89db2f7c5da814b118e142461744d9976a2f145d18bdf17ee2fc468f8bfd029630bc3a08a5b136e37d47df84a982520294ab74317816e259c2548317176a2f145d18bdf17ee2fc43a38d1f17fa052c6178a5b136e37d47df81290b5112a605b8bdf1746259c5c784a917ee16bc5f8839d178a186c59584ed17fa1f6c5f486a10d06043409484d90f5e50ec27886e089b32fa43c98bb51cee276c4ec803d09b22d1a370cbb517462cac44185b307ce54cc5a346a192ce2e3c2548bf1165602dc5ef8ba3178a0e742768bfd0e8e2fdc2d78793176a) (q (ReplayFast.packedGroup 6 0x334c190800987e621941dd8dd12c321ebc3fa80090f4d0c8610a831911820c8427a8bab1eee336c39f8c95046913d619082151a06334c18c875127862ebc7ed872f076b2bec27a837b16310c8610a8d030eb60fcc1af83ad075e0e5c63b832109ea07c405f8b030e7e35347bb85d4842b05946818cd319460fcc432831907760ed45be865927862e2445e867710c60d7c1908aa1017e2c5410a8af68cef191c3258b7b16fe3ac457b46599a06334c1f983bb170a1cfc6e887af170e3fe43b481f1279a0c7c9af835f2b85175663480171add13d61f9832118ee0c64550902d288d06fe6978e2282cb24ac6698c2108761ebca53826b037e05943a886d108f71d1c66a4165837e205c6698d7f125610ec4a68165184215842d184431a0611ec646911c88f706fc6698c210f5e35fc23a831906be0dd423d84f5163249d441644f599a635fc61087af037e11ec1bb836106be205c495843b129a05942b085a30baa13d493a8b4e89eb4a2493a84f51755175650f87be88f70ddc1b08cd310ca176c8f9847b0baa2bcc58088bd2371175674e8bd51cde2ae427ac64f180e3fe4257900288f70dd423a8319105a58dc58f41bf99a635fc495843b129a05946108561294e168c44284431a060fcc23d801f013e23d4476892f128624640df85d5184613d418f837506ee213458d93db1daa2bf43258ec489eb076c27a82028bab2ebc6be844e89eb35fc0b2843b1ec6401c840896900de1fc450381430cb235d20dfccd3184235fc2b0892b087625340b285a308860fcc68194a708f6007c478890311ea24bc04f87af110a176c062837718ee07c40ed84f5047a3f0c0df90651fa513d610187b11d4511ee190832506ea0ddc01081db089e23d461186768887334c0398ae305f62bac2c1855b1a2e2b4a17dc84d15950bd689683ad05f61914320963084d32adc4288aca847f55e476a42159d3a3f6c08087b129ed08468cd8aaa81db1d1c22140dd80322a2a007c0191daa006405787e5141a037400c80af0736003c0948cfd0e8e3404118883d02da216c39493ff09ea17549ca89d30ca103760078019015e2fdc1cd8be90d061ac494886a712ce3b9c5fe885b1746012446382f504d207c4738400f8d06006400787eb17fa249405791b91d8a1ca45f88741014a33943b385f701d9015e0aa83e2801f006411f89cf0e7e00640578057271e08445f8800f0ed1015e00c8b8f015e1cfcafd8bfd042a2d1c1fd80dd0d062f7c02b86e308f62ed467e95631982193407681f118d220a46a684af1ee111ee94886b308f51b8e00c8215015e1cfcafd8bfd10b23854ab18bb522ce4a4202bc01917be0854057873f2bf62ff44638bf10dc6216c70a80a500ae558c3208bb4842b0064057873f2bf608546db8059118d08fe39f8019047e085449280af149e172c02a84d8842b1cfc00c938f042a258211fc019047e172c4e7423f80321e5c4a8823f0d624a444e7878b015e0eb40248f1e847f00645a38797161a03743418bb5017e08fc69389ce847f00645fe89cf025208fa4a8c01900e62fec8cb80ae8f2f00643cb80af1f551e5e00c8797187e273a3cbc92500323f6c86a95ef09b1037606e80190f2d037600c80dd168e264434189950ed20844528938f25222ff4076895117f503b600c87670252130c07689ff132e429a4cac019153126460578b2b06fa2fea06ec35f003225445fd80af10b6328439480770e7e33946bb8bf101ba231a4b0c7970ed1254642989258032273a3f5c73f003257ec05789ce8daf169c36b870c8f2f02945f84773a15a1bf433c47258ece506c3f446ed8e8202943b446dd9e261b246dc46a18db61e5a33bc92f040519aea70887c8be33c8c4368bfc8b7b0edc0c1817f144e152c0594589a82650041ab44e781961812076c0ed16f1137600b874f0b2d11863a087690c62173c9ff8c9e8857173c00c884503c64d9c8718e78857310ac050c3a310be19340df82f90572202476a845501410ae63a383a310be1de428c851d05723b52214c84f15a90be60df810b821602dc03a410b81be082c3a080af021604a402090d500061da47fc81f10986213476a8fd9166e2c6c57e8c9507e60dec460896128d5042e06f810b04170e8c8d181c510be082c72284ff0a320be47fc420b838a0e8c25382152b06217c1058ff9057214742c488091ffd082e1d191a309ce13749268067019a0a82085c0df015e435476a8c95072e2304763810b000621347ec8b3716362bf45368bb6821730d408586650f9a529206fc0df037f4cec05740df9daa16442b780b70e82118409480410a4610a43b48ff901be0edc538820b279a139c6d987a700ce19dc33585191016061470281bf0e7911862c880b7015e118400180751ec6282421d884d1fb22cdc5db8b1b0d1e26c2230c0b70e823b542b78591105a02bc72b830d1c6a042c81287af1d6a13740a48a350e7a11841ef83e7109a3f643b98bc282171d043b4810b0ecd16ee3a080a50be222da2c8c0b708570c5c76a44258b7a139c298431799d232fc696410b94e2139c26e8596816f02bc05b810b05de28c46798317149a16ec73a4317821602bc05b87eb05df1d04acb87cb14e21d9c119cd950f55042e05b80af14b224940948003141210ec4268ed51572545a05bc07b016e562c50640b78e7e373407f8425016e) (ReplayFast.packedGroup 6 0x2ed467e8bd323fa27fc171805481b702bc09c800f0c8e036a09cc00f015e043409c814b117a050c5a38ca11b3e38820a1c00f015e298c0a1919b1619050e007814b11822e3c09c814317fa0fec0868bc5176a2e8c05f83770e762de41a89153049f1ebc293414b823a02ba0a1c00f116625ca09cc00f015e2fc40768ed4821b003c31e810c82270a4440e82eb128e35c447c853902721b6c32f400f801e043655680ae81b732845a340559c362c32007c0af178a050c0578a63015e2fc4334800f0c82191402a8049266e3b5202ac0af001e19042e58bf10e8e036c5a380550219036e05783ad001e190432280490632036c28b83aa81b7044c00785cb17e21d1c0578bf7075a32f43208ba3178a036c7fc876909c6093c17040db8f5e029406d4113801e02bc1d686410c8a01246b48ed4821b1c842d4403d91aa231c6db400f801e02bc5e28bf102da56aa007c1130ca2003c1e889b9132e02bc5a383a7176a18445ef83ed11aa0bfc276810d0bc238547068328801f2e3c01e89b913fe003c5fe814b1afd003e5e28ba3176a2f7c05780f917ee2fc42d787471e0e2f4c0078ed108823b5201ecba3176a18445ef80af132e00f41788bfd063a2fc409487cb021a14aa1f6c305015e16d45f843d1968e2e8c5ef865102062f1417f8bd3021a470446a844e85ff02bc007812917e23b443a38d01108a32ac2a590ad01310bc6178861110ca2ed40a582ff16c2044c5c783fb1afe0d844ff8cc10e7e0f1e4cb8dfa85ff219417891b905fe231c1ddc73f0c9e301c41e93ff105212bc7a242ffa25e1362178cbdf10ca19043268bb502962f14586957b2aba0f445bc8993132e04a449489ff17a63efc32e85f12b5604dc1f3863882cb031499a80730776334c1f982ff018a0bc44368dd10ac2295c00c8bcf0d2a110c5f9840111de2e2c0b28439153e10dc60c857b0f622f945f687410f5e313c50e895c877703141788b8b02ca10d45ae8cd305fe37445f987b117ca43f41bb8b2718122c220b2ccd305fe031417880191ba22fcc3d88be517da1d045c587af02ca24aca53894d04d604dc3d387ab101a203c50e80e1189e0ddc60189e716110bc60398165115e03145f683ed05e10c2e457880705750bfe062807317da059445587f716c60bc217ad28f04750bc60628de88577225422d87fe842b01cc5e741658032031466983f310da01cc7dd40c582ca026c6698dd10da208542ad892b0f5e06fc06287b117aa345c5e441bf8ab6229467587f7112a10cc0d194a704d61ea42ca82f0800308540008cd307e606fc5e991fd176906fe10a8cd310ca156c0df42158032059604d800117d2334c0b293c317ed05965e280af02871f94ad5409b82860064000809b211e340c1f988650e7e059431e86410c8a0124586821516c20d9463b81f112c1085600c80af001e1f943f14165815e2ed40a5864b232e56d20a1ccd31c4608540a18b5307e6000404d81650ab621944288eac851f00a435e826f839e3a2a10ac3f30002026c0b2855b0286423c344900482cb334c651886517a617c431e864b176a1a3c1e841438136000466983f310ca050c5e985f123fa18f45da41438136334c1f988650ab6374443687af1a5e3e3c3a0876701d3138c2f693fe818b2f6468b8bcc8137340c669885f06be37441858c76803f128c17f91cb010a02047124001842a0004668816514110006074816500022e0c442912f1da900066698dd10f5e000400f806f83e2410a00fc0e9000208541f98d03063e0c9400f875119a621b46e885611366327440b85db02ca2214221892b223a0a2c2d1828f0896111c1e38137013e050c48e8903018a0dec04d806f2b9e2e1a04dcb81225e2d4a037d0c709c6173ca51832116963b84588400199a60fcc4368dd10ac226cc074881702ca110c4958001170a292c45f911d0b46111c64a8b568003334c6e883f310da15844d98c9d01d208540b284430f7a01bc5218b8111ea235c45f8943120a00040f881ff05ea2c72000c5db1256340c1f9831f064a00041b2837b16a646e458e406f99a6374436883f310da1a0c3d780e9042a340c1dd85cf287601bc19280b50c0e180c32084ef21da1fec9d2806300ca1dcc8ec90ad0b3a440c1418efe80df334c6e887af07e621b4341943b042a173c3de8561136632740b28443125607c401081ff03f223d446b8943123e0aec42783f7216a026c0a1806f089609bca5343f796960bd458840e999a60fcc07493c317b232744688bcc81d3334c4328dd10f5e0fcc436821502ca0eec0748b83170a34dc2308b8686431d0429040e999a60fcc43686831ba21ebc10a80e9193a0c845e493310b9e50ec70793ca86432194442821505660fdc0248f63042a0fcc681873f19a621944428dd10f5e1da40f8831f06be217c192801f056621b434f83bb193a1a0c2b085db088624ac20087b711ae24fc482800106f60d941908f8f16b21f8c59143219ff2138c39f82e10bda221476a873f0462148c58e40e999a637443d78d0307e62f5439f87691ff20fdc0f884e317ae2c0418f837b06ca2c7c0748b54842b340c66983f306320eec10a83211e5613d48f98bd50e7e37445eb87af1ff21da40f893cd064a4d7c86a8c5289eb0c8410a8cd32786175445f8cd306424f0c2ea83f310ca13d43a396188bab2194a038e2289eb))) (q (q (ReplayFast.packedGroup 6 0x21447988ab6809b01b4035806900a201340278290854f2bac0398ae300aa44a45574291900e23ea13ec83f135d05ae364860709d6138c785816a8487084c19b88411a1632aa11cc14900cd087e2e98ac884233c6c31b420b8ba63c120a6c587040a056209cc63709b632e2086c30d255103ce1fd9598811f0e44260405580da01ac0348051009a013c02a88fa8117320c13e88292119015611e80f315ce01540458139021a023c04883a31b2e0a6cac1885f15be18440a689b91376260472188270f5e1ec456b820b1ff2130c891414d8c222b4c5758fe30dbe2b2a09cc08b00aa04e45719583042104e64248aca8117043455f80f300aa2b9c3a3808f00da01ac0348051009a0244027808b15a60a6c56f8211027258a43d8882713b2334c5b3899b15762b3c1838ca88273022c10880f315ce015414d8adf15a62afc3a3823d029a2b0c0258139043e2b1c7298d1300c62aac1c083cd05c65664a60868907de10cc56794c51575087e0798ae700aa022c0a68ac302722b4c3a3869913be086e4db8a5b1595053614d8ad30e8e0532108c0f315ce015414d8adf15a61d1c3c3879315ae2b0c0a6d56d15562b2c30f8143158e1a6433989de828709f440386e48117015455f823d0ab60b4c56f814301161e1c3c98ad715861644323833282870d7c1c08210811701541698adf0ab62bac55f80f315ce1d1c171959929820f9c1f78433087e2aec7768ab7238a051c15095792abe284a02ac0f315ce023c036806b00d201440268091009e022c56f80552c521ec43c3882701e62b9c559808b15be013c028806900d601b402680552c521e1c3d8814280ab01540798ae715661d1c047808d029a0f9c0398ae304361da410f829f0f5e3ad43bd8ab108162afc43583750ec505360a6810d0437022c56f805501e62b9c5598747011e024410d87690fde1ebc0528acf104627646698c21247e3bdc55f8ac719a22b4a10dc0550e8e1da4052815d0f5905360458adf00aa2acc0798ae70e8e08f4047808d0b6e087c3bd81e7029a08ec55f83fb06ea12044b582e308861e443c98abb15c62b0c10d827d1a42037a10fc0550e8e3c720a6c7470b6e015411e81e70476053413c8639043620243cc8d0d0ede053c0a284e084371d1c3bc821b1d6a05240a2850301c1086e3b787a5095e159c0aa9124829b079c8c2828281170154045904915ad022e10d814d156603cc5738747047a1e242db822103ce08ec0458239157e0fec10f423981e62b9c3c48221011624d42218abb061a1d1c226863900e62b8c6548397117e30d4119cf150175087e46f896f06ea566210dc14d00aa2acc3a3806d00d601a4028804d009e4124b14821b0b6e286a10dc29f0e8e08f43c485b71562079c11d80f315ce0f9c3c48221011624d4669874700e62b8c6548acf10d647f43d7898b158d05363fa8ab301e62b9c3a3806d00d601a4028804d009e042cb14821b029a087c485808a843f0f9c047808d126a237c221896f157631ac524843308162afc1ba84768437013c028806900d601b4026810b2c5203cc573903f0f12318c25b82211b5e022c55d816512690536027805100d201ac036804d021658a43fa8ab301e62b9c3a387890442022c49a844315760f8c63187a7187a05340ae408b83fe023c0458243048e0dd41be837b0f1a2afc5718aab21ea2b0a02acab30e8e08f4036806b00d20144026804f14e20154b14821b043e077c155823319aa2b7a119c0f315ce1d1c04780910f621e1c3bd87ef1042050e8a389da80ab07c40798ae71566023c0468055157e0fec1ba8fa90901042e3e1847a80ab08f453880550216431c56f410b956608f4538805501e62b9c3a3808f012201cc57190251ff2408c0f187af0ef64d443f7880b001a208c4ec8cd3018a21ac55d83e7039501563b2847b00e62b8c3a3823d0286006402a8c330f5608cc2e7810b26bd08ce190884f156d050e3a3823281e7050c56b84fd04722afc45a88a301e62b8a11cc475047a050c56b810d029713f43e595970e8e03e4153889d04720bbc538814b186610ac06f87da84731d1c3e587672b2e01ecac58e1082971f2cacb874705de29c43d38c331016052c0ef88d9076e0c820a5c7470f961d9c3be85190d95050e3a3823d00e62b8c1628abf02860d7c1ba838106d2464442f8ab315562adc32683051586012c42282390295050e0398ae3058a2afc1488adf0f0e023c04682eb00f6126c55d8ad305c611fcacc843b07ce050c2c142e38e8e023c045896d12de24dc72182e2828701ec55d808f011a024417887af104e276c4f1893711c6416c23f81f1086a050a178c07b15760234048888310fe1a0c44e800f0db210ec38890e729810bae0398ae3058a2afc1488adf0f0e1d443a3823d011e02445598601126a237c49b8d0312de276c7e19599104e442c55d83e70f5e1fbc7ae88830ef21e945288776858b32f449c802b1a4e10bc1af83af158e2b4c5678ab3058a2aaa171d10b1a12092a148c0f90219052e5698091159e052c55f83811556344c5638cc51595052e20e8939185222d49a18e33030245c20a1cda7156d04e656986270c6a2b1c8558aaa821b01cc57140f3908e2baa071c845097214142c98a7901e5036e5979206815f1d043854055939e003e00781390c8e04340578861171e038c5fe80db07f6) (ReplayFast.packedGroup 6 0x22220f2cb830e562dfa0ccc0031a4e3e3407c8b2d09062524a084127958a15a426e411986b214a41aa41118fee373c2b8819881bb06746c4403998f644e423580fa80671eb42ca856a80631d1c224402f974e1b545d4402d85f600bc0198a87005a267c0188a8f00722a0c30980dc807300c4547802d133e2a1c017803300722a9c00c8a8b05e2183c30f885114ce259c539403186522a1a016c03114fe2a1c016802f121a044453d811910c254e43238cd11fb629ac537911f1506299c8ce80bf0c32043a08cc11114f6264c0188a7f151e046400c8d9711522a2c5378c831506456c53383af1e0104661908a8682232a1c19989f9006229fc08881190ab6191c88b8d2d1d8a2a8c5378dd705f2308454d87b1152504660888a8308ea24340188a7f150e00b40178a8f0c260464537956d0722299c0678a6b090a00f403d820e82330444541890d006229fc01781191572299a088c90d006229fc543802d005e3b9c320896714d634b45338a6f02222a3c30f80ce822300c453f8a7d06be29ac4a589f91bae28c454d8aa315b20fec6bf8a930d060c9a018ca87064204440188507150e00b401780330032156c5458a8f05e2186c30789a5134e260c47e8fe70f0a1e4c5498a6b05fe30fc8948a6f14ce29ec1bb902a822300c4543802d005e00cc54d80f900f22a8c547861b00722a9c00c88a50a8a2a2c448835f05e2299c30789a1134e23f408881b514f60e8c0738a6f018a29da01cc84d150d00c6543836b150600c454984cf150e1854017803300722a6c07c8aa30c1a264c4cf80dd8c1e213417880dc807300cc2d782471c6d00c601c8a67150e2a0c30a803114f60ebc63f8fdb15362a3c2d781e4806300e45338a8708ea14bc0188a9b114a0c82018c03914ce00c4547855b047d00c640b803914ce11d4297812714de2a1c5418615005a00cc38285af006229ac123850f09863fe41b288c70f962a5a1b2ca870072299c604833390a229ca123c9831376213478380dd81ba2a9a018c507006200b41748375048d049e01c8a67150e2a0c30a8507006200b402c8d9f07522a6c54785af03ca29ec03b812714d60ba4123c7930496321c7f341e58e7e2a0c5438cbd244a2a8c553869903c906564db870c824f00e45338d9f151e016454d8a87150618542838031005a11d403b8a6b05d20da43c98a731fce023c4c381f1127a091a03bc3a910be333c6cf80590e7e2b9470c8c0d1d52084c7068307024e4d7c2ba926504d2231c0ca87e88073141c081804900720d7c03b885f10b6194445e88c114f60e041bb8a6b1c3229ba03bc03906be141c0818049152601dc537837706f60d9453d8a6b14e608c41d540779506133c01c835f150e1854016803300ee0df201cca8715061854283802d005e00cc01c8a7b06662a4c267861d017e29bc1d18c7f06fb2a6c3c2851112fe214424c8a728667040c541833314de0e8cac1865110bd00e6283810300922a1c5418615005a00bc23a803915260ccc53780591c322a6c53583671226033c1b5c329151d0cce016802f017e043c30e890f0986340c6a681f11bed00e60818a8715061854283802d005e133c30e80bf14de00e45358ca10ca20ca62ad8321909a2a9a01cca83099e2a1c30a8507006200b4019878d0a2225fc4c38ca3127a123c6ef803915350c7648a893a85ff00b4019805915361e4c2d78a6b0c66143a17dc073153d0bc637486d5001e156c54742eb907e1d143a184e68593354c1648cd685c72e943428bb885af29d423782d70d7d0b161828231070a0e346598d6d1cce0ce2153ccbb16750a461408279029e05142a0806681e70204041845f08e103ae5e680f9179d02468928aa8811b02345af406d8e7221a2034c09100da0ec43a388070ef608ac3bc86691de6038c4218068812301b408188070762151422791290e8e348c61f806b0032156c69787791de6024478895df224a25743d7826903e247fc07980ea84d31dac2578c6881e71d1c00c855b100e44a4691806d187e01ac69783b11de6302c2a28103089e024478895df0ef244944ae87af01e621a450188db200a086e8e08dd281e72ee45bf8b51176e2e9459b8ef706c20fec4ff83c71981024660580191a5e47fc79f8c0b10a22d3c046ca1916ad01b63a3880700d6348c8ff88070e8e348c00c8a1100da156c40391290e8e348c0468ad516962d545a88689036a187c38789b719a6251432d85331dee1ebc4ae408da25220c42ad8ddd00da0dac2ad880722521d1c334868910a20234048842d0da63bc41448433177e17745c9873d08ce0e0c00140918d1221444db89c119a6238c6bf8e41166e000c1d38eef060e2efc935899b177502360da836b0ef608ac3bc86110c6a3b1c6508b931bb22cdc27f83fb116236bc21a800280db201c3a38d23135101ae3bc8f211e9501a63a388070ef61de400c88451f32057489287a700ab01945584051861a16d2027c84f001d013617d8055155e01cc5718aeb009a2b9c44e885b073609a2026c2a7157e2bac0398ae30ab62b4c2c18689009e1514026404f80e62b8c02a8aaf06be0e9c55991ef01e501360398ae315d60154557804d15861214134404d8b0601cc5718aeb0ab62b4c3448adf009a013c563808d0122031c3138ad70e2a1cfc10d404f854e01cc5718055155e30fc53e80491596)) (q (ReplayFast.packedGroup 6 0x290c1988ba71a5e32245008a03140a390c46d88e31b8e39dc2d6818f0a1e2bfa0c7c3811bf217c48a190f107fa0bc4161818e8a1f163c2ad8bc7037e2f340678bc906622e9c0638b950b0e2c745c08ad92ada2ce2198c587163a033c5e48b81037e2f3456c8b392156161c58e80cf179206fc5e68ad916720ba42c78bcb0f62156c0758bc710a62bfc28787ef0ac2368c74785f107de000c1988bb7139631144718a0121e221a42198683113621446368ce116a517c6a91886a86630c1c7bd83e70eb207c419b833d06620364068851b17d63bb22b0c2e90f6227644f18cd311c62d9c43590f100060f9c21983071a660f747bd814701a209e413f85608a1f0ba489a8dc71dc6000c4f183e7060e238c7bd90f108660f7c1ee8eed014609e417240dd9152156c664962d01ba398a0dfcbcb0b0e2c742f88b390c3a2e040678bc901f22f442c788a501d61fdc67581bf00063a7c2878c46837f0dd4550895712961ebc4af81be8c3b163c40b8475176e214433045f181f23a62075c587019e214c40c8bcd01d62f442f880cf0b0e20645e6858f163a2f243c68b952b3e2bfc2a2835f1c76156c42980eb1a5e2e9c6b58bc68c331fd441a4233872e30d422682330c7118563d8920c8c031d1c35745f185362ce22d9c7471dda38240ac85b28bdb0c3403d8747131637643e98237050249c22c3c5870b1d175641e939b043911c641e939b08e1161e0348bca863b22a42c640cf8b0e033c5c088a90b1d033e2c388531fae003c2ad88a506462ce40678b952ada0c7402385d51d1e13a4345452da8361d9c298852d1ace1fa2296c7670a6214b43e690ca8bab3f5c007855b178e2e9c2c3889d17a22edc7268a5b1796033c5ca8fd7001e156c5e38323167255b457f8ba70b0e2274697831d163a22945e6896b136e0de46fc84330da63bc218ec3231672033c5ca8fd7001e156c5e38587113a2f44452847519420e9c1098fb304862e9c5db8e1907ce14943b5876f0f2a1ebc05a8a64811f0e4404791a303e2056418e8ce6819f3f5c007855b178e0c8c59c85d509da2bfc31a85070092161c4528bcd0b5e11d439f8e19163a00fc1c083671d0a244c44680cf01ca33846b245d58a0e0c8c59c85871fae003c4528bcd0ab62f1c44e8475174e34bc31385c5163a17541e68afe8bab3f5c00783231672141c5e587410b961d9c9af895c8b970ea43a087cf0f9a0574403877b2bbe1b022e2ce1900ee01222dec7411a9205642e88d8d0502057425f88070ad515e66998158864728445db8323174e15e427484e30e7e11a22bcc323174e161c7eb800f114a2f342ad8bc7113a2f447fc8d4d12ce1ebc0f88aff18420ddc0da89ff140a253c4718c772bb21cc4001857916390c8e2c38fd7001e22745e883190ab62f1c34c8d7f13fe265c9378eab15fe130c55c873f18120c8a2d4c73f1cad168e5388f5e8b231cfc07c8c1d1a46193c118830d0b360d6cac689308b0f161c2c7cbb70b1b213400745879796160e3a085758aea396a2b8c3111b2e216439f8cdb227615c4589823b057e408c2f692988aeb09bc01445718e7e1b2a116cb8107d22c7456e822c8ac33be4172449f810a020437e401f88b2127c1c9801e8a832fb445185399cb600a4229952b0a5716542cc86f28a531cfc6e58768836342c486881b08a4f2bfc36a8b008a4322d47f5430f80a625ea08cc30f0231145eb238ce08a23229462f85c50a1f163c0c944f5860e0a046ec44ef881e2234447859e89db19141d4830284b7096c19e411780ca045a273c8431146116469589bd202a3b0a270c30511d5136623192e51a410c0e06b830325ae0562260c68d0cce0562237c46f16a912fe40487ac897302140408c7c894722d41d9449b90ea4fc4520448f8e6e2efa241c5af0c5a369223bc085108a0afc9a84471843a3b9c024446f96ae2d2c5ad8af316222b543aa8b4c88d311249ff445b8e7e36fc163933687831bf41e080e0838f071c389444b800610ec85d8886874b18243028cb72a520562098c0d7074a190c02291cd251a04c20a6c843029911260ac823704f9111e5c98793177d110e5cb8b1f0f262f62220c06917dd094639f8545114a1ff41288fff0b1a20ea115c22b12b510fe39f8c1682871cfc69291e102864a0219dc21319420e9c60685fb0675103e234840e866b0cd43b6442b991e21fc3618a54881703540c2436b835a0daa0a9c40b002e10ac0a980191e5a21ec7c5800e82a7054c00c840b0b9e1a0425f94b88857102c2e786ab0a961d34856929104f24e5c15691ac883b1b44434440b82a6102ca5180191b5e3c0c8a6440b883a36bc2e781a30342521c20590ac883b173c6d78083196a068c0a983e51cca1c6a205c15307be45342a194210b7a019a1fbc5cf09c63bec4f442b3876e055433f411397b62f0484386d500322f3a026c2b305f100b6016804d02250fb6026911c87d701347e543d1805a01346c943c7805a0faa0d5c02d03550426026802d02110eae016804d23010e0e026802d0d390016016800486fb0134473436b805a013463a4365809a00b4a74413b805a013409d4355809a4a1200dc02d009a006a02dc02d009a016a0c7c02d031d0cce016804d204d0ca60168c38864300b446942ff805a233217dc04d005a23e2029c04d00a50bc602688ee848f0134476423f8fde) (ReplayFast.packedGroup 6 0x3ca49e687ab037a17ac4278ea715a9059e3a38129006a127451e80a51bda1d9a050c8851f7e173c3a388451b4200bc4428fbf0142173c0b38865138e30fc238842882cf1d1c14d95ef007640fc897915d08ee1412050c8851f7e1b4c09491f50b9e09e43a386af0a9612fc165947a80af00bc43286d304ce006446a812907461d1c01a8cab066e211445b820503be028413e40358cda28f2017c86503ca00d402b8fbf114a0bac132848f005e27fc0b38ead03fa3f7c56c87b1057a0a9a0fec1fd00ae007c0b38689148e219475686e70dd6389c34a8693005e27fc4b681e505d6099401a8fbf114a123c17482a707f60dd47348401184211e43a082470f5e0bec21e843715aa11b400141fd80ae059c4328ead005e27fc0f28fbf03fa0af61c4886a83fb0bac13281e500ae21940b38ead1c4e13b42938381003e1a2452386e70dd61a54349802f12da00d47df88a5091e0ba43dc886704ce091c23c874105f610cc21e843715aa000c18284f50a2d059e01789ff05d600d402b8fbf114a123c00f86d302ce266c7ef816104cd059e02b8fbf005e27fc0f28d7f054e2ee41c4886c805f015c7df82eb0da6099c01781618e82201c77882af1ffe1dec78891250f4a29e43d6850d227a485c11d402f80ae3efc0f282eb04ca00d4452848f05d21b4c7ef8ad90f621e1c153852b10d228045028e4311c63b6473b87ef113610cc0178bb90e1211f423f850f06d22b52017c0571f7e1b4c1758265006a22942478fdf0f62079429588691402390c76c87ef113610cc1748a0511c627e44af81fd005e0ffc0b3847d06d2058456a9217078a000a0fec2eb04ca00d402b8fbf114a123c7ef87b103ca14ac4348a011c861e1c73b8559246d00be02b801f0dd61b540f280351f7e22942478fdf0f620bac13287870a5621a45008e431cee0ba42bf8ed9138a44142b0802f1f4216c44c6898f05f60bc415e83fd03fa0a622b0c057003e1b547df86d305d6099401a88a5091e3f7c3d881e50a5621a45008e431db21fbc44d84330f0e39dc174857f15b20a9c4e285611186185428383810096344c293452b85d6099402b80351f7e229424781e51fbe2b6415388650da6389c756852b0fde226c21985610c2a0da41c08ad50a4e485c0e8456180ae3efc1c481e48a57015c4328ead05d6099401a8fbf114a123c0f28ad9054e1e1c1748ee90713143c1c4448f891e2f62292c4e90c8214b228cc175017505ce0b982a08a1f0f9c1f782a1000605ce2318d2102e63382230c213194238646a6833b0a4a1712175c0571f7e01a413340c5914a0e6c60782311d8a121499b80490c8a046c6dd888d06b5015e00c8ed503ca00640078057000610ec01a8865118e1b4c062826504ce17a46b187f50e8e1e2415391b5046e03841db92470d06245c694826b02163e52062c03510ca00644638a1704cd015e00c803510ca231c09482670da647d43e4827908f500d6369803504ce33ac7df80c5000604a442c864100ad031613380350da633ac0f28ed50da633ac007843b1f7e33a415380c512d646e41328375109a1cc48f48bb905b61c1c694861900823e52132cb1f05922c6a01ac6d304ce00d472d8fbe806b099c23082c9091e0bac001826503ca006400780351f2a10ec1f7885b06be496c30a8afd1c2a2c6a230c6d31cea396c007438990a22b5201ac0a51ff2410c42c803510b50cc6052846085d70bac00c81290b9e099c3a394b885d71b4c7df88971126119c1e0880d04cf2f5c1648bbc84cb1b4c3d7826717b21ec45eb8bd50e82216c42c87690ece099401ac74105d6006423093cd26be037c28c803485d71b4c19842678f5e0794369848f0f620b245de8bbb04ce1d0442d87690ece0d7c17583319f7e224c9e6880d14390bae001874110ca0064230800f279a4f6c9af838921362bf2164c6df0daa003c00c801e84cf1b4c5de8bbb04cb08b47df88971126119c40683c0845b04a42e78c251445015e0a985cf23ea42cc2e187c904f251fc61287a900ae3f8441c42158bf2369458b41bf816a45f20adc6c3196e1ac495e815b0f41064e27482eb1a49063e2df853083030994151826681d71ff41648192819f085400fcbcb037e2f342c38b1d003e2e04174858f0ab62f1c0c78bd1113a033c5e480eb118a3acc6e18b3900060f9c0ff8375045a3fd457f84351fe22d4a075c58f0ab6063c5e8889d06622204719818101d62ce41508a1081d7063c5e8858f113a0cc4440855b1c6605dc00f8b81019e2f2407581bf179a161c58e82e910fe1ebc0ff83750a1e0fa40018d2105250cc60df8bcd0b0e2c7400f8b8105d2163c0c78bd1113a03ac0678bc907ce0cc43d787d11e162ce40ff83750a1f45044b689db119d0cc62c7855b031e2f44161c89d058630ea00fc58f031e2f4444e8bcb1aba007c8c38a550587316c4ae401f8b1e2f2c5db818f17a222746ae9115037e156c43f8e330fa605f400f8d9a831f163c0c782c31b2e2ce2161c58f0ab621941988d2f174e063c5db81bf179a033c5e482c3000655ec7d08aff172a193473642c39796163c161818e86632f2c2c7818f115206fc5e68587163a033c5e48feb15fe037459c837b1e7a000c161c8071cc5037635e88a907460374014845d0a5638e20c7c1bf179a161c58e8b8105d2033c5e487b10b1e156c43280eb178e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f645ea87b1012a176c16e8e27067e35643268b0106962cec55e914e869709dc5ec8bd50f62176c16e8e27012a0cfc6ac864d10a22d543088865060a33a41c8866710d227fc4cb8157016a0a845488485070a122401e433f977216345ea827717b2025419f8d2d090a2cec58f8ad90ce22e0a19fc09506472f5c0dec06903790b7613b88650032003c2ed8095029e552213bc09504ee39d45ef88a510b20b7428e80eb090a401216ec8a50ffa151464888950692401213bcbb910a20b7204ac0951cea2f7c377827685d700642c642dda25e2d5215ece6311520e5c1fa810d186a16746ea42898ca23b1204ac5db17060a2459d80950cc6314c16e81292c1e254c65782bd0f1e179216ec5db1512007a04ac2bd05122cec04a8bd9054e22945c183fb1c2a2f5459d8b83163e0dd46f88b96857b0a2404a8bd9057a0a9c452852e857b0a242ed866316022cec5c185db057a04a4417801e857b2cec5c18b0106ee314c2ed80032c1e0d444a987af195e40f47fc42898bb60a9c00c801f05122f64452854510b20ea432842a79cea003a04acb83172e176c59d809517aa1e3c3c28c230f62503204acb3b1706205c2ed8865012a0c8c00c8129001e231c001885b02ca25ac8678b1f0736552204ace7517be2e0c1448b3b261227fc153894f132e09dc34780950e7e176c605833f0bc1025639f8e1b181218442f08b5509860d3c04a42a797aa2f5c56c8069163d0a263478b970bb60a245ea878f1f010a2613b8b83102e39d45ef868f0cae176c2e28b1f0886302c14489ff1402265c72185e109863fe43d785cb0482371a144d4ed17ae578c4038f1084ef39d45ef85db04ee19445dc88511a5a2d5213bc019178e176c3318b01167620bc3288b831bba22a46458b5483fb390c1208dc083ab05e40ea401180ea00442ad800f03fa26fa13ac9bf001d07f6459855b04ea095a076c55b0b190046008807503fa03b42ad800f2906563499d40ed80ea07f4a4180ed04cf156c12bd33b001d03b62ad800f1a760874076884d0f05091e26b8b16802301d42ad800f00223e2c03a801100f607f45cd8257048e2cfa12bc01129062eb2123c55b00ea07f420b82471a76003c7e98a9d0f5e00442798b04848f03e469f839b232108b61a5840d046508965ac855b009d08762ad8ed4840b465c66882348057560c015820500ba50da102c02b175a00ac69d8b0500562e6c4598cdb0056226459f41fd946201d20a7c129006a0ae44e34099829e0f7a041c4d121fd00d6094839b141a020c118885b142e16d43a380ed0cd200d404c88c7034209bc66c41e78f8233fa085c3ad0922087203fc07d0ad501d603f8074809b3ddc73582dd009901fe03f810b15724a245f781bd80321d1c403877b0ef2140427f856b02730b3443c410b80fe04e408586411a5a47fa085c55b00fe042c4528bc311521aa45c68bf50032095c8ff41398ab600645e181bd0d0634bc5f78747100e01fc320877b10a22d7c09c823717de07960ac8c40837b156c5ee8b0b1786187c00c86ff021622a43548b8d114a2fd403f870f23fe26e42428257126e2ca40238f7317ce2fbc42a93a30e8e201c305891a821701fc2ad8bdd0032320c6978bb30dfe2f0c0de8b0b10a22d7c6748b4522e6042a0ded05300fd059e2318d3280ff110403f88a502ce0a2466b85452a06122c797416780fe02462ad87fd0512127c288408f914a335a03fc09117de01fc0478be717ea156c00c80690dfe1ab2048c8a917de201c44a845923fd01fe03f86ef171901fe2ad8bf508ea2e846c8801902ce30fc03f86451652012c5f38d551a262d149d18bef0e8e201c76081bd1cee1ebc4ae87a703ca201c3a3855b003215a436680911eb21e040f3815883cb1d1c2ff860902b2174406a81e704ee019c3c0853d0a0906f65ee83751b22276c4f0894f11b61bfc5e1861b0e1a1a0c625860882cf059c2208b2882cf2e842ad8bdd1766189c00c8d2f17ea364400f816723822f0a0b3cba10f2626e44dd89971c861784639824f1ced023e5fa844116522e842ad8bdd00322c2c31a808f171a01fc69783cc811f22a42ad86b700ff11045948ba117ea1e4c2ad8d9100fe2d1439f8bdd17861b2c30d82212046130c0478b0b007e0dec8228987127a21446ef8b5f02170c445c6408f9786259c880407f88822ca45d0855b17ba365c02c8b8d17ea01fc2768b0b011e47fa03fc05917ea365c5c6844116522e842ad8bdd0032007c6978bb30c4e0f345858bc31ca21fbc03f8fff02c2172c9f68c151ff1029624f889a81430204233871680af1d0c71f40098012099a020cf510e7e1cd2004c02f0da61af47df800f0012173c05080a50dda1d04116863127fe3b52004c6d3005e1af47df800f02521d1c0018041117e23543fa903f0f120a9c4378ab10216318c7ca80090a9615244ff8505129e43d4af78265076a21346b98afc80831b4c01786bd1f7e04a43a3800f00ae059c02087690ece4f349af82f9041610a20b3c02f0da61af40078fbf0252015c4328035138e10a4041c83d1c1d015e24786d3005e1af47df81290006003c43283a302ce32ac2dd8f950f62015c1f3841b249a21ac2a189f912be06f46de867d01064fd409b82251dae2b520dec6d3005e1af47df886502ce32ac2dd800f00ae49342a18747116e21141d181292b92) (q (ReplayFast.packedGroup 6 0x3bc43bc877b039e029417a40718016027c4548095102e006c34c8105001202a4038846101ea296c4db95fe820b0234095801b0016176c05281050e7e3ffc3bd88d904d104ae005809f11520254046801b0d32176c408881301c204ac0d381910012302c0828e0b0e1e1cfc1f389b71626284c285412b8016204c408804b012a205c00d86990bb621940048c0b020a1cfc58983a92346382411d84f7269a09a413e82d1108a21a419689ff02562ef44d18272820b025400d8070813f025440b808d0036002c34c85db0052225470a8897243a38046058d89032e027c28486d11a7e090a04fc3af094a128415291ca80e31a64038408d8036002c00c801f012a1a642ed808d111a027c94481bd001203ac09f877f0ef610745de84f709fe20fc420874b13fe27e43098997134624a42f1860f0cba02d472e409f8016023445281011152006c00c801f012a1a6404f80a900e2118407a8a5b136e086a07ac009001622a45bf8b93166e0fec14440718bb6302c43280708153176c605869910ca1cfc038409f801602344528101111e2234454801b012a1a642ed80a9048203d43bd873f1a7e093c20e8edf013d03d600585db00360064075ce2f069902a600c8747055e1dec1a682bf13e5027e10a87b117323704590408d9c2a414c005808d10b60ebc048408d8016414c2ed8f25012a0404829801b0d32176c432850919de01c604688511e7d006e005801b073a01c404f888f10b5027e00580a91152229400d8071013e176c55c8dbb0036002c038809f073a03ac18689d10b120d5c11b85991ee252b2075c01b157201c400580a911522294004839d0032007c04a86990bb603ac08288692a12500c3d78e07060a03d467041058096176c605849f13fe27e450189971252236c2f1865b0e1e02d429981a7026a1bcc130849481d7006c00588a5020222a400480950d323a945078a0281533f4400d409f91163f42038c01b00120e740058071100e20442078589060a0c3455c9537112e4f7c1448b9a80e3002c04f840f1a32002c04f8459242e006c60780090032007c04a8699114a0314080807113fe28044fc8a03132e390c49488db0cb614cc07587470e7e02a455c82410da20852075c01b00162294080809500121a646fa846b081e1164219839d0032176c3678c0b00962dec58b85e30e1e1c344d880b5034e1684599812b09de0c1442283090a0602b204fc89b001501c600c8ea502c2542200dc00b0032007c04a86990622006c8fe886907ce1ebc03882f31b4e05cc4b18ea5100e0e52038c0950d32002c188801b00e2006400f88690f5e47f41f388650bb20a64a01899b07362b049958a71208501c643487af0399006e50188db0bb6002c1888ec70012006400f80950d322194216801b0a0e1bc43288e8104ed006e2ed800b0622006c3a880950d32280c46d8ec70012006400f89f91252196c386857d13fe265c2f084ad0aae01c440b812c8037025434c85db1d8e002450188db0e1a1684005801b04ee22947a180ea8037025434c8a0311b6176c7638009085a1c342d0870f0016006400f89ff132e178c4fc89290cba058c32d85e1095a155c261809f134627142d7801b036a04145bd82a10c1d006e5818af90f62121446e8aef00361d62150c4f7090a492a096c12d029d0a668fe940307ce0c34231965b1a410a260058019003e025434c88a523fa56f4080414f8d3247f44ff89f91406265c49488db0bc2196c36b855d1bea12b47ee412d87ce00240058019003e025434c82771bea04b48ad83fb15ee2ae45bd412d829e18ac6fc85e3025a2cc20a7c14f0c26178c05a82a116662ae4578414f829e2bf213bc44f1bf22e22127cb89170a031c5bd403d8e8e395a005c00b049e00f404a8699001e3b54897884d0bb6002452e8b37163635fc6498d2913fe2bf47ea899715723f4421f8c0b1b05093e04a8699001e3b54005912f109a3b148dc8611142e0eec506841d003e27fc50186d9132e236c7ea842d1b8a053e55c8b92807b3b542f4800b8bb6025434c800f1daa002401e800b10ca093c46388591fa233bc32882f9029e17640368a0311b62134216424f9daa21942ed8095001e00f434c800900160e5c42f8611049e0be486a814f109a2efc38087b11775093e76a85db012a00241cb885f0c22194412781008017003c432839b10be08c442d88c7001635841ad88410ba64d4414480f7023639ec070400b8016000c118843308aa0ad49a88f490e8e27e41208a07111100f676a886504ee36dc01e838509120b1213bc5db10ca0ae46058009012a3a8c127c00f10ca176c34c884d1e7e2e4c6fa89b9136e265c66985e1049e21a2121c4831735062e59980bf15f1055e39f84a882831cb44ff40958282003caa482dd012a09dc2ed814105f221948dc820b118d050604a83230032007c0a08b3b012a176c55c831118a62e0c7638a88828302540a0832305ba025413b85db10ca0ae46db8213074e090c4638f192499050616e809504ee176c43281410572082c18b41418bb6025416e8391001234b430882772ada2c043a88bd90a0e291c00c8d97003e389c5c1850f23fa27fc50089f9140a265c49488e30bc2055c32d865d095a155c05a809f02c613549a7938b12ee25ec0f88b1f1232014c17483810f72380c14c848103160efc0a042dd84ee) (ReplayFast.packedGroup 6 0xea459683fb169a30fc588878d03fe0cbc3d78b5902e71e2409c847a82c72d343c287b1102e1c145a58001169e21945158163003e00642e788c702e62bcc0da818b162236dc5968c2116a2334c1c1418b8b5e24544f08e7682e700045a78c3f21562c4456c8b2c82c716bc3d88b4b00022d3c344899b1402280c72188db0b4a17748e08b1115e641ec70d415796962bcc2ad8b55036a00645a9868900022d3c5ab8e3b16b6266c50188db15aa3d9c5a8414f80022d3c86a8b4b0c82386c588810316ae217c1d48d29154905063218192826713ac36e412da87a315208ec46708ca038440187c518aa16543d483cb10fd043e47f87fd19ae1ed42cc840e81eb2c7400c8b2a81db21a44369241052e157c1f6401d803a008412640e5832e45a40e9806302f205f4322927e813b337406a83a481371f8430186050ae61b340bb8c48812f0a047768f3709b901c604d887280db18f435395410b9e0fdc8ed809702a900d6aee809c80171d2c3a480c9183d000600580010e8e099a000c0010016560c08780f5000201b4038839101da2efc5dd8b93006a1ec43c284cf003e48fc34789ff138a265c82a95350bcd00d6038810f000201b4005855b001e176c4328129006a4cec02583910ab60474228864b01c9047618282d7116e08dc89c410f80e200040058d9f00020e44182806d0bb603d42e2800b0e0a217c253861103e2047400f810f126a03b45df8b7f1ab62bf46738b1a823b0e442598305116d043e0008ca319a606ba07ac00105a6002a072c1c301ee04ca000c06d0016176c432800100e203d409688bd2372047400f868f0282053c5cc8b03275a2c8401f80bf06f644dc6538003133a265c47e89ff021e35fc07284571709053e0a0811d003e1a3c0968071001622f48dc80f5000201b42ed814f13fe265c123815715f2453c12c4157ab3a37146948ff2829f007c347806d1c4635fc8fe800307ce08cc0f6411d825a01c400588bd237203d4000806d0bb60472096c0010016156c00785db10ca04b40a78129138d053e000806d025a34fc07a80710016007c0a78b9d03162e643d889110b9a23043088c8a829f007c347812d01ea000403685db029e4eb43178af115de2a54227414f803e1a3c09680f5000201b4005855b029e1a9473e8fd4829f1a3c59e8e7d168104b603680f5009201c400085d481eb01c4005864b1d8a002c0388fef117a0404325911f000203d208ec12928a21d1c3fa8789207e21bc5588f5518c50006038800b023a55e4000855b001e05040968a0906ee07020a0c00b026b156c13a412d803e1a3c005855b001e213452e8afd07f6351a095c73f0469023639f811d04090006005855b1daa002c2ad800f109a02342ed873f025201b4abc811d27be000463c86110d962cdc57e8b1b204602fc86f84c3196104764608c948003176c03681570252002c2ad800f011a3d8c001800112d604164268a5d166e433c58d408d8bb601b40ab800b10ca3b440468e91020a047476287290e3a19e208ec225001504162ad811c811b156c45e811c8003176c0008b3e80db176c005855b0c8e01b463c8de105f101b60058dd710ca176c005855b0c8e023400789bf10ca176c005855b0c8e0234036810527be000c04f8e1b0016156c00781c10256002c2ad80bf025a0ddc1a887b11fa904b65c28ec50f621d746d5412b8016048e2ad8ea2820b21942ed800b0ab6191c046806d10c2027e4e3800e80db002c036954500e30874005406d90ca176c005855b0c8e375c0468129003e1a3c038809f00da27fc4a7812b1c360414091412b8016156c76295c682473b14ab9410587f603b457e8ec512822d42076c0ed0015027e5df8b4102022c1c79a8b8880e3002c2ad88650bb6375c323808d0252007c347809f01ea2d040388b8881eb002c2ad800f0153213404ac095166d027e005855b0add02565dd8b1b15b22dfa046cca1057101c66bf89ff132e253c02c914f186e2eec0ff8b1a80b3113c5778d451605006e2be85851c39002e00d800b0032007c04a86990bb601c4763809f00b2023405496572ae6418c4178af31d7a2bba054c00b115202a402c801b001606f4368808d00e2176c00c801f012a1a6464489ff132e547c4288afd22b62cda054c0710bb6387a046c00b1b2e016404f80710bb63b1c004801b0016025434c80f50032201c3a3808d01d61dea02cc09f0036002c00c85db0e7e0164403858302c2223c0464059801604146cb805900e2176c76380090036025434c81230986178465189b70151048e432873f0bb63b1c34c82d110d2280c46d9573085a37e45344105820a176c00588a90d6e01c404f80471d8e002400d8019003e025434c96570256264c6518997125226dc4ff865d0e1a47f471181370b420f9c001822702462dda095d6570bb61a64a8f915b025504163a8809f00e2176c76380090036002c00c801f012a595c1d9957307f615140a79328813f01c42ed8ec70036002c00c801f013e44a408295732cae20bc4d4412b90a22bf2082c05908c1027e005806900e2176c76380090036025434c809f1b2e03d620e8a0311b602a6ae0842c813f002c03486d100e2006404a85db02823222046c019014a1dec11d82bf0c5101c60058071003606f4a1b4071811a002c038808f020101c6005808d003601c403488070e8e))) (q (q (ReplayFast.packedGroup 6 0xb8c4fa8b9283d701ec028812905dd05263a6879d02920f8a028c39b00a208c44e8825683c72cdc1718c9283a722d411641cd80a217b20e2c00316e9070e21a8d8b21464d520dec7df02d506be0078bfa82d7181c0b584eb0eca52fa0ccc74f13f5064e1c783051e16279468d4191860e0e3c23189e51a4202ec1ab418b9d6621d44fb8279196d04763fb889f023a22520b1c4531de1056e45191451a32304a0abc6c502b5050e403874f18820cac0f58c51142902860ce80a0824b18fc1c78302824309fc3a08c6a823f20fc7258158822b0c3422f851907c9037e13f82790522038429e90fb0471032e22680ca81ab22bc15d89ef2a26185a065ccc71a9e02ec61340b78a3e232a04ec8a116ca225c409851e81170c8449340858032033a040d2891bd1013639f806d009a41cc32088450ba637a2036c73f009a01b40e2884480db1cfc2748d4d204a078c39f8845009b13a4997804d00da02040428609028637a2042c64100da37a2040c06d011637a2036c37309d24cbc6a6806d042e1cfc040808b146e4cd2040c843016e0d7c026873f06e613a49978d4d00da085c75d8a710b9e05640f88d25010a011c04e86410c760ee422a835d01f6300404080cb0f96139c67c40cba6ba01cc7dd8b4300be2dd204ec4e9265e1cfc1d2860923c214b2042c04d06e613a49978d4d00da085c09f873f1a4a259c321860927824a02026c37309d24cbc6a6806d042e04fc75d88430e7e34942f78085009a027406a93fd1d6a103c498409d90861cfc692837309d24cbc6a6806d042e04fc2f78085009a02dc2f980b51d7629c40ac8047052a4294298817f07c6172404e9483237e0ee204ec35f0f5e579c4039335001e01d40018351137d021627487d9105603546a5404d8bde0dcc274806d0e7e3494026809d010a37a2026c5ef06e613a439f8d25009a14b402381251de6035475a906a809b17bc03683730e7e34946f4855b009a29f406583b3024a048408a85d71d69032e2f7837309d24cbc6a6806d042e04fc75d85cf02b21cfc69288152bce1c943818295084a047c35c40b78e7e4b2c274932f1a9a08c411b821700df05646f3406d89d205641068d4c803f1d1c2ba4007843a01bc0038ad500da205c76a8019003e2d2c0ab8b5f113a02dc5a78c8302c611ba05bcb5316aa01bc588800715e60bdc6498df9165a26dc4e0807b128a238c5a4865d06f20ef480c401f9daa007c22e88a90a69021653e84a3190501b60658b5a803f007c5a7800116be0214036842f165901b65a8801f169e00040088ad5000e2bcc5aa808516be349c17b88b501962d6c0378b11229e26746518955136e37d45a68d7316ae1cfc05b83c1102201aa00fc0850196001c0378047003e3ddc53e8c830746125c24688b511523dcc04f85b316b1007e00f821d16a9007e0658085169a037c036806f1622001c1b78b2d16b6062c5ab8f3d00061e4c579803f0e0a18d42d786e1130a236c8228513098613dc56a903116b21a243a3801f0b9e2a04357418b81962d6c5a680df010a02345aa85af000e2bcc31a873f00da01bc588836f165a1e4c01f8a2b15aa1b2c11090230986138c28a8c7d12fe261c4c1857b19a624f44dd840104960b7c199406d80da2d7a0b9cd971da9037e0428b5116b203747664085843a037c065815716be01bc003846f16b21d1c39e808510160b1c2db840521c20b6492287ad0f4e13fc24f806102ba29441db85c10cf5037e065815716be2d545a58b5b000e01bc5888af30e7e052c5068163169e18ac17b83cd169a037c035889d10220f020b1c06f02ae2d7c5ad8007008e058c7b986411e264c320b1cb4b000e2bcc5aa81b500de2c445a686350b5e0d9c4dd8ad50e25055e5aa806f000e0f0c5a58b5b008e2c44579886500022d3c0ab873f0a4a2d3401f86350b5e0f3474286890fde007c5b985cf0ee9055e0008b4f10ca2d545ad800716ae058c0ab88c71905032e07c8b5f16b20a6c0a780cb16a1053e3a388bf051e3b52065c06f000e0ecc2a28ecc80df3b540348b5880db22d47f24007800e1914036885e800f01bc0038b57019621743268b4d169e00045af80f916b600445aa85af16a2331464f801e81972d3c00088bb16bd001e5a7800116be001c44e8ece800f2d3c0008b5f1c2a001c5ac406f969e00045af8ecf113a414c0c98b4c80db0ec458883af16960ea4596864510b205cc5af8191003201b446380cb0d0601bc5ab814f031501be1d48b2d0c8a306c2e783b106be1f6403780031a922d62037c06f00bd01b600c8b61117a2d6c56c8b5700e201b400141918c8a06446668ed483230ec458883a9165a0ebc5a5817316be06445ad8ad916ae2d4c1fd864510b20d7c5aa88c70d1221b44ff8a01129e390c0cc8327022e050a0cccb4b16222d6c1748b4d16e61e4c6d182410f5e16f46cc41738c8a376c76a40cb8c8a21641d780191836032c46383b112f230f40b940cb8c8a173c301801907620ea41af8a0d18ca126c1f3943b019642cc0cc83311a0e124a0c9c3b116220ebc5a580f916b621940088b550b5e21643228b4f16a2327c5a982f7198a39445ab84fd0481064607c8b5f00022d3c61f8b110c8a2d4c618927510b22d2c1af83a9117a2cb45aa86891c2606440ff8b56832307c48248b58831703e45af8001169e191493a8c311696) (ReplayFast.packedGroup 6 0xf8403d880d021901fe520804f00fe28e4047802f0066225474183d51a3a0432047c841029101fe0068129005e005c3a78281011e28e45208eed08e605dc0a2866b07a62274050807e811f00340948281024e21f4027c89d00f50036006880700f5012e017821c80670144007400d814a36bc420800d20f21e92006c097014a0f6c1e78daf108200cc69980a304fe056401780cb001a012c257804f290638ac0c58a410df6181c08a817901fa0692027c0a51b5e012c257809704fe032c00680b307b60c1c42080331a66028c13c8159005e013c30385ff0c7a191407e927d03aa069403186fb011e01a406d87ec809f02946d7804b095e025c13f80cb001a0f6c1838841006634cc051827902b200bc8f08577014e019c322817d01fa069437d808f00d2036caa1404b812e09fc065800d0f3e02cc05283db079e36bc42080331a66028c13c8159005e2ad474a84db09be019c05d8ec1016a47842fb817d009603f442c81a5114a1bea025c007187e012c2eb81a1009d02d605a81bb081502d607e80b510b231e430188a502f21bec0d240b58c7a17ec0c280e5016902ee019802f0175045632284f0819700cc017800701961664027c89b009d032e04b879f014a36bc42080331a66028c0178ab51d2a136c26f80cb10ca3b0476a88a51129032e03a801101f238ac37d9360817738ac76a40b591363b52059c02f1cc63b52053c5ff1eb615dc2b487a4814b00cc69981e4814709fc13c815323ea4a44070859520960acc1ed925e812f00cc699809701462104ae58dae81473dec0aa83e4812f00cc6998097014a3dec05183e4814b029404b80331a66056442083071b5e1eb425885ff0c8a49f48528b68814b025c05a8033005e001c3418a2d0bfa029c03380a5055a29041ee83e100ea1b344208307214a156c3d69077022a003a052cd3313ee1e9c8d292bd257e21043a680a312e9025e0528097014f15dc2b487a8812f00cc0528a2d012d02960198d3302b2180c3038641114e3bfa04bc0331a66056403387470d5e49141388aed0c0e181431e86cc8067025c1eb81e5005e00cc2298ed48067025c1ec90b30b9e0f5c7bd874f17d6018c2cb819b005e02842b5803300fa33ac05d80b2812f00bc05290b30502025c62b931f1da9026e5988b331b822c3a04bc02f000e029c052847314720a043a780170136025cafa807b263e20340198ceb01672b6c0348160814b032c7bd83d50e9a02cc0178117014a1eb208bc0cb0a8e043403d4115819e26fc2998db100f258bc5c28b8916fe1ec43748cf6821b119c232800c8197056430040bb913a3aca059c02f000e029e229804e81370c1c7bd809b080e4e7423980a70bbd026e017809b107e056423984110a36029605084671da9026e1838f7b005e42cc71e8e490bbe02cc0cf809b0142029413c83cb05c9029663787a924f64692050c7f923d9026e3d18c6f234a15a42b38606812f006403dc00f005e01464278006805f0c34028802f0b9e01ec7bd8e0e80f72834017c02f08c63b94017846300a20c3403d80970136227471581e3196e3acc2ce80a1082a2734006409b80a2025c0ac807b005e118c15e855b061a045c0528183013644e467080bb07ca0b346208716814b118c1868ac11a4205dc05d835d059a3104142409780f600bc231855b00a20c340ab80970195026e0c18430812f3bb43a7828118e101ee0178463057a0c3403d809b014a059c776942105021fe40ba8c0119c257d404b40a580a20c340f2809b805e118c2ad8051061a04346ec809b02b202949fc8665096a4bca052c3e5229a1c5c75b80a4813700bc028830d1bb2056403d8463057a156c6708357073a1f8404d860710ae12d41fa88950e363622086c02f00f6032e01781d30ab6033c03a82bd08c60c34761874b046e3d444e8913925660d7c1ce811509b207841f396510ed21b445eb92e112d6508a03dc4630ab6014444e8e2b03c63acc4088d89090e3b0c43d405d987e11c2017c02f00ea01ec02e805080f70144186807b0e7e3762054cb1b172637045df407b80a2005c03d8745009a11a203dc051005e01d402ec1cd04ad00be0178051009a010622485a8805f01440178397021a08dc0ac803d03d100be028830d015200bc3c487471bdd00be067804100f601740658a0311b601444b38471005e2f5c4168a5d0d1207ac5788e73166d07ae3448e13258a2f82065cef710d62cec1fd8b828153014402e88650082231c7f88471001e02a42ec405d808221940078051072217a453e80cb118e3fc46db802f045e21345dc8b7f17762c6c5c98755177d0106007805d1fa6014431e8d2d1d8a0134224804080bb014402e80791d4501ee02887af13161b4202ec0510c7a3b14007875100a2017431e8d2d0151014603d807500023f64094807b00ea156c6978001057a2df402880011afe21b42878b3480a301ec03a855b001200045d2812903a62ebc15e8ba91a5e033c02889f91406281449488db11c619748e081371722348455c83e70d69074e231808e80f701ec4328011061a074c12b889d08c622540f180a11b11078e44e83f483a704a4514407b83d604a4432801103a601ec067806b001e3efc10a8ab9109a08bc5dc8b7f03c62e92035c747100e01aa10ac865002204a407c80cf110a08167df884d03db2efc5dc8bbb174a)) (q (ReplayFast.packedGroup 6 0x2dfc58d82d51775007e03d80710072004400680030032033c00f8ab9190601b4416889d00ea17649ef80090d123d2404a89f9140a24a447190b11d2e01649908b3080b30034001807b00e23d2450288e327be00e402c8b0f20322bc202cc01100e200349ef807b00063d2450288e31d2e280c46d89ff129e20b401c8cc100b2323440282010c3e10dc0d54077812202d457e401f803201ec03880390022259c224801f113a176403b808f170e0bb4048c61b016501de00c800d0e8e153c4038c4102861de401a8344803f01c44b3844900f6003400f88590c22023c79c939b1022103c90e809702e21a0c5c3807b048201c401c8011001a000c048807701362c94ad28be28137003400183e900f6090401c80111d2e01dc2278b25036a3f0cb04870e812f1cfc074902481232c3c5998af116821dd404d408f80f6090400c80cf00e200e4008800d000601d42ec93df00121a245c38077011e1d444db89c1014605944719019161d01ee061809101f201d4000807b0186151407c8075007200640678689073a02a2048ce3b012e3d0c048409781f201d406188a5112238ec00f80390032033c3448071001a4f7c0018007012e09443688871140a21444718afd1c822dfa061c0f900ea00047ec800f109e001c06180f900ea01c401c800d0006259c4268a5d166e2c6c57e816512d64332061c00f01f201d40008071109a213c00391b9174a0eec02e40b58c6a2e4a059c61f15f102a60088001001a000c5be8cdf1406236c01c8afb036a3b1c004870e814b06cc1b5407780ee277404740779a7e2e6c2d788250e3e4c92038c0b310a601dc0d78011113a00342b68071177901de038807716362dfc01c80b301f22efc008800d0006221421d80c307220c140528afd0cce02d41bc80cf1f7e25a44b88a0711b635d412087471bb22e941718df8814b030c442807700e202cc07c8b7f0072004400680032ada42ac05289d7140e02a4ac68a0d04823efc6ba40a9807201c40598b7f00ee030c05289d92ada00448558c0b174a03e458d844717260e445dd84cf0931029607c8b1b2ada111c5c9800d21562efc17480a91b461fbc12087af0e8e56343d38d3912ca03146d3830904f63c2a03bc0b3001a0e9c6db889d001e01dc107805080ef01c406580b31b6e2274650803901f20044328807701b607b405280ce81b736dc44e800f1f82029676880a51da9032e0598db7113a003c650861101f201c401c90ab1f6608ac06586d31f8228343588747028e28f465540cb80922dfc01c8bbf001a000c47289b5140e213c6ba80070fde3cc2059c07100720044006800300ea00040598b93174a2dfc00490ab01960fbc57e8bbf0c6a23944db89c119a6238c5b3901917760cec58d40b3aada01d40008071007200440068003174a2dfc57e8a7d1906032c1af8391118e001c00c8445019d01c601c8011001a000c03882eb019e036c03a8d2f00020a6c5be8baf07de337c5018a0511b6238c8e08b912ada163435a80b31de9036e429884d035e2274674802e81a72e6c34285af1ca23314590400b9082002a062c83d107e0c14ab683a9001a1f6c54880d30192290425e86f5279a108c6d340b5989a029669c8a0c80e342ac429884d10a206bc003866702b2379c855866702b217a4059868c80d3138c6a64039807201a41c88011200901a60088bb90b1a0034001801117062cec1f4803900d2029408183b3177202d45ec8b1f0702011c07280db1ee62e5c06284490c460d9c1a3896f188201c206dc019175251ac26180da81cb00340018b3b07d20ba45ea81ff15b23fd45eb80750866227401440db8e7e409471a939a819703e414d8074816b004407c807500022ea45dc858d1c7601a4048403980220a9c05a80a500222e0c0348b1f0702040c00680031772151453e8bd908862e5c01f80390442377c49a8d031ff608dc0ac80cb10b6227403a81651bce2cea065cb1f001a000c5ea8fc309822cea01cc011016a29f45cb854517b22ee40348b1f014a040c5c1800d0006214400380c517aa00e459d8fc303fe3602062c73f05c21f0436540b580222ea4000916d00e900e663d803903cd01a600880b500d22f5a059c0110736121442d8049018a222c79840a5814a02d444e8011001a02ca05ac011054d02ce2b68bd6814b00445808b8300ea00045d48645016602944b580b51c62001a05dcf3d17a902d658f80011752191400680031b1e30b2059c011160201d40008c3f175102960088b0100022ea4322800d000605946f18b3a80f30044006842080e3508c008c04b00f218f42ad800f00223b1402840118ab6003c42680b50ab63a8c58d800d00060044059855b001e02940388b36816b18f4696821c8167156c053ca09001d02962ad8a5d0246029400680030022156c007843b07de213458d8615177502962ad8a5d0ab6003ca97800d0022156c007886506d20e0400389c703a20702051c00d0006059459f8be109da2c12050c73f0a521b2c25c823a812f22443ee408f8e1a1c3c2d789fc805f2144003400d801a00bc03fd3e5000d013e29787dc8097156c007801100023caa006c04b009e01d4000800d005e01ee6a08006809f013c0068129058601ea027c00d009e19ac1048a39148200bc0bb807f07c61e6403d8e63052501fe03f8a41009e19ac0bb8a390f32) (ReplayFast.packedGroup 6 0x44046800901f201d400080111fb62bec00f802b163200fc59a837b001a000c0b289351756511c3c6824904421e245d6402ba32e0042004c06b00220024894805d1da900260048011225e053c59f800901f201d40358011225e053c368800718fe0d7c00680031ba227fc4a78c7725e207fc337400980d600440048f0d10a600347b181af0ab62f6400c80cf020201d4344946880130044015835f011200ac008800916762ee458f837b0b1a0f24580400980560d7c00f80110b5e00242908cad00760dbc64b8010801301ac00f850700220034001885300ea271c00481af0032033c1e4868900ee01ba015c06b003e003400188530056184431e803b005e01d44e38009035e0064067806d0b5e1a24037cfb11e9101b605d8b3a805f004449c8241005600ec322863d0c2201ac00f85071a7e00bc0368b3e805f00bc008406d801a000c42981070022349c06788b500d6176c00f806d17762c0c2c6803f08561ebc6d289db129e40747ef801f1b4a276c4c085af001a000c0d884830d0e0c3c255406d8022349c06788b51272007c006800303fe2ef4582858d08561ebc6d289db00da0fc42a8406d807e16bc4ed89e1126e260446d824d09f20b7c1e8403b8c7a184400f8011161e2c7c13285af00de01ac006800300ea027c86c80190d12033a015c06b003e141c008800d00762c84036855b0056027a036c06b16362c3c00f8011001a2c7c13285af00da033c07a8d27138d01b600f861b001a000c036801100df24e4591403b802200ec49c937300fd00ee037806b003e0034001885300ea3cf43d88b37026a271c59d81af0032033c9708689007501be0358011001a2f8449c809f0ce24bc2035c01100d622a4007801f0a0e023473a80110e7e007c283808d00d622d403a88a9001e213c003839710be18442248009117e0034001806f166e2efc2d790d91d5a148c5de406f80220c74035c011003e141c64a85711da900ee4db91c0803f00ec00f8007009f0c44008401f803e013c01d4059801a01d4000853a809f4f94027806b00e9013e0008d408077007c76a8011072e32f401cc07500023f6200fc01f0072003c008803b001a01346418a7d116a0eb41d189c6807300444548c82803f007c5c9402f92722f5a00fc011005e0e5c53e802f0b1a00444548459003d00ce333806e803f00a45cd4011803e001c418803310a601640d7808f0022040c03c8075000230fc5d24011811e00e403d8071001a000c00f801110a601640d780192652033c02783e9000e10d457e95171e7606d44b589710386059446d8075113a320c03b8b931b922392047c01f005d01e644e80331c2a2bf202cc01f00a1013e00f800700e25952019c03300b2007c03d80710072003400c80cf265201e43a8804d0e7e013c365889d204601d427193df0d1202843d792e112d626dc14691c1166e02445bf4079801a000c03d8071003e4ca4003807916622c545c283631e7a01d45c3889d052501e603d8071003e4ca4003960100f22cf4587808f00ea22741498b3e80f301ec0068003003e4ca400383e900f22a143374079801a000c03d8071003e4ca402c803912d625c40b288db00ea22741498c83177a05c416486831be62e6a02cc03300b201d444e801f00e2013c03c40598066006402c80ce80f300cc00c801f00f601c4008800d113a01e4149880080b3000402c8b7c81230034001801f000e0d841f4843500f600e40b28689088a22c44ac896b1b6233049c0844f035a2a1480d81db03b2080c1a1892d120e03c2047c01f000e0034001843500e24f7c30a4059803e001c0068003086a01ec038803900021a245d78b3513622c62019c033003f00e400f808f174a0b2402c807b0022097c6058097001a025404885f51759025600f8fd9011f007c008805900f601c4006800100ea026c1ce81010146003c04782311d8a36ec05385d5023602541ad87710b361414137893126e2081406740a79d8a08c41ce807b0e7e16449a8811b01ee455a047c00f00f601c401c800d00062824426810516362e4c047896f029607f2051c07b0202000403a80390022003400c80cf113a15b470a852f04822ef40698b868137016400f80110ca2000403a8ddb00e200440068003001e2824426954e80b3007c55c809b019e00640078f2b000201d4506816d0296016204dc657003e00e4008885301361a1469782e3109a06bc0358bac8137007c0088ab91d8e195c04b807b00720034001885301362ebc5be8ba51f8e2bec1f481b5109a1c3c0d789c1090a4fca04dcab9003e02a403a80110cae01c401c809b113a003c7df80a7109a2b3204dcab9003e0044763800d0006025c03891b9105a026c57e8b7f017e0fa4652409b80223b1c42980a900ea026c50481af00d62e1a04dc03905920034001885300e220b403d8c93013625b422581af00d62c1204dc3e9132e253c2f0826320220c7a04bc01f00e200440068b35000201d404b889d0ada2cfa04bc07104e902561cd8ad0803f007c7738c3f00920e6c03d807108b60172048c00d00060064067889d00db436c03a401f80f601c401c800d003e003c03689670892163459b8afd17262dfc58d8bbf0dee112a047cb3716fe2c6c5dd95a5219d01660068071001e00e402c800280db007c0078071007200340018ab900da01662c68b3715fa)))) (q (q (ReplayFast.packedGroup 6 0x4936821905d203943a78f7f038a035c1bc896f1c86330c6e340db81a2000c46280db00e9030e0618c4081b71f1444180c31a71035e21993ab11361fbc40f83c7038d034608a806e80931b247898c8501be06f406d80d919ba52fc44184eb0669002e039803b00ee002c0898033070201fc9c5821327de1f7c06c8fa51e15002e03b803b0016012403f838100663b4c06b84e10c860aa47858cb718c101261af803b00160c14a8c8cb702560124098811901a1012619c860709ca3c2a005c03b060a0d7c07e807f025621140058129007603f403f808d06be00ec0248305017a4b4c180412b82b2053408cc229023103f603b803b060a0d7c11e838100663b4c27082a901fa0862094c12900b103460688f7b000504a642681ae820304041b88076824f201c01a895c823701ac01c81c507e602140018c9d0235048e0138002823b01ac02e806d00f602cc04785af0d124b840ca411b861601ea08bd1c100b104564288058806f1cfc08a8c070462193c3b38811095e319c2078637006e0d7208ac7451d41041e39f8f16810f077c1038087020d044e09981928223104c8d98cf12abe0ce419e838d12c9043e1bd8032816b00e41af8099011202d403f410d80e601b2073c0f9113e039c31082fc82170a1c0f74107823202b41ac400b8e961d24182838f295a13340054061805604143a38807236a1ebc4ae88070e8e009c08380552462118c0088cf1021501563a388070f4e25740138305010a17d40858845097a0184207853f01e601549d540618e8e201c3d3895d060a1654976853d285244f4a5f814700c219d2085c065013e3b7464d41078f5e1d1c40387a712ba009c18280d500524c4428f800901c2485c2c99429227a258c3c0829f06920cda027c669001100a640388a12562013c014410580e600e2080c36d00de0da403f400b8e7e002a07ec74b046e4b2a010c021104d00460cc801081bf3c4c06f40f9913e043a04ec4630139004e32b8012802b195c00a40f58cae38d2079c6570a99033e33f80ce81e319ec06740ed8d62033a075c3b7019d03a62e780ce805b30d431c849708a600a40154021804200b200ec01d06f9039e44f812c81cb0c3426c40df8d9205aa00cc019032103760e580f281b7104c1bf402380460eaa002c0230009034e3428e9a81970c4c0ab40af8f9e02ba062c8a114c1030e3918158817701cc03c4025913e009205bc07300fd011602282310ba635a40c092191db502d611887b5027e348c25d88410351000600088b88167000408940ab80021502054c0010a71029e000884a8147000405540a180021e6a04fc0012599026e000947881330004601409780024cd204ac00126b502460009392811f0004602408d800205ba044c00121f9021e00083b880ff0004593407b80022f6a03cc00114ad01de0008b8a80eb000446440718002194a037c00116b901b60008bf280d700045fc40658002232a02ec001173d01660008bc080af00045ff405180022ec201cc001168500ce0008b08805f00045f2402780721fdc3a3895d006a000401c8059004e1fdc0cc895d0e8e015c23a80510066006468a8a370ef2102427f881b143a44946d7801f1136195479b8565005e09840cb825504a6051c0c7865301923bf201ac0350ef1016601c895d0fee1d1c3d3801900b22ac40329125207d01663a38a36807300643e4803902ba1e245588c62807301cc000805117f2006406780390f5e00cc02b8bdb1dee27e449489ff129e3eec5f287c71bd2016450b83e7234a2c9c5468b4280b3000400c80cf022637a497e865c80af00043fb8073171648146f440518fee047444f87c524ce36b402b841f00a2295202bc89f24ce015c3e2811d0fee00640c18427054a0a7c09692450e9a357c94940578f8a227c08e87f713e221fc8998f0b00a322542b4919480670004019404f80321d1c72d81a30a3e021c1678625059612dc2b5403b800237a201cc001007200ce0198de8807301cc3a087f70f861e9400c8057000200e47a38a570e821fdc3e187a50a661d4400c8817009e2fe4025803b1f7626b447b8d25132e280c1588bb10bc222b40768b8a8073000452b87410fee1f0c3d285330ea2006440b8051007236145d88bff00b2013c1588bf9009622b44d688f71716265c50180ed0bc101663fb87c30e821e9400c80578aca162c02b854c80a31d043fb87c300761e92027c7c30fee227c419404b80020064067811317f23eec32d403b806a3ffa01cc7c3028100ce4558110805f039cb218836805701cc001401f9b5e0262008c7a701be1e92007d21724621ccc76e8cf4801b000444a80b7113500260008029016e3bc2003c00126b9000e5f6800190a600440018001000e002406e81ae8013014400080070e8e000c85583050cce3762003c01f0a0e000c00090ab00920044004800700fd00260018001215600440198172800f199c003810b19b5001e001800121561302000c011000e01d4000800911523cac00740098022332c0014007802210bc001c00900960044001800f001a213c64b8006801b000c00480388007000c004801f0a0e0044894804f000e003403a8001166a2c641b1812b00b10036027800727ca00440ad804f225222a400c80090e8e201c014831501d650ac1e040038006002400f8507073e0042001c01f0a0e) (q (ReplayFast.packedGroup 6 0x2402010c0450d1200e403c81c50122059402f918d21d227fc4db81fb07d6265c03a401980e6025c00c8003004e1d1c403804900750066039807b008a025c0428039005e006403b8e8700fe000c0428045004e01b402187b1001600a42b6401980e601ec04b802f000611d402280850072009c03687b1133627fc50089c51c8637fc03f80670042017400c803a80431ec44cd89ff138a1d644fc89291402390c34492371b4a368c15b802080cf1a246fe801b074101962ab84ad1312134a010c5af00ce131c010400b80160472031c00b0235012e005804a801b002c00640098016002202dc00b15b5013e00595e6808f002c04f40078016001a022c00b00d5010e005806480631c6444d4029801600c4233804e804b002c039802f00d6007c03687b1004a014403d869910d227fc4cb80c700ba00e404b808522b600cc014807715b2010c03f4029801601cc012807b00a200bc035801f00da1ec434c886913fe265c01c8097010a456c01980c700ba00a4022808100010116005806b00661ec403d869910d227fc063805d228e020403f4029801601cc012807b00a200bc035801f00da1ec434c886913fe265c01c8097010a456c0198c9900fe00048a34025805200ec1af8073003e01140008025014d01160148073008a025c020c8af008101160058073005e01ac00f806d0f6200e403b80171846028ca0640418152000a014c00b00e600bc035801f00da1ec40288039012e0214347886913fe265c4a780410002029c06a8077005200cc021c045010101060058073005e01ac00f806d0f62014404b80850d1e21a44ff89c5007248dc3ac83651b56035404d40298d1e02fc61b87530bcd009601280028047100c35180c11c59002e04b80730156002a00ed27d0c0d00661c98024801700ec015800b0032025c3e58807006e43ba005c00b0052015c04b800b00e60144014807b00ee0064082801d010e00ec0448377016e00cc07c8045008e000a00ec097005201cc0058019020a007400fc09700e6048a00ec08500f60144342802f00ee01b400f893512d626dc01d8059016640dc8e09173003a017401980450001007603d806d0d0a1b5c03b86a100f2016405991c122e63c1c387805d006616b4052804500fe07fc126801d048a010c17d920311d20fe4178401f80da021403d8685005e01dc03c8ca31a060104041915b01a641b42f0803300ba016c264801f0682011403f800105d20d54474890912fa010c02c80b3049a24cc49d899f11b61a8436b80ef09f6183a00fc02f00b6340c4e1806f00c6024c01183e707d2075c0e280710eb2000400188070e8e00c43bc846709fe007a038c7af0006201c3a387a704d6182c4794029812e00a4015406384020fe404940198032002c04b802b015a015a023c02700da0214342802f00ba028405380d30b5e0b9c4cc8ca3132e260c4db8e370a2a1c5427b85550de61ecc29985628033006401d807d012e0c6401d806100e6002c0288059016a021403d86850032026403f807700da0ba4023805d0f26030a023c73f00a202cc04c807b1b9a03fc0318193006601c40238a330986462200cc073007602d400c8002818723848e040b580e6025c00180ad91421b1a03ec7d500f9026618292da80ab1d044038ea90f4e04e409f40198032025c2b680970a9e006418280850016201c3a38d3900aa03d443b87d314820a0c3d684bd015a0334659825a80fb025c44f81510aa6039c2074019860a025c005841308c6006408840758d2e16e2024cd23000101063489426807f00fc16040258e8e08c410f401780ee0ddc04c80890066011403f400b804a0134012800b00561f2c03e400b804a002c01587cb0e823492005c073035e005c03d800b004a00ac4d580750082071402486d90e821f2c0d7803900ee1fd485e80b50f4a07c47f080c28093010400b8025005626ac02480748083005c01580251356010403a40c388760fa418f8ff512960b6c503823f106d01f63a08126808300943ea8e17217a1f5c026800b00824af46d78883196e032c08382a3053a168c06e8eb900fa1c9a024c7d51c2e42f43eb873f009a03b407488831e120aa4024817508f61fd407893ed15621dfa04ec13d28a900960058097020a01cc03b802500760dd401ec07f019e000a012c09700e6048c00b80730016025c0828077007a0714061896b126a00bc036803b0006201c3a3854f013a033c03f900715d210cc1108ef10c4a50ac243802510860d72067c747100e348a04ec1ff00fe023404e40c5886e4462061c00b012e04140398077007a071401780171a063f0c03f803b011a000c04ec8070e8e153c312811f004900f604b803d02b200ac4038167007500f6039803c810f04141af803b06ea02344e8403d807a00ea033c7b31b39009685a82111089005e00586bb0076025c0128f27013a3d840fa80c511423a4c75780670fce05fc0bd80c31476056400b8843107e3abc2e3863f010e3e8c11b810a8187181c271876127fd01161cc8044807b00f4001404981d205fc0ba80490c0d02f607987ac8093033c82080f0801701cc0688003118a002c2098877012e3a4c02a400b800603440058e930251002e0688003060a01dc00580db0092030c18280bd00da1384019807b036a01e44418cfb0f5e1f4c06c833d06720e3489f80b300fe) (ReplayFast.packedGroup 5 0x1600280608007051c0014057824a000a02ac51b0005013e6648002809b0324001404998de000a022d4d5000501069b78002807b353c00140399bce000a01bccc7000500c61c58002805b03640014029860a000a012c3070005008e203800280430834001401d871e000a00dc1b9031a062432e401980aa000a00bc003010a1cfc40380af1e2204fc3bc8ab10a0213fc05e401188724922007ce590005001618c8003800a01cc03b8003001e021c04b400f80e6001401c8003011201fc01d807706ee00cc046801f002e01741af806d008a026c03c81c5012e02146088c09004a00bc05387b11846002c4ff89f90c7e27144a7895f00ce1d643ab87bb03f2130c263813b012a10cc76d835b19724b3c0188a2e800700ec0398011035e021400f806d008a001404d8077007201e400c800f038a05944b580c500b2006c02891fd0d1e008c37c89f90392017c019895f125202e4604809d00fe0ba40f9848100061c140dc892105f60bfc37385370cb5006e39f801f009a00a42248231180e302401b801b05c2201c155804f0eca4a0400e401b809a1cfc118806905c1000e0398011035e001400f80430ada000a00cc00500e601dc00f806d007201140178011035e2b6401e4011910a025a007c30d08c600ac4038005003e0036090800c800b001406a8096800b006401d80730072007c00d873f012e003c10580050059003e059807b008a0214344806d00ba023c00585af0f5e000c86c895d100e0714008800e800b025c01d8005005609741868ea70811001623a80730072007c036801b0ea2025c04281030a0e013402b8051003200ec604807f00b202cc03d80450d1201e40e2806321b243a44ff8a0113f216b42d389971252183434d91f920da197432d84ad063604f4002832907d6088c13681dc803701cc03d801f007601b4022802f0f62025c0428689133627fc4fc8a03138a24a446d80590016012c8e0801b0ba6008200dc045003e01b401787b1004a176c01c807f00023afc00d8064805b012403f401980e6025c020801880431164775401980e6000c00c873f012e00840b181cf0076121c37e819d005900860398045003e00e403580510046025c40380190e7e021403d868900da01e423a81c500c605941f9805f039227fc4db91e30172265c038805d027e00ec059805725be02340c3802080e31a242d786271bea132c38a85e10db60fac0db84c503ee022a035c097100e0064038806b007501c6039807b003e01b400c804d00ba025c04280450d1200e40e28165136e045a035c44d0af216a2033c28b0402478419281bf0ebd01261c3810f007100a6026873f0892))) (q (q (ReplayFast.packedGroup 4 0x1dc1f7804100fe1d1c02b8003006603ec7618433241600b2004c073003e00140008097002e0214185800a800b000404b87af000a0062000c747012e0004008881b26a2001c0138073003e00bc04b8009061601dc020807f002210cc0008463020218541f3846708ca201c0428747027208ec3d3804900b6004a008c01f012e00241858001004a201c3a380608013007c0398027000e00bc3d88097010a000402a80510d1e21a44fc8929100e00ec039801f00f6021491880590086350c09b804e8003025c403874700021dec01a91108003007c0038073004e071404b8885005e1ec4020800100fe00dc185807716ce0fbc89a8a01140a390c4718e771b1e16842c0806f001200cc1c08011018a0422004c02700e6007c40393110052010403f830b00ee0ba4324801d25aa002428f80e1086614042cf854708fa18946da81a706a601340974037804e01cc0038097010a00bc03d899b13f224a401d8073003e201c02385f50a9e012c44780430a6600dc13086f28083025c40387471a4600ea016c073004e106403b4027803e0432006c807004e00940064021804a37940ac802100be1f340168eb4807300e40758237008900b6016804080c359240044055810a00943a3805f100e000c02d8d3300aa119c009405f804a1d1c40381990005) (ReplayFast.packedGroup 2 0x371c2d5805305e2275449187f3007e006a002c0970006000423180050019002603980d1000b000c0118001007216a4018803d089a18e461a8eed0162005407b8664800700ec0008097002e201c04287470052003c00180f501c61de2001c01f00e6001c04b8005010a000400b800b100e4c4401481c50012)) (q (ReplayFast.packedGroup 1 0x1a3c00280190f5e3ad4434815f13fe28044fc8a05126e390c49488e3001201dc006810105d210cc232881b08ce11fc701857b02d201743c985a51b46) (ReplayFast.packedGroup 0 0x15800700e6009c05d804100fe00040018097110a0214403802100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h107 h115 h116 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u115 Z2839 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3877,Z863,Z863⟩,Z1499,Z2165⟩,⟨⟨(R u71 Z311 71),(R (R Z3207 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3956,Z1048,Z1048⟩,(R Z1613 u64 64),(R Z2328 u125 125)⟩,⟨⟨(R Z526 u107 107),Z3412,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1213,Z4024,Z1213,Z1213⟩,(R u115 Z1778 115),(R Z2433 u107 107)⟩,⟨⟨(R u70 Z677 70),Z3654,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,Z4093,Z1392,Z1392⟩,(R u7 Z1968 7),(R (R u115 Z2646 115) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3904,Z898,Z898⟩,Z1523,Z2231⟩,⟨⟨(R u65 Z396 65),Z3293,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,Z2346⟩,⟨⟨Z565,Z3469,Z565,Z565⟩,⟨(R (R Z1292 u25 25) u58 58),Z4041,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1834,Z2469⟩,⟨⟨(R u71 Z730 71),Z3718,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1413,Z4111,Z1413,Z1413⟩,Z2011,Z2739⟩⟩,⟨⟨⟨Z162,(R u121 Z2943 121),Z162,Z162⟩,⟨Z970,(R Z3920 u107 107),Z970,Z970⟩,Z1543,Z2263⟩,⟨⟨Z440,Z3309,Z440,Z440⟩,⟨(R u7 Z1129 7),Z3990,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1687,Z2371⟩,⟨⟨(R Z601 u5 5),Z3522,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4059,Z1322,Z1322⟩,Z1884,(R u121 Z2519 121)⟩,⟨⟨Z771,Z3764,Z771,Z771⟩,⟨(R Z1449 u25 25),(R Z4129 u107 107),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2051,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3103 u116 116) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z999 u116 116),Z3938,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1572,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z472,Z3337,Z472,Z472⟩,⟨Z1172,Z4008,Z1172,Z1172⟩,Z1725,Z2389⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1376,Z4076,Z1376,Z1376⟩,(R u6 Z1925 6),Z2573⟩,⟨⟨(R u65 Z824 65),Z3831,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1478 u125 125),(R Z4148 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2138 u41 41) u58 58),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u115 Z2844 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3881,Z876,Z876⟩,Z1509,(R Z2169 u122 122)⟩,⟨⟨Z315,(R (R Z3235 u61 61) u64 64),Z315,Z315⟩,⟨(R Z1056 u69 69),(R Z3960 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1617,Z2332⟩,⟨⟨Z534,Z3424,Z534,Z534⟩,⟨(R u121 Z1251 121),Z4029,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1800,Z2444⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1400,Z4098,Z1400,Z1400⟩,(R u7 Z1978 7),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2887,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3908,Z926,Z926⟩,Z1529,Z2235⟩,⟨⟨(R u65 Z405 65),Z3297,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3978,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,Z2357⟩,⟨⟨Z569,Z3479,Z569,Z569⟩,⟨Z1296,Z4046,Z1296,Z1296⟩,Z1847,Z2473⟩,⟨⟨Z745,Z3733,Z745,Z745⟩,⟨Z1417,Z4115,Z1417,Z1417⟩,Z2022,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z189,(R u59 (R u57 Z3002 57) 59),Z189,Z189⟩,⟨Z975,Z3924,Z975,Z975⟩,Z1549,Z2267⟩,⟨⟨Z450,Z3315,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3994,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1701,Z2377⟩,⟨⟨Z612,Z3546,Z612,Z612⟩,⟨Z1353,Z4063,Z1353,Z1353⟩,Z1892,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z778,Z3782,Z778,Z778⟩,⟨Z1455,Z4133,Z1455,Z1455⟩,Z2061,Z2783⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1003 u116 116),Z3944,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1578,Z2306⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨Z1181,Z4012,Z1181,Z1181⟩,Z1733,Z2394⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1380,(R Z4080 u107 107),Z1380,Z1380⟩,(R u70 Z1940 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z832 65),Z3859,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1482,Z4152,Z1482,Z1482⟩,(R Z2143 u58 58),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u115 Z2849 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3886,Z884,Z884⟩,Z1513,Z2223⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3257,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3964,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1622,Z2336⟩,⟨⟨Z552,Z3434,Z552,Z552⟩,⟨(R u121 Z1258 121),Z4033,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1823,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1405,Z4102,Z1405,Z1405⟩,(R u71 Z1994 71),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u115 Z933 115),Z3912,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1533,Z2239⟩,⟨⟨(R u65 Z412 65),Z3301,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z577,Z3498,Z577,Z577⟩,⟨Z1307,Z4050,Z1307,Z1307⟩,(R Z1851 u116 116),Z2480⟩,⟨⟨Z752,Z3746,Z752,Z752⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,Z2033,Z2764⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u59 (R u57 Z3015 57) 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,(R Z3930 u53 53),Z979,Z979⟩,Z1563,(R Z2271 u107 107)⟩,⟨⟨Z457,Z3320,Z457,Z457⟩,⟨(R u71 Z1152 71),Z3998,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1710,Z2381⟩,⟨⟨Z619,Z3568,Z619,Z619⟩,⟨Z1362,(R Z4067 u107 107),Z1362,Z1362⟩,(R Z1902 u69 69),Z2541⟩,⟨⟨Z789,Z3820,Z789,Z789⟩,⟨Z1460,Z4138,Z1460,Z1460⟩,(R u121 Z2098 121),Z2787⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3183 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3948,Z1032,Z1032⟩,Z1585,Z2313⟩,⟨⟨Z496,Z3375,Z496,Z496⟩,⟨Z1196,Z4016,Z1196,Z1196⟩,Z1743,Z2412⟩,⟨⟨(R u70 Z661 70),Z3618,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1384,(R Z4085 u53 53),Z1384,Z1384⟩,(R u70 Z1947 70),(R u115 Z2632 115)⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,⟨Z1486,(R Z4161 u53 53),Z1486,Z1486⟩,Z2148,Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2865,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3900,Z894,Z894⟩,Z1518,Z2227⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,(R Z3970 u53 53),Z1079,Z1079⟩,Z1627,Z2341⟩,⟨⟨Z560,Z3441,Z560,Z560⟩,⟨Z1269,Z4037,Z1269,Z1269⟩,Z1827,Z2464⟩,⟨⟨(R u71 Z723 71),Z3712,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1409,Z4106,Z1409,Z1409⟩,(R u71 Z2002 71),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z942 115),Z3916,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1537,Z2243⟩,⟨⟨Z431,Z3305,Z431,Z431⟩,⟨(R u7 Z1122 7),Z3986,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1681 65),Z2366⟩,⟨⟨Z584,Z3512,Z584,Z584⟩,⟨(R Z1318 u122 122),Z4054,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R (R Z1875 u5 5) u53 53),Z2485⟩,⟨⟨Z761,Z3760,Z761,Z761⟩,⟨Z1427,(R Z4124 u107 107),Z1427,Z1427⟩,Z2043,Z2768⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3934,Z988,Z988⟩,Z1567,Z2280⟩,⟨⟨Z466,Z3328,Z466,Z466⟩,⟨Z1158,Z4002,Z1158,Z1158⟩,Z1720,Z2385⟩,⟨⟨(R Z628 u69 69),Z3574,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1372 u123 123),(R Z4072 u53 53),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1918 6),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,Z4143,Z1468,Z1468⟩,(R Z2112 u107 107),Z2792⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3200,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3952,Z1039,Z1039⟩,(R Z1609 u64 64),(R Z2323 u125 125)⟩,⟨⟨Z512,Z3382,Z512,Z512⟩,⟨Z1204,Z4020,Z1204,Z1204⟩,Z1751,Z2424⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1388,Z4089,Z1388,Z1388⟩,Z1952,(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z854,Z3873,Z854,Z854⟩,⟨Z1492,Z4165,Z1492,Z1492⟩,Z2156,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3878,Z868,Z868⟩,Z1500,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z312 71),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3957,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2329⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨Z1214,Z4025,Z1214,Z1214⟩,(R u115 Z1784 115),(R Z2434 u107 107)⟩,⟨⟨(R u70 Z679 70),Z3656,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1393,Z4094,Z1393,Z1393⟩,(R u7 Z1973 7),Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3905,Z899,Z899⟩,Z1525,Z2232⟩,⟨⟨(R u65 Z399 65),Z3294,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,Z2348⟩,⟨⟨Z566,Z3470,Z566,Z566⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4043 u53 53),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1836,Z2470⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1414,Z4112,Z1414,Z1414⟩,Z2016,Z2745⟩⟩,⟨⟨⟨Z163,(R u121 Z2944 121),Z163,Z163⟩,⟨Z972,Z3921,Z972,Z972⟩,Z1544,Z2264⟩,⟨⟨Z442,Z3310,Z442,Z442⟩,⟨(R u7 Z1130 7),Z3991,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,Z2372⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1343 u25 25),Z4060,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1886,(R u121 Z2522 121)⟩,⟨⟨Z772,Z3776,Z772,Z772⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4130 u107 107),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,Z2780⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3104 u116 116) u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1000 u116 116),Z3940,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1573,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z473,Z3339,Z473,Z473⟩,⟨Z1174,Z4009,Z1174,Z1174⟩,Z1727,Z2390⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1377,Z4077,Z1377,Z1377⟩,Z1926,Z2577⟩,⟨⟨(R u65 Z826 65),Z3832,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1479 u125 125),Z4149,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2140 u41 41) u58 58),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u115 Z2845 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3882,Z878,Z878⟩,Z1510,(R u59 Z2180 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3245,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1618,Z2333⟩,⟨⟨Z540,Z3427,Z540,Z540⟩,⟨(R u121 Z1252 121),Z4030,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1801,Z2450⟩,⟨⟨(R u7 Z694 7),Z3674,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1402,Z4099,Z1402,Z1402⟩,(R u71 Z1988 71),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2888,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u115 Z928 115),Z3909,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1530,Z2236⟩,⟨⟨(R u65 Z408 65),Z3298,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z3979,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z574,Z3483,Z574,Z574⟩,⟨Z1301,Z4047,Z1301,Z1301⟩,(R Z1848 u116 116),Z2475⟩,⟨⟨Z746,Z3735,Z746,Z746⟩,⟨Z1418,Z4116,Z1418,Z1418⟩,Z2023,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z190,(R u59 (R u57 Z3003 57) 59),Z190,Z190⟩,⟨Z976,Z3925,Z976,Z976⟩,Z1550,Z2268⟩,⟨⟨Z451,Z3316,Z451,Z451⟩,⟨(R u71 Z1146 71),(R Z3995 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1704,Z2378⟩,⟨⟨Z613,Z3563,Z613,Z613⟩,⟨Z1354,Z4064,Z1354,Z1354⟩,Z1895,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z784,Z3783,Z784,Z784⟩,⟨Z1456,(R Z4135 u53 53),Z1456,Z1456⟩,Z2062,Z2784⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3945,Z1004,Z1004⟩,Z1579,Z2307⟩,⟨⟨Z481,Z3353,Z481,Z481⟩,⟨Z1184,Z4013,Z1184,Z1184⟩,Z1736,Z2395⟩,⟨⟨(R u6 Z650 6),Z3615,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1381,Z4081,Z1381,Z1381⟩,(R u70 Z1941 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z835 65),Z3860,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1483,(R Z4158 u53 53),Z1483,Z1483⟩,Z2144,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u115 Z2850 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3896,Z886,Z886⟩,Z1514,Z2224⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3965,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,Z2337⟩,⟨⟨Z553,Z3436,Z553,Z553⟩,⟨(R u121 Z1260 121),Z4034,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1824,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3707,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,(R Z4103 u107 107),Z1406,Z1406⟩,(R u71 Z1997 71),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2906 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3913,Z935,Z935⟩,Z1534,Z2240⟩,⟨⟨Z417,Z3302,Z417,Z417⟩,⟨(R u7 Z1113 7),Z3983,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1675 65),Z2362⟩,⟨⟨Z578,Z3508,Z578,Z578⟩,⟨Z1309,Z4051,Z1309,Z1309⟩,Z1852,Z2482⟩,⟨⟨Z755,Z3756,Z755,Z755⟩,⟨Z1422,Z4121,Z1422,Z1422⟩,Z2034,Z2765⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z3931,Z982,Z982⟩,Z1564,(R Z2272 u107 107)⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨(R u71 Z1153 71),Z3999,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1715,Z2382⟩,⟨⟨Z622,Z3569,Z622,Z622⟩,⟨Z1365,Z4068,Z1365,Z1365⟩,(R Z1903 u69 69),Z2557⟩,⟨⟨Z790,Z3823,Z790,Z790⟩,⟨Z1462,Z4139,Z1462,Z1462⟩,(R u121 Z2100 121),Z2788⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3949,Z1034,Z1034⟩,Z1586,Z2315⟩,⟨⟨Z501,Z3376,Z501,Z501⟩,⟨Z1198,Z4017,Z1198,Z1198⟩,Z1744,Z2416⟩,⟨⟨(R u70 Z664 70),Z3619,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1385,Z4086,Z1385,Z1385⟩,(R u70 Z1949 70),(R u115 Z2633 115)⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,Z2150,(R (R Z2832 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2871,Z35,Z35⟩,⟨Z895,Z3901,Z895,Z895⟩,Z1519,Z2228⟩,⟨⟨Z368,(R (R Z3263 u123 123) u125 125),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,Z2342⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,⟨Z1283,(R Z4038 u107 107),Z1283,Z1283⟩,Z1829,Z2466⟩,⟨⟨(R u71 Z726 71),Z3713,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,(R Z4108 u53 53),Z1410,Z1410⟩,(R u71 Z2003 71),Z2732⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2910 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z3917,Z945,Z945⟩,Z1538,Z2260⟩,⟨⟨Z433,Z3306,Z433,Z433⟩,⟨(R u7 Z1124 7),Z3987,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1682 65),Z2367⟩,⟨⟨Z590,Z3514,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4055,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1880,Z2486⟩,⟨⟨Z766,Z3761,Z766,Z766⟩,⟨Z1428,(R Z4125 u107 107),Z1428,Z1428⟩,Z2045,Z2770⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z989,Z3935,Z989,Z989⟩,Z1569,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z468,Z3331,Z468,Z468⟩,⟨Z1163,(R Z4005 u53 53),Z1163,Z1163⟩,Z1721,Z2386⟩,⟨⟨(R Z631 u69 69),Z3575,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1373 u123 123),Z4073,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1920 6),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1471,Z4144,Z1471,Z1471⟩,Z2117,Z2793⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3204,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3953,Z1041,Z1041⟩,(R Z1610 u64 64),(R Z2325 u125 125)⟩,⟨⟨(R Z522 u107 107),Z3384,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1207,Z4021,Z1207,Z1207⟩,(R Z1769 u51 51),(R Z2429 u107 107)⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,Z4090,Z1389,Z1389⟩,Z1958,(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z856,Z3874,Z856,Z856⟩,⟨Z1494,Z4166,Z1494,Z1494⟩,Z2158,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3879,Z873,Z873⟩,Z1506,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3958,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,Z2330⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,⟨(R u121 Z1246 121),(R Z4027 u53 53),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1794 u107 107),Z2435⟩,⟨⟨Z682,Z3658,Z682,Z682⟩,⟨Z1394,Z4095,Z1394,Z1394⟩,(R u7 Z1974 7),Z2659⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z921 u51 51),Z3906,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1526,Z2233⟩,⟨⟨(R u65 Z402 65),Z3295,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,Z2351⟩,⟨⟨Z567,Z3471,Z567,Z567⟩,⟨(R (R Z1294 u25 25) u58 58),Z4044,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1840,Z2471⟩,⟨⟨Z735,Z3721,Z735,Z735⟩,⟨Z1415,(R Z4113 u107 107),Z1415,Z1415⟩,Z2017,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z187,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z187,Z187⟩,⟨Z973,Z3922,Z973,Z973⟩,Z1545,Z2265⟩,⟨⟨Z443,Z3311,Z443,Z443⟩,⟨(R u71 Z1139 71),Z3992,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,Z2374⟩,⟨⟨Z609,Z3531,Z609,Z609⟩,⟨Z1349,Z4061,Z1349,Z1349⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨Z775,Z3778,Z775,Z775⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4131 u107 107),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,Z2781⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1001 u116 116),Z3942,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1575,Z2303⟩,⟨⟨Z474,Z3341,Z474,Z474⟩,⟨Z1176,Z4010,Z1176,Z1176⟩,Z1730,Z2392⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4078,Z1378,Z1378⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨(R u65 Z828 65),Z3854,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1480 u125 125),Z4150,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2141 u41 41) u58 58),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3883,Z880,Z880⟩,Z1511,Z2188⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3246,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,Z2334⟩,⟨⟨Z550,Z3432,Z550,Z550⟩,⟨(R u121 Z1255 121),Z4031,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1820,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1403,Z4100,Z1403,Z1403⟩,(R u71 Z1991 71),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2889,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z3910,Z929,Z929⟩,Z1531,Z2237⟩,⟨⟨(R u65 Z409 65),Z3299,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3980,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,⟨Z1303,Z4048,Z1303,Z1303⟩,(R Z1849 u116 116),Z2477⟩,⟨⟨Z749,Z3737,Z749,Z749⟩,⟨Z1419,(R Z4118 u53 53),Z1419,Z1419⟩,Z2025,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u59 (R u57 Z3011 57) 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,Z3926,Z977,Z977⟩,Z1561,Z2269⟩,⟨⟨Z453,Z3317,Z453,Z453⟩,⟨(R u71 Z1148 71),(R Z3996 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1705,Z2379⟩,⟨⟨Z616,Z3564,Z616,Z616⟩,⟨Z1356,Z4065,Z1356,Z1356⟩,(R Z1900 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z786,Z3816,Z786,Z786⟩,⟨Z1457,Z4136,Z1457,Z1457⟩,Z2063,Z2785⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1009,Z3946,Z1009,Z1009⟩,Z1581,Z2309⟩,⟨⟨Z484,Z3372,Z484,Z484⟩,⟨Z1193,Z4014,Z1193,Z1193⟩,Z1741,Z2410⟩,⟨⟨(R u6 Z651 6),Z3616,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1382,Z4082,Z1382,Z1382⟩,(R u70 Z1944 70),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3861,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1484,(R Z4159 u53 53),Z1484,Z1484⟩,Z2145,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3897,Z889,Z889⟩,Z1516,Z2225⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3966,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1625,Z2339⟩,⟨⟨Z556,Z3437,Z556,Z556⟩,⟨(R u121 Z1261 121),Z4035,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1825,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3708,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z4104,Z1407,Z1407⟩,(R u71 Z1999 71),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2907 u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z937 115),Z3914,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1535,Z2241⟩,⟨⟨Z421,Z3303,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1676 65),Z2363⟩,⟨⟨Z579,Z3509,Z579,Z579⟩,⟨Z1312,Z4052,Z1312,Z1312⟩,Z1854,Z2483⟩,⟨⟨Z758,Z3758,Z758,Z758⟩,⟨Z1423,Z4122,Z1423,Z1423⟩,Z2038,Z2766⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3078 u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,Z3932,Z983,Z983⟩,Z1565,(R Z2274 u107 107)⟩,⟨⟨Z460,Z3324,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4000,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1716,Z2383⟩,⟨⟨Z625,Z3570,Z625,Z625⟩,⟨(R Z1370 u123 123),Z4069,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1909 6),Z2560⟩,⟨⟨Z791,Z3825,Z791,Z791⟩,⟨Z1465,Z4140,Z1465,Z1465⟩,(R u121 Z2107 121),Z2790⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3198,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3950,Z1035,Z1035⟩,Z1587,Z2317⟩,⟨⟨Z503,Z3378,Z503,Z503⟩,⟨Z1200,Z4018,Z1200,Z1200⟩,Z1745,Z2418⟩,⟨⟨(R u70 Z667 70),Z3620,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1386,Z4087,Z1386,Z1386⟩,(R u70 Z1950 70),(R u115 Z2636 115)⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,Z2152,(R u115 Z2833 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2880 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3902,Z896,Z896⟩,Z1520,Z2229⟩,⟨⟨(R u1 Z370 1),Z3291,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,Z2343⟩,⟨⟨Z563,Z3445,Z563,Z563⟩,⟨Z1286,Z4039,Z1286,Z1286⟩,Z1830,Z2467⟩,⟨⟨(R u71 Z727 71),Z3715,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1411,Z4109,Z1411,Z1411⟩,(R u71 Z2004 71),Z2733⟩⟩,⟨⟨⟨Z141,(R Z2911 u116 116),Z141,Z141⟩,⟨Z951,Z3918,Z951,Z951⟩,Z1539,Z2261⟩,⟨⟨Z434,Z3307,Z434,Z434⟩,⟨(R u7 Z1126 7),Z3988,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1684 65),Z2368⟩,⟨⟨Z596,Z3515,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4056,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1881,Z2487⟩,⟨⟨Z768,Z3762,Z768,Z768⟩,⟨Z1431,(R (R Z4127 u53 53) u107 107),Z1431,Z1431⟩,Z2048,Z2771⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3101 u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z3936,Z991,Z991⟩,Z1570,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z469,Z3333,Z469,Z469⟩,⟨Z1168,(R Z4006 u53 53),Z1168,Z1168⟩,Z1722,Z2387⟩,⟨⟨(R Z632 u69 69),Z3583,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1374 u123 123),Z4074,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1923 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3829,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1476 u125 125),Z4145,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2128,Z2794⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3205 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3954,Z1043,Z1043⟩,(R Z1611 u64 64),(R Z2326 u125 125)⟩,⟨⟨(R Z524 u107 107),Z3386,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1210,(R Z4022 u107 107),Z1210,Z1210⟩,Z1773,(R Z2430 u107 107)⟩,⟨⟨(R u70 Z674 70),Z3644,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1390,Z4091,Z1390,Z1390⟩,(R u7 Z1962 7),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨Z858,Z3875,Z858,Z858⟩,⟨Z1496,Z4167,Z1496,Z1496⟩,Z2161,(R u115 Z2837 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u115 Z2843 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3880,Z875,Z875⟩,Z1508,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u59 Z3228 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),(R Z3959 u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,Z2331⟩,⟨⟨Z533,Z3422,Z533,Z533⟩,⟨(R u121 Z1249 121),Z4028,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,Z2439⟩,⟨⟨Z686,Z3660,Z686,Z686⟩,⟨Z1395,(R Z4097 u53 53),Z1395,Z1395⟩,(R u7 Z1976 7),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3907,Z925,Z925⟩,Z1528,Z2234⟩,⟨⟨(R u65 Z403 65),Z3296,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3977,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,Z2356⟩,⟨⟨Z568,Z3472,Z568,Z568⟩,⟨(R Z1295 u58 58),Z4045,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1846 u116 116),Z2472⟩,⟨⟨Z739,Z3724,Z739,Z739⟩,⟨Z1416,Z4114,Z1416,Z1416⟩,Z2019,(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z188,(R u59 (R u57 Z3000 57) 59),Z188,Z188⟩,⟨Z974,Z3923,Z974,Z974⟩,Z1547,Z2266⟩,⟨⟨Z446,Z3314,Z446,Z446⟩,⟨(R u71 Z1142 71),Z3993,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1696,Z2376⟩,⟨⟨Z610,Z3545,Z610,Z610⟩,⟨Z1350,Z4062,Z1350,Z1350⟩,Z1890,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z777,Z3780,Z777,Z777⟩,⟨(R (R Z1453 u25 25) u61 61),Z4132,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2060,Z2782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3178,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1002 u116 116),Z3943,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1576,Z2304⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨Z1178,Z4011,Z1178,Z1178⟩,Z1731,Z2393⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1379,Z4079,Z1379,Z1379⟩,(R u70 Z1938 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3858,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,(R (R Z2142 u41 41) u58 58),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3885,Z882,Z882⟩,Z1512,(R Z2192 u41 41)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3247,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z3963,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1621,Z2335⟩,⟨⟨Z551,Z3433,Z551,Z551⟩,⟨(R u121 Z1257 121),Z4032,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1821,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3690,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1404,Z4101,Z1404,Z1404⟩,(R u71 Z1993 71),Z2664⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z931 115),Z3911,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1532,Z2238⟩,⟨⟨(R u65 Z411 65),Z3300,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3981,Z1105,Z1105⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z576,Z3495,Z576,Z576⟩,⟨Z1306,Z4049,Z1306,Z1306⟩,(R Z1850 u116 116),Z2479⟩,⟨⟨Z751,Z3739,Z751,Z751⟩,⟨Z1420,Z4119,Z1420,Z1420⟩,Z2028,Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u59 (R u57 Z3012 57) 59),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,(R Z3929 u53 53),Z978,Z978⟩,Z1562,(R Z2270 u107 107)⟩,⟨⟨Z454,Z3318,Z454,Z454⟩,⟨(R u71 Z1150 71),Z3997,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1707,Z2380⟩,⟨⟨Z618,Z3566,Z618,Z618⟩,⟨Z1360,Z4066,Z1360,Z1360⟩,(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z787,Z3817,Z787,Z787⟩,⟨Z1459,Z4137,Z1459,Z1459⟩,(R u121 Z2096 121),Z2786⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3182 u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3947,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1584,Z2311⟩,⟨⟨Z495,Z3373,Z495,Z495⟩,⟨Z1194,Z4015,Z1194,Z1194⟩,Z1742,Z2411⟩,⟨⟨(R u6 Z653 6),Z3617,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1383,Z4083,Z1383,Z1383⟩,(R u70 Z1946 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z840,Z3862,Z840,Z840⟩,⟨Z1485,(R Z4160 u53 53),Z1485,Z1485⟩,Z2147,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3898,Z892,Z892⟩,Z1517,Z2226⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),(R Z3969 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1626,Z2340⟩,⟨⟨Z557,Z3439,Z557,Z557⟩,⟨Z1263,Z4036,Z1263,Z1263⟩,Z1826,Z2462⟩,⟨⟨(R u71 Z721 71),Z3710,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1408,Z4105,Z1408,Z1408⟩,(R u71 Z2000 71),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2908 u116 116),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z939 115),Z3915,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1536,Z2242⟩,⟨⟨Z425,Z3304,Z425,Z425⟩,⟨(R u7 Z1120 7),Z3985,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨Z580,Z3510,Z580,Z580⟩,⟨(R Z1317 u122 122),(R Z4053 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1863,Z2484⟩,⟨⟨Z760,Z3759,Z760,Z760⟩,⟨Z1425,(R Z4123 u107 107),Z1425,Z1425⟩,Z2042,Z2767⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3097,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,Z3933,Z985,Z985⟩,Z1566,Z2276⟩,⟨⟨Z463,Z3327,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4001,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1718,Z2384⟩,⟨⟨(R Z627 u69 69),Z3572,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1371 u123 123),Z4070,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1912 6),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z792,Z3826,Z792,Z792⟩,⟨Z1466,(R Z4142 u53 53),Z1466,Z1466⟩,(R u121 Z2109 121),Z2791⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3199,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3951,Z1037,Z1037⟩,Z1608,Z2320⟩,⟨⟨Z506,Z3380,Z506,Z506⟩,⟨Z1202,Z4019,Z1202,Z1202⟩,Z1746,Z2422⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1387,Z4088,Z1387,Z1387⟩,(R u70 Z1951 70),(R u115 Z2639 115)⟩,⟨⟨Z850,Z3868,Z850,Z850⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,Z2154,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2881 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3903,Z897,Z897⟩,Z1522,Z2230⟩,⟨⟨(R u1 Z373 1),Z3292,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,Z2345⟩,⟨⟨Z564,Z3446,Z564,Z564⟩,⟨(R (R Z1291 u25 25) u58 58),Z4040,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1832,Z2468⟩,⟨⟨(R u71 Z729 71),Z3716,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1412,Z4110,Z1412,Z1412⟩,Z2005,Z2736⟩⟩,⟨⟨⟨Z161,(R u121 Z2942 121),Z161,Z161⟩,⟨Z952,(R Z3919 u107 107),Z952,Z952⟩,Z1541,Z2262⟩,⟨⟨Z437,Z3308,Z437,Z437⟩,⟨(R u7 Z1127 7),Z3989,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1685 65),Z2369⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4058 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1883,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z769,Z3763,Z769,Z769⟩,⟨Z1442,(R Z4128 u107 107),Z1442,Z1442⟩,Z2049,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3937,Z998,Z998⟩,Z1571,(R Z2300 u61 61)⟩,⟨⟨Z471,Z3335,Z471,Z471⟩,⟨Z1170,Z4007,Z1170,Z1170⟩,Z1724,Z2388⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,⟨Z1375,Z4075,Z1375,Z1375⟩,(R u6 Z1924 6),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3830,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1477 u125 125),Z4146,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2135,Z2796⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3206 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3955,Z1045,Z1045⟩,(R Z1612 u64 64),(R Z2327 u125 125)⟩,⟨⟨(R Z525 u107 107),Z3390,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1212,Z4023,Z1212,Z1212⟩,(R u115 Z1775 115),(R Z2431 u107 107)⟩,⟨⟨(R u70 Z676 70),Z3653,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1391,(R Z4092 u107 107),Z1391,Z1391⟩,(R u7 Z1967 7),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z860,Z3876,Z860,Z860⟩,Z1497,(R Z2164 u122 122),(R u115 Z2838 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
