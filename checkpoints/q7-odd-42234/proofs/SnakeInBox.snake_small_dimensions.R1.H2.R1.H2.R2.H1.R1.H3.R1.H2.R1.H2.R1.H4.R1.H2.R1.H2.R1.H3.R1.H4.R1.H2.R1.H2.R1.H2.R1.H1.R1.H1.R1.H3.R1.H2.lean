import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2439041 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 1785946) (lf 17314627618) (lf 17314627618)) (lf 136351858458792) (lf 16711885013) (lf 140203773485287)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 1144019871287689390) (lf 14967087321) (lf 136904768684216)) (node (lf 127005338427555) (lf 127007083520195) (lf 131407143297191) (lf 3293455)) (node (lf 11745452199) (lf 7449862223) (lf 131407411765419) (lf 3457383))) (node (node (node (lf 1695903) (lf 136351925076026) (lf 1695903) (lf 1695903)) (lf 105015911211163) (lf 122610245066955) (lf 132507192107241)) (node (lf 999903581619609754) (lf 869299194305118368) (lf 1859683) (lf 16980476092)) (node (lf 128105521160357) (lf 119311039013061) (lf 66527500754985) (lf 3473717)) (node (lf 132504104607917) (lf 14027448521) (lf 62129722662989) (lf 3252619))) (node (node (node (lf 117110136283283) (lf 126457259802696) (lf 117110136283283) (lf 117110136283283)) (lf 95509714830349899919622172) (lf 68725718556701) (lf 1007715)) (node (lf 11476983971) (lf 46734143692867) (lf 15772442819) (lf 1148553160883421374)) (node (lf 129205167038635) (lf 120410416455883) (lf 136905372803303) (lf 3162443)) (node (lf 33538661834789) (lf 14698569923) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 102814874558611) (lf 128657491050586) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 16980353181) (lf 1040503)) (node (lf 99517413531813) (lf 117111747322053) (lf 1062977070778040516) (lf 3350935)) (node (lf 11879686309) (lf 7315497029) (lf 9150666052579048063176) (lf 3490135)) (node (lf 1515577) (lf 972894631594852500) (lf 61030076833871) (lf 1474612)))) (node (node (node (node (lf 13020446866) (lf 1966192) (lf 13020446866) (lf 13020446866)) (lf 34638576115755) (lf 1794139) (lf 140203773485231)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 1581121) (lf 14967054497) (lf 8389615675)) (node (lf 126455515504802) (lf 126457260597442) (lf 9076843046387410583718) (lf 3162395)) (node (lf 16040452263) (lf 16040730831) (lf 1071986469458493610) (lf 3441003))) (node (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (lf 846779546229620890) (lf 999920078253867210) (lf 132507191877809)) (node (lf 10805829789) (lf 5033730115) (lf 7181492323) (lf 2089087)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 62129454227497) (lf 3391803)) (node (lf 1080969475564880040) (lf 16174948553) (lf 68726792429613) (lf 3473785))) (node (node (node (lf 116560313360530) (lf 138551887888456) (lf 116560313360530) (lf 116560313360530)) (lf 139101174472891) (lf 14832853197) (lf 13651140118577370775602)) (node (lf 29139809902627) (lf 55531042021443) (lf 57731139018789) (lf 8523817073)) (node (lf 129205167022243) (lf 129207314784459) (lf 136904835915945) (lf 3211601)) (node (lf 11363464594523139899412) (lf 51132995625029) (lf 139104127590573) (lf 102265856147496))) (node (node (node (lf 120407194820755) (lf 139652607492186) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808193998979228) (lf 1826911) (lf 17114783975)) (node (lf 810742502202319010) (lf 954875284611965122) (lf 1062977070777794724) (lf 3547567)) (node (lf 15906218149) (lf 14027432133) (lf 9150666052579047833768) (lf 3342685)) (node (lf 3825639465) (lf 1777753) (lf 69826438291535) (lf 116560312827956)))) (node (node (node (node (lf 1638537) (lf 105565599039546) (lf 1638537) (lf 1638537)) (lf 94905178115550791936065562) (lf 104576584825608357357961290) (lf 9372026984762366017710)) (node (node (lf 14832607389) (lf 139654620758136) (lf 14832607389) (lf 14832607389)) (lf 106115691389105) (lf 14832771233) (lf 8255266907)) (node (lf 89464347826477860678582280) (lf 99135754527527676485877828) (lf 62129454243941) (lf 3424553)) (node (lf 11216124835161333678124) (lf 14966972615) (lf 62129722712165) (lf 3441009))) (node (node (node (lf 945853788618653843) (lf 128655746220096) (lf 945853788618653843) (lf 945853788618653843)) (lf 68723839311931) (lf 999919527894007962) (lf 132506789224625)) (node (lf 1335331) (lf 14161584323) (lf 7181459491) (lf 140204310388959)) (node (lf 1400875) (lf 8560262142083443753096) (lf 66528037642313) (lf 3350935)) (node (lf 3959840803) (lf 6107603027) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 466977) (lf 126458065109076) (lf 466977) (lf 466977)) (lf 139100906021037) (lf 139103053766869) (lf 1859795)) (node (lf 55528357437477) (lf 55531042086981) (lf 13134568226422339960868) (lf 8389599297)) (node (lf 1053944579064422562) (lf 129207314768067) (lf 132506789388457) (lf 3424597)) (node (lf 103916265447573) (lf 119311307530389) (lf 9298240007368015970476) (lf 119858042454056))) (node (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405487) (lf 14967070927) (lf 136905775456473)) (node (lf 1026919682631073957) (lf 1026937276964864197) (lf 108203214755541699262988326) (lf 3195149)) (node (lf 3288719399) (lf 15906480325) (lf 109412288176133265261609034) (lf 3391845)) (node (lf 66524816023593) (lf 8120901705) (lf 140203907735787) (lf 131953475846196)))) (node (node (node (node (lf 1679533) (lf 125356808634426) (lf 1679533) (lf 1679533)) (lf 103916399648923) (lf 122610379350219) (lf 9372022478413690945710)) (node (lf 14966595743) (lf 106115557171361) (lf 122060556402848) (lf 8389501021)) (node (lf 101716705222823) (lf 114912455614661) (lf 66528037642343) (lf 3309873)) (node (lf 132503030849705) (lf 1712209) (lf 59930565189677) (lf 3424627))) (node (node (node (lf 5704687637) (lf 139650862661696) (lf 5704687637) (lf 5704687637)) (lf 68723570860077) (lf 51133398294557) (lf 1085498367650955440)) (node (lf 3422904355) (lf 14161633475) (lf 15369789603) (lf 140204243271902)) (node (lf 102816082665643) (lf 58829979607107) (lf 132506789404901) (lf 3375433)) (node (lf 12550824099) (lf 6107586627) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472885) (lf 14832804045) (lf 2023543)) (node (lf 125905424130211) (lf 125907571876035) (lf 125909316706469) (lf 3187075)) (node (lf 11879686315) (lf 1053962173398212802) (lf 136905372803273) (lf 3359063)) (node (lf 846777897163571348) (lf 121510330671253) (lf 62129856929895) (lf 131952670539816))) (node (node (node (lf 6241361941) (lf 131956831289446) (lf 6241361941) (lf 6241361941)) (lf 140200686117023) (lf 17114587295) (lf 136905708339416)) (node (lf 1324083581899038754) (lf 56630151028807) (lf 131407277777063) (lf 3326221)) (node (lf 11879702699) (lf 5436465223) (lf 109412288176132714901618730) (lf 3539301)) (node (lf 136902151184565) (lf 5973385289) (lf 132507192058063) (lf 1523770))))) (node (node (node (node (node (lf 1335443) (lf 1867876) (lf 1335443) (lf 1335443)) (lf 136352328261800) (lf 136903762026697) (lf 131407411994831)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 1144019871287689374) (lf 14967087313) (lf 8523849851)) (node (lf 95668787273890) (lf 127007486189767) (lf 9076870068535266394310) (lf 3326223)) (node (lf 12819226795) (lf 14027448523) (lf 129207851638955) (lf 3506535))) (node (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 855787295844221098) (lf 122610245066907) (lf 132507192107217)) (node (lf 1318945) (lf 869299194305052832) (lf 6913040483) (lf 16980345020)) (node (lf 101716705222793) (lf 128107132035269) (lf 57731273269289) (lf 3506485)) (node (lf 132504104607913) (lf 16174948559) (lf 62129722662957) (lf 3375481))) (node (node (node (lf 117110136348821) (lf 128656283091016) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187765) (lf 12839492372788972978204) (lf 811091)) (node (lf 12013854883) (lf 55530236715075) (lf 15772442787) (lf 8523849849)) (node (lf 102816082649251) (lf 129206509478091) (lf 132506789404873) (lf 3195211)) (node (lf 11363464596172608782372) (lf 14698569875) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 120407060603027) (lf 131956025983066) (lf 120407060603027) (lf 120407060603027)) (lf 7084401006900703232156) (lf 139103053717709) (lf 974951)) (node (lf 125905692598437) (lf 125907840344261) (lf 1062977070778040484) (lf 3416479)) (node (lf 12685025453) (lf 13758980293) (lf 9150666052579048063144) (lf 3359067)) (node (lf 35737953542185) (lf 990909030104334484) (lf 61030076833839) (lf 102266661453876)))) (node (node (node (node (lf 4899282953) (lf 2031736) (lf 4899282953) (lf 4899282953)) (lf 94905178124558541550665770) (lf 52233044189259) (lf 140203773452495)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 106115691421881) (lf 14966988961) (lf 8523833451)) (node (lf 1384489) (lf 126457663258823) (lf 9076870068535266164902) (lf 3490077)) (node (lf 16040583343) (lf 13893198023) (lf 1062978719843958954) (lf 3457387))) (node (node (node (lf 14161191059) (lf 119859653066816) (lf 14161191059) (lf 14161191059)) (lf 855786745484361882) (lf 999920078253867162) (lf 132507057856721)) (node (lf 12953329823) (lf 97322144410151951708749891) (lf 6913024067) (lf 8523735135)) (node (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 66527500738633) (lf 3440955)) (node (lf 1466419) (lf 1080978823360118984) (lf 132507057873125) (lf 3506553))) (node (node (node (lf 116560313417877) (lf 139651399532616) (lf 116560313417877) (lf 116560313417877)) (lf 103916399665325) (lf 16980353243) (lf 2023651)) (node (lf 55528088969251) (lf 46734412161093) (lf 13134568226422340206660) (lf 8523817025)) (node (lf 837765199746654370) (lf 120410416439491) (lf 128108608430249) (lf 3342673)) (node (lf 11363464596172608667668) (lf 12544200349672429731908) (lf 9298240007368016167116) (lf 105564391079976))) (node (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 6376087631) (lf 139654621749478)) (node (lf 1026915284316102818) (lf 1026932878649893058) (lf 1892455) (lf 3383707)) (node (lf 15906349229) (lf 14832771277) (lf 9150666052578913616040) (lf 3318163)) (node (lf 66524279119913) (lf 5973385289) (lf 69826438291503) (lf 125356405981236)))) (node (node (node (node (lf 147339658756124) (lf 109963645616186) (lf 147339658756124) (lf 147339658756124)) (lf 94905178124557991190806554) (lf 104576584825608357357961242) (lf 8855513644349823500462)) (node (node (lf 8117414157133615939732) (lf 139654889193596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691389089) (lf 14564335777) (lf 8255266875)) (node (lf 89464347826477860678565896) (lf 99135754527523827993837576) (lf 66527500755045) (lf 3457321)) (node (lf 106114751783085) (lf 16040714439) (lf 68727060930667) (lf 3482023))) (node (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 33539064504365) (lf 1810525) (lf 1085498367919587536)) (node (lf 2617548835) (lf 15235326147) (lf 15504023779) (lf 140204310388927)) (node (lf 58827831877675) (lf 1663051) (lf 66528037642281) (lf 3547567)) (node (lf 12550840499) (lf 5704933443) (lf 139104127639781) (lf 3375485))) (node (node (node (lf 466953) (lf 128657088397396) (lf 466953) (lf 466953)) (lf 139100906021021) (lf 121510733455517) (lf 1859763)) (node (lf 55528894308389) (lf 11953868503918762827842) (lf 128108474425541) (lf 8389533761)) (node (lf 1417261) (lf 981897982156300482) (lf 136904835899593) (lf 3473749)) (node (lf 101716973625493) (lf 121510330785941) (lf 9298226494919463764140) (lf 125355600674856))) (node (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 106115691405471) (lf 17114587355) (lf 136905775456441)) (node (lf 1368103) (lf 1630279) (lf 108203214782563847118569510) (lf 3244301)) (node (lf 7449485359) (lf 15906611405) (lf 109412288176133265261609002) (lf 3424613)) (node (lf 8120705081) (lf 729161) (lf 132507192090831) (lf 136351522422836)))) (node (node (node (node (lf 13691617436) (lf 126456320278586) (lf 13691617436) (lf 13691617436)) (lf 103916399583387) (lf 122610379350171) (lf 1974385)) (node (lf 12819095707) (lf 106115288670369) (lf 122060556337312) (lf 14020088513050138345532)) (node (lf 128104984289447) (lf 128106595147973) (lf 62129454243913) (lf 3375413)) (node (lf 132504104607919) (lf 1513271052884099148) (lf 68726792478797) (lf 3473779))) (node (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860061) (lf 68725718605901) (lf 1085497268139327664)) (node (lf 11208532131) (lf 15235375299) (lf 15772475619) (lf 140204243271870)) (node (lf 129204361732267) (lf 12175256455500821782594) (lf 136904835916005) (lf 3408201)) (node (lf 12550824083) (lf 14698586323) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 155037179543579) (lf 139652204838996) (lf 155037179543579) (lf 155037179543579)) (lf 139101174472877) (lf 16980353237) (lf 8121147495)) (node (lf 99517413499043) (lf 117111747289283) (lf 130307766132933) (lf 3195139)) (node (lf 11611234469) (lf 5436448843) (lf 136905372803241) (lf 3408215)) (node (lf 828761849185206420) (lf 990910679573217476) (lf 69826572574827) (lf 136350717116456))) (node (node (node (lf 6241624093) (lf 136354877866086) (lf 6241624093) (lf 6241624093)) (lf 140200551866543) (lf 140202699612367) (lf 136905708339384)) (node (lf 96218610196643) (lf 6912811079) (lf 135805324288199) (lf 3162383)) (node (lf 11879702695) (lf 7449747535) (lf 131407546245323) (lf 3359079)) (node (lf 136901614280873) (lf 8120901717) (lf 132507192058031) (lf 1572928))))) (node (node (node (node (node (lf 1597587) (lf 1884262) (lf 1597587) (lf 1597587)) (lf 1531963) (lf 16711885001) (lf 131407411994799)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 1144019871287591070) (lf 14967087265) (lf 8389615723)) (node (lf 126455112851618) (lf 127007486173379) (lf 9076870068535266394278) (lf 3408153)) (node (lf 16040452267) (lf 14027448519) (lf 1071986469458690250) (lf 3359083))) (node (node (node (lf 13825851550) (lf 139650460008506) (lf 13825851550) (lf 13825851550)) (lf 855787295844221082) (lf 122610245001371) (lf 132507192074449)) (node (lf 4362346525) (lf 869299194036617376) (lf 7181475939) (lf 139104060407996)) (node (lf 6789194545579406164104) (lf 128107668906181) (lf 66528037642341) (lf 3522869)) (node (lf 864788446912544936) (lf 14027432137) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 98966516703378) (lf 131954818023496) (lf 98966516703378) (lf 98966516703378)) (lf 106115557187757) (lf 12839492372788570325020) (lf 811059)) (node (lf 8338730055520019054755) (lf 46734412128323) (lf 8634112179769926238370) (lf 8523849841)) (node (lf 129204361715875) (lf 120410282221763) (lf 132506789404841) (lf 3244363)) (node (lf 11363464596172608782356) (lf 981901281160872082) (lf 139104396091565) (lf 98967321215016))) (node (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401632412) (lf 139103053717661) (lf 17114800375)) (node (lf 125906229469349) (lf 125908377215173) (lf 1044961022799544484) (lf 3482023)) (node (lf 15906250925) (lf 14832738507) (lf 8855486620552901755048) (lf 3391835)) (node (lf 4362543157) (lf 990910679573102740) (lf 69826438324303) (lf 105565196386356)))) (node (node (node (node (lf 145140367032329) (lf 2064508) (lf 145140367032329) (lf 145140367032329)) (lf 94905178124558541550665754) (lf 51133398278171) (lf 140203773452463)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 106115691421873) (lf 14832836817) (lf 8523833435)) (node (lf 31338833174537) (lf 126457663250626) (lf 9076870067985174806694) (lf 3227943)) (node (lf 8781505959783715651750) (lf 14966972619) (lf 1071985919098699946) (lf 3285391))) (node (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 999920078253801626) (lf 132507057856689)) (node (lf 12953329821) (lf 13356277955) (lf 6913024035) (lf 8523604031)) (node (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 66527500738601) (lf 3522875)) (node (lf 3959857203) (lf 1728595) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 172041) (lf 119860995244116) (lf 172041) (lf 172041)) (lf 103916399665309) (lf 14832853149) (lf 2023635)) (node (lf 55528894275619) (lf 55530505183301) (lf 13134568226422340206628) (lf 8523751489)) (node (lf 1053937981860438178) (lf 129206509461699) (lf 136905372803301) (lf 3375445)) (node (lf 101716973740197) (lf 12544200349672429731860) (lf 9298240007368016167084) (lf 109962437656616))) (node (node (node (lf 120409073868947) (lf 128658162139236) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 8523604059) (lf 2039929)) (node (lf 1026919682362613922) (lf 1026937276696404162) (lf 108203214782563847118798918) (lf 3211529)) (node (lf 8707709976289488486564) (lf 15906513101) (lf 1925227) (lf 3514795)) (node (lf 8120639541) (lf 8120901717) (lf 110621361578709332299202606) (lf 126455917625396)))) (node (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 105016045559979) (lf 104576584816600607743361050) (lf 9372026984762365821102)) (node (lf 10805829787) (lf 106115691323553) (lf 122060556402896) (lf 8255135803)) (node (lf 97318121824421) (lf 99135754527527676485877768) (lf 57731273498697) (lf 3522857)) (node (lf 132503030849709) (lf 16040845519) (lf 68726792478821) (lf 3359091))) (node (node (node (lf 3557007381) (lf 136352327729216) (lf 3557007381) (lf 3557007381)) (lf 33539064504349) (lf 51133398294605) (lf 1085498367919587504)) (node (lf 2885984291) (lf 13624729795) (lf 15772459235) (lf 140204310257855)) (node (lf 58827831894059) (lf 58829979623499) (lf 62129453998121) (lf 3490115)) (node (lf 12148170915) (lf 745555) (lf 130307900350669) (lf 3391869))) (node (node (node (lf 10330573028833030733832) (lf 131955623329876) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 106115557138605) (lf 139103053766861) (lf 1728691)) (node (lf 55528894341157) (lf 112713432342723) (lf 128108474425509) (lf 8121098305)) (node (lf 4094009387) (lf 1053955576194228418) (lf 136904835899561) (lf 3490133)) (node (lf 103915996881045) (lf 121510599237829) (lf 9298240007367613317292) (lf 126455112319016))) (node (node (node (lf 6241394717) (lf 139653278580836) (lf 6241394717) (lf 6241394717)) (lf 140200686117051) (lf 14967070879) (lf 136905775325369)) (node (lf 56627600613411) (lf 4899528771) (lf 135805726957799) (lf 3260685)) (node (lf 3154468903) (lf 8707854109071898132676) (lf 109411845445267746617638954) (lf 3457381)) (node (lf 8120639529) (lf 991321) (lf 132507192090799) (lf 138550545711156)))) (node (node (node (node (lf 18120032302) (lf 128655343566906) (lf 18120032302) (lf 18120032302)) (lf 105015911276715) (lf 121510733439179) (lf 62129856946257)) (node (lf 14966579355) (lf 7121298999747529801888) (lf 122060287901856) (lf 139104127525053)) (node (lf 128105521160359) (lf 110514274869385) (lf 62129454243881) (lf 3391797)) (node (lf 106114751766697) (lf 14027448525) (lf 68726792478765) (lf 3506547))) (node (node (node (lf 99516339626131) (lf 119860189937736) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311925) (lf 68725718605853) (lf 974947)) (node (lf 11476967587) (lf 8338874188302428700867) (lf 15504007363) (lf 140204243140798)) (node (lf 102815948431523) (lf 12175328513094859710530) (lf 128108608659657) (lf 3457353)) (node (lf 837768498751226002) (lf 14295916739) (lf 139104396091621) (lf 3359103))) (node (node (node (lf 102815008792731) (lf 125358956118106) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 14832803997) (lf 991351)) (node (lf 125905692565667) (lf 125907840311491) (lf 130307766132901) (lf 3219847)) (node (lf 12684992683) (lf 5436448837) (lf 132506789159081) (lf 3424599)) (node (lf 846776247694688404) (lf 8117540287063797563540) (lf 69826572574823) (lf 138549740404776))) (node (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 140202699612319) (lf 136905708208312)) (node (lf 127004935774371) (lf 6912794691) (lf 135805324288167) (lf 3211535)) (node (lf 12819243183) (lf 5302214727) (lf 131407546245291) (lf 3408231)) (node (lf 136902151184553) (lf 8120901705) (lf 140203907735759) (lf 1638472))))) (node (node (node (node (node (lf 1597603) (lf 1917034) (lf 1597603) (lf 1597603)) (lf 34638710399019) (lf 136354006204616) (lf 140203773485263)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 1144019321196232862) (lf 14967054545) (lf 8389615707)) (node (lf 126455515512999) (lf 113263121064130) (lf 8781695141208057757862) (lf 3490073)) (node (lf 12819226791) (lf 14966989007) (lf 1071986469458690218) (lf 3391851))) (node (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 855787295844155546) (lf 120410684874907) (lf 132507192074417)) (node (lf 106113677910173) (lf 869298094524989600) (lf 6778806307) (lf 139104060407996)) (node (lf 8560118009301034123428) (lf 128107668971721) (lf 62129454227529) (lf 3359035)) (node (lf 1080961229026328744) (lf 16174948557) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 116558702747794) (lf 136352864600136) (lf 116558702747794) (lf 116558702747794)) (lf 106115557187741) (lf 14832853205) (lf 679987)) (node (lf 1351717) (lf 55530505150531) (lf 1876069) (lf 8523849793)) (node (lf 129205167055019) (lf 129206375243971) (lf 136904835915977) (lf 3178833)) (node (lf 11363446580124630417428) (lf 1744981) (lf 139104127590605) (lf 1376296))) (node (node (node (lf 102815008776339) (lf 138553095848026) (lf 102815008776339) (lf 102815008776339)) (lf 9298010295745849426076) (lf 9298154428528259072156) (lf 16712130791)) (node (lf 125906229502117) (lf 125908377247941) (lf 1062975421309026468) (lf 3514795)) (node (lf 12684992677) (lf 15906480331) (lf 9150634525732254580904) (lf 3277149)) (node (lf 66524816023605) (lf 12618104422856315781190) (lf 69826438324271) (lf 109963242962996)))) (node (node (node (node (lf 1376393) (lf 2080894) (lf 1376393) (lf 1376393)) (lf 94905178124558541550600218) (lf 52232909840411) (lf 9372026984762366017742)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 106115691421857) (lf 14832836769) (lf 8523833403)) (node (lf 89464347826474012186542088) (lf 1646665) (lf 1908841) (lf 3375401)) (node (lf 62126769446953) (lf 16040714443) (lf 1941613) (lf 3309935))) (node (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 35738222026805) (lf 990912328639266970) (lf 132507057660081)) (node (lf 105563922088092) (lf 13624713411) (lf 7181459523) (lf 115457101795695841518534718)) (node (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 57731139051561) (lf 3277117)) (node (lf 3557187619) (lf 696403) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 466965) (lf 125358553464916) (lf 466965) (lf 466965)) (lf 139100906021045) (lf 121510733455565) (lf 2023603)) (node (lf 29140078370853) (lf 55531042054213) (lf 13134550210374361710628) (lf 8389599345)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 132506789388489) (lf 3391829)) (node (lf 99517816152213) (lf 12544182333624451366932) (lf 8855504637150434525356) (lf 116559507521576))) (node (node (node (lf 837756402579759250) (lf 131956697071716) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705583) (lf 8523604047) (lf 13872496543862660726840)) (node (lf 1026919682631049378) (lf 1026937276964839618) (lf 108203214782563847118798886) (lf 3178765)) (node (lf 1433647) (lf 14832738501) (lf 58830516477995) (lf 3375461)) (node (lf 4362543145) (lf 729173) (lf 132507192090855) (lf 128654940913716)))) (node (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 105016045559963) (lf 104576584825607806998102042) (lf 9372026984762097385646)) (node (lf 12819112095) (lf 106115557171377) (lf 999920078052524192) (lf 2072701)) (node (lf 101716168335525) (lf 99135754527527676485861384) (lf 57731273498665) (lf 3244337)) (node (lf 106114751783081) (lf 8781650092566125297862) (lf 59930565189709) (lf 3391859))) (node (node (node (lf 5704491029) (lf 138551351017536) (lf 5704491029) (lf 5704491029)) (lf 68723570860085) (lf 68725718605909) (lf 1085498367919390896)) (node (lf 3422871587) (lf 14161600707) (lf 15369789635) (lf 140203773386943)) (node (lf 58827831861283) (lf 58829979639883) (lf 66527500509225) (lf 3227973)) (node (lf 12148170899) (lf 680003) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 139103053766813) (lf 135255098540210)) (node (lf 99517145063587) (lf 117111478853827) (lf 130307497681093) (lf 3162371)) (node (lf 7315365933) (lf 1053962173398221003) (lf 128108474212521) (lf 3539285)) (node (lf 846777897163571364) (lf 119311307415701) (lf 1957999) (lf 128654135607336))) (node (node (node (lf 4093878293) (lf 128658296356966) (lf 4093878293) (lf 4093878293)) (lf 140200686117039) (lf 17114587343) (lf 136904835801273)) (node (lf 56628003282983) (lf 5302198343) (lf 131407277777095) (lf 3293453)) (node (lf 7449468967) (lf 5436465227) (lf 109412288176133265261412394) (lf 3506533)) (node (lf 106115288703145) (lf 66526426865737) (lf 140203907735783) (lf 139650057355316)))) (node (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 105015911276699) (lf 121510733439131) (lf 111225344864161882050265136)) (node (lf 14966841503) (lf 869299194305118384) (lf 120960776274080) (lf 16980476124)) (node (lf 101716705222821) (lf 128107668906183) (lf 66527500755017) (lf 3424565)) (node (lf 132503030833321) (lf 132505178595533) (lf 68727060930661) (lf 3539315))) (node (node (node (lf 117108525670547) (lf 125357748158536) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 68725718556749) (lf 974899)) (node (lf 12013838499) (lf 1613893) (lf 15504007331) (lf 140203706269886)) (node (lf 129204227498147) (lf 12175328519692063703115) (lf 128108608659625) (lf 3490121)) (node (lf 1482805) (lf 14295916691) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 120407194837147) (lf 126458467762266) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 16980353229) (lf 8523800679)) (node (lf 125906229436579) (lf 125908377182403) (lf 128108474179749) (lf 3227907)) (node (lf 15906218155) (lf 6241755205) (lf 136904835670185) (lf 3473751)) (node (lf 846777897163456660) (lf 990910679573217428) (lf 69826438324327) (lf 139649252048936))) (node (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 864796144299262110) (lf 1144036915530023070) (lf 1121531562716496056)) (node (lf 127005338443943) (lf 6912860231) (lf 128108608413863) (lf 3244303)) (node (lf 16040468655) (lf 7449731143) (lf 130307900137643) (lf 3424615)) (node (lf 105565532881064) (lf 14564368585) (lf 140203907735727) (lf 1736788))))))
set_option maxRecDepth 524288 in
private def p2439041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e251cc1db03ae023402347af89461eba51bc55b0df51e5e3cb8648929325241894a358bfe09ec35d4a33833217fc31c4a318a9a13a2517c1ad0ff123ce16788f3099623143cd4a2581a628944f84a2d800a001c5064a2b885610b415c83549453128c2528876944f020c2174a259232070a511c2af06a9288627689770995287e046894693cf19244f383e6943b06b40e14a118cc6284250dc2370f721a6a3a8c7a70ea11dce3d387728b07160c1154a1981ca049250bc02d00dd2856251859f1379284e2fb89fe94230f9c2768a0f8f021d7a506c1bd0cad2536333894c941714ec2824a0985e60f9a489c6671225281e0db8656940b0d4c2c5491b8966039429f84e48eab1d5448d81c494071644500c4a509991bfe37f801c93ff19a435c49fd800a01b44ec49fb880219f24fcc5d913ef12a427649f584d61aea4f9c04103b927c606988f493df163c26549ed8ef61d324f5c039038d1dfe3d3877e936b0fec01c89b50cdd27a625d858493cf1d6c3db87969183198c1d782fb059e0f9c46083ca92f725ec4eb49e5831e04424f1c433093527861d783ca92c3258426649df8cce19ea4eec5d70d711bee0fd867a8db31b6437d801c93b7112c35149d986aa10c24ebc3af07992756262865693a7177c27649d18bbe13ba4e7c2cd0995273616182f50625272e2c7869e939312942cb82d10995271e2a0867a8dfb1bf400e4713806a071236ec0390e251b6e36e86da938b163c47a46ef8dde004a4e1c1e1117d27061d78039079926fe29589bd859e132a4ddc527007226e648f84ca936f0bec1f349b58f561b9c1e647af859e132c3ba83ca8c7f04cc09b84130822016419c8335116118f631e80d30c7e2464266463f8c7e00e406981e9038d1d063d7874093670abc1b182ee93630eec215492d935e24842e1892c935f1a8c3508465128d256e1d3895a9243097449049ad86da0da427049ab8bf6040428249a99352117c2e3869e935324d44d3c69f0d42118449049a586e6006c23085d293470dbc17449a186de0bba4c8c99113421f34294883e934314d429387d2933f17ec31c4991932221ba4ccc9950b8e17244cc499d896613924cdc9950b8a170c4ccc8bd0036265e12e86a2932b1a7c350825b1179264e0f4800b00a92646422852f0fb1263e4c688410a5e1f524c6c5150a2e1f3245ec4571179262e12c81d893130c0c281498785b213924c2c1990c71260e31d817f0c6526060ce812e8e7b1e4c39e497f8e9e1e92487c16700351ef648784ec8dd71dbc2ee86eb0f7a1aba4bec5f111b51d763d3875c92f723041f347598f7e1d624bcc18f022525de3bd876e92eb192c4b9c0e50aa2138a1cec39d06e925c62e2825f0d4125be17d84ec92db12d432b496b81ca154425a85ab09c525a61ec81dc928307dc4a0492983ee24a2381c1b30486075a370c01d0dc21c0a4b3c23704192596036822a92c716fc00d47ad84b21a8a38ac7ad021e1ba637487148e231e9c3884961922e1dba4afc91f11ed257617284e092b716fc31d49598b7a1a824a3c5c3128d255e1d48638921f243c3c14955894613b24a9c4a309e1254630586b8929f061c012494d8a8219e24a5c1f90cf91c763db871c92931cec3b8c7b70ee1251e2e2801a8e0f1db438349458ab219e2384c7af0e11250e0d982249283068c152493f8bfa0e8c31b493d85ce006a389c3af079d1b9637287129277192438d87bf0f2924e61a78430926f0b6c1ed49358b92006a499c549126307f433d492f8bee1aea496c4630d3d1ed63db87b4925709d4452492983460a9a491c3bb1245249e1a88430924b118400d4923888e10aa392c6e90e49248612d801a8dcf1b9c3aa491f879e1dd63ba87930ea524763aa891b8eda1c8a3a7c7b70e9d24664628720922f1efc3de42f985f213b248ac73d0f261ea2386c7a10e191c9e3758726922714ec33c49118f56243e189873f8dce1cfa486c5b30d41242e20186788cb7196c337490985fe0f9c1c084ec920f100433c490587ce1abc3ae87a70f85240e32e866e920307e433d48ff8cc60ed423582ff07cd23f621984109193232438e48fb84b21a8247cc1ad046e070a3bdc7bf0ef523de16784ce91eb128c26648f38d220ec432448cf86ca233a478c4e509c60dc42e0801a91df1394271837105d123b61c988dc91d718341c9802491d305242c648e7894a16442b948e581fa152428448e38bde1632470c6670cad237e25285950ae11e163df878491bb062c01248db8cca1ae22bcc4a50af123661b3815f0035235e0a1822a91ab0d9c21748d38852234632686bc919f0d9c34f48cd8272089a465c5fd0d7123263db87a48f031e4c3c0489f913e0002463c06d085523163728774918323043ac48af819a22ba461c6690976195a36dc6db00011b8e371874f07992306375874c917f00e40e248af8002035445748bd88aa006a45dc253115122e62c3858d02d60d9c00d48b78cca1af237ec6fd0de3004c36e86f08daf1b6436b8000916b13041a8858a916700ec458c001115f004c36b87af0ddd22b633286ba8e8f1d043d7874691571bac17d877b09d922a62dd85b90035229e1a7847b085122960d982430449228e33184ec91430d2c15e489f803a1b6c3d886fc913b1bf400e489b85660abc2c2489983ce1fea44bc7fb03e21f1a44ac3f10ff9) (q (ReplayFast.packedGroup 6 0xf7a103c76f040e1e144734b7d8a52280e0698a0296f324741e749a9935211844cb4add95ba11845bc4b7b918a1bd249ac5c712692de656e8a4304b7096c4924b7788b61a8a087c113021e05c40c84b7589521d8a597c0130e95105e20b841100b210d44584235835a08d45974b738b22132a5b8c039079d2dbe1ff844707762cca0b9c4ed0c860f9a088c17302ee044207ac4ad01ea13ba5b6c2af16d70d8c1754b6996820f8a5b3c2fb06212d7617a8b5c96cb00cc1f14737896615a2169c73705a52d8e11b8b5e96c3138c273855305d12d7e0f488be96bb0edc1f34b5b8cce20125acc3b50ec52d5e1d783e696ab2aac2174b5388062cca5a1cb4308512d462d584e0969f1b6c59d4b4d89ce2d2e3c6858a9693220c2528870968f130c32b4b4580160c4a5a1c09d085d2d06040802700892cfe2d986a6967b16cc2734713835a08d43894b3b84de227259cc5a90ed92cde2518517099d2cd617284e896670b941ed40c9819222c2598c2df07b52cbe01d81c8965b1e0437a42c58db20b1444e4b0588a21a7c35183bb160a0a0a595c6ef05921b5a594c6670a192c9e25287ee964b1fc42ee87ec964700dc02a4b218d461a842e488bc858b1bbc16286da963f0cec3a1c74311390dfe1bf83e6963b1dbc58dc3af0df12c66060814a8eab1d544eb405b80b608321d9c7a50e3a27aa162c3b3058a0f2a268c2cf09a12c5e43785db10d92c5622b89969627130c09f8586962306b411a803b03892c3e04c82a2961b12d42db84e69617002c18b4b09896614e42714b0584ba24844678371085e2c141f142838d461a7c141842a934f2b7422a8457134d290e45486a0944f1144351869f02d60eec5218a270b66171c00d8083011a10bc1f18b07871a288a513c4510d461a7c0b583bb1486289c046801b119e10bc582c0271555289e0b583bb08a20f7c1f1840306e20bac00d82af144d2c0e2f78502846707ac0d68232960324640e34aff8a6e20fa57ec4af07721d8a57dc4e509c205a407442338466033c0e14af9947e1a7a57bc2bf018e267257ac103000e02ec4774af385f62842578c393060d2bbe259853b0cce140a576c4b309c11bf613786fc95d72b944414ae98cce2b9e2a3867895cb2b742328463134f22a44d34ae381ee03d444f4ae1835a1d8a56fc66110b52b7634f86a315b709744544ad985a20f2a3a2c33d00021d1256bc4a30ec5079e56b81f103ce1f1256bc7cb03d61f9256ac7c703d61f823cdc22f0f352b4e347868d102d2b4609d8588959f0e1c1c8832e959b05244b14acb8086095c0ec4ac983ea1f1a563c8070b2a200a562c1f50016044a561c5cd00362b0617384e6957f06140c480c4957b04042864abb94de161255cc023071a2ade2c6879502952ad6344868510392ace1c8838d05792746254865f13a12ac632f880495532aa4557c8870b2a21d2556c5d90ae12aae04e806e9553221c5518874954f28a4552c59509952a8e25284ca952b2a54440859510dd2a8626181b50cad2a7e344868310492a761de84c10cad2a6e25e8502953314a42998870952f07640ef81b501d52a562c9859f10d92a4e40187a70fc12a461f0808f07b52a3e0db83bf0cad1e8622787a0951b1a1c3448816944b069c0b288e582b2161a460c2af05b61eda3dfc01700dd1ede2c287950ba91ec6273878d817a1e323d3c0d311f11e8620c84530f2a006a3cfc1db03b2059c075479d87760d441a4841905d60f6a3cdc1ad03c61e6606981c28f2f0d4415e467f8806154c33f47958b0a057c2c6478d82b603a23b6c0d111e91dae28b8a248ecb0fac46047318cce2392009c731002500763b5801c8dbf1e3436f40018f4200023a1c7b10e851c063d387008ec71edc3cb47618f6e1d92394c7b70e511be63df86f88e671efc3b1472d8e661cb2155c76d055501f63b6807c8e6b1db43b046498f3e1922385c79d0c911c063cc86488df31e5432446f58f361922155c735055501f6385807c803b1c0400e40138df2004a379c6f300251b7e37a801280031b7c00048e9898623a231fc6930c7d23ce25288f29443128c51047af8a2a1eba484c6631211285628d8a14936b07b44da49fd878627f2526c511149924be334892e9263155449849f18a2e27c24d5c4bf135524ce333893291c712ec47148e5897e239246fc68511bd2a2e0fc870294af07dc52b4a2386c6288a544c5550cfd2a1e1a78428950b09244ed4a83880e1252540c635071218ea53fc165054d1e4e15685088f171e4c3c54a7d81e60bcc284471f8f4e1c7a3c3c7b70f0d29ee03f82a094f319a435d4a778272063253ac2e309d129ce04e822494e30e9c24d4a6f8b5e16c400d4a6d82be05324fbc2fb13ed1bde009876b0ded29ae23683b507cd29a6249863a94cf18d41b6863894cb02b415147378f421cda531c2490d41298606180c10445297e32984b5097205341114a5d82b6088a52dc6010d8129660a4822294af03943814a55815601ac0504a5387320ca2528c5550cf5293e1da884c92c708ac1118083117117362e089628b97172c00c85cc949b128c32f85dd09dd292e13687fa949319844074a478cc221fa522c017002a173a521c3bb08a21a8c4d88283885205ac04188cf00350a06141801f050129060c2814c947f1194231801a924b117c4924a3d802e00641314a3b8cca) (ReplayFast.packedGroup 6 0x2ce2671c51b114526f625289bc98ab17ec62a49d787da275a55ec4bf157932062618c8093f719944fd48af8c0222ba649c665101d2c660c08b1889af135c6494c31817a30c2670c3950d79337e369882e99bb1b4c43c4cdb8da61fea66cc09f0d7126264c4802491d7182c475894f0a11335e12486a299ab1e9438e8a1c895712ac17e84ec99a7000c06f8a388f271e4c1744b4585f62d12668c4ab15c50ae615c8352999f000c0224ccd8a9a2402665c6690cad33260618102998f02f40754cc5849e1a9a661c03303bd33060a48586997f09d435d4cbd8006030c05d8a389977252c0224cb9800a011265bcbc117660cba65ac4a309dd32ce05d80ea996316b434f4caf876a11b44db48c185be2302656c43f05960f2a655c53b0cf50e0614280c104550dfe1c0837e918f0f0c4634ca981be0772653c53512f3002c0f789788ddb011c0ee40758786011a02ac3510851003636d80750dda003402a4ca58a4e26e2651c51b095231a2650c06d0451327e1f88af2993b0ebc5794c9b85660bba4dec52713793266036842e992f0bec5104c95875e31a2649c2b31875324653081028a17192c2854c8f865e2ecc1984c8d84621fe2645c1a30c69312629f8c489913093c0d98222983b19a460e4c878b2215c25b5c89b16d5321604789a3190700140234c818292162a63cc1db03ae023463c4c7f8366075c63ec24b049a006a63dc1b50972076c0eb84e309ca02341b88c7982d6006a63bc1b918eb06ec0044c738d8231c6325858698df193c112822b0122057400d4c6d8ef61d640b983e70bd2190c1db8bce82e71dec3ac817298d707ec00749c187de2702634c3f315e526f62c889bc98cf12e42734c658d8a203a631c3c318c30f040044c5f86e6024400d43b98772000262ecc5908c224944a38c5b84a21a8262cc6a30d3e094c4a343f787620fdc6174c27984e22a262bc3a907fe125262ac54518a703fc28249cf8b4e273a628c2790d79313e30682770d75313662588370d96224a625c6c30da220e255bc1b70976193c0da800903662adc1b382af056a140c2868103123631262a285d497930eec5e489b0805700ac0244c47811a0112622c7e70fe2146c17d8a11188717643f74c41864a268a61fc2cf137130f60488085044d30ee1b882ea98730d8c1a94c37810601ba61ac2e707c530ce22d869e9863056c0a54c2f8ec61e943374c2d810e0a8a615c08500e128660fb8a18985316ec4924c2784c21a8a457c4bb0cd214323b6c1d903ba07ec075433f85a20b2445742ab92120bf419f82aa86570ea42a1832a819723d43b680ca984b0344065c0cb1161072e1d783cf01a6308c16481c70396191403d84cd0002055c3794c23819a06bc0e34bd58ab22f52610c40515d1306601c8c18983f156c3404bdb897618145ed4c1d8c021aea60dc6230935306629782cf123e1c8a60bc51705f60b3c5a2423f845e06b43b54035847e00d40e5472381a61c8c32288f6982b0e8c3194c138c0e1ae2608c5f30b09303e2148c0d872a1612605c60708f61b02604c0391801301e183850c816702dc05981c2967b12d459e437986f20e6a602c2c11161300e3428b7498030ec421b83cc97ff15142824bfd83160a12067c14704f608aa064c0cf01912fee3d187590f521cf417d89b7062211a41cc849497f311a435c48c9919219ba3aac03907de1d525fbc67d0cf215540ff4bf58c9619e25f9c5590d011c8e069852f0e452fc6081850c8bcb179436c4bef8aa213a2264c70b0c921d8c37387250f4a0f3c0e384c90cdd1cbe1dd83e28483090436f872e8677076c14581dc85530aa419d4be587622f925f6c29309312fae32686b897d311f42144be788f21af2501c52914052f9601c891c97c7090c111407b80f601dc4eb4be1832e06325efc64f04ea2f7623986bc97b7051c2c34bd988ee232a5ebc1a3025d2de628189938a1217ec0814723859e23dc0e3864316f1028e17d800b0a1e00e41f783af0e421c6c391873d0eb21b9c3838315136e0f344c9839908d210cc051849a97ab101433c48a385f612a44514bd38a8e0c1a5e8c2750d792f3e57184f0979b11a435e4b2b85a22caa5e5c4a914212f261c6842e978f02bc24480970d7926de33189b6914717644514a0181aa28025e2c5b70b6a006a5e1c017002a174a507ca0f09e12f062ac8330977f0bf417f889e977b097c130801a97771a8434f84e30122243a5dcc25104a628fc00d83710d3d2ede51384510d461a7c128825306e2006a5b8c3af07de2dc25dac3a9065d2ece156830c97630ea424f4baf8c9e0894115815d04d12eb6112815d04552eae4a18229030629b25d4c0e509c5280e2528b7b14052e9e32281c28f3b0eec5bf8447168210ac3ce842e870f116c34f86a302d60e1c00d836d092a127c14c8ba5813202ba1c3c089011a0e1a5d1cb7b09952e860728b9f8b6e16d40eb81db011a006a581c4bb16052e7625381af0ec5247611b8437038a24741e64b9b87be0f84048893c9733137426f8374956f194c55b4b978bde14125cac2bf07b52e4e2de869e972311b442e4b8f83420a8a5c6c3b108252e2e0d08636919323240e24b898a4a1f4a5c3c6e70e1522fe0f288be870f116c1f283df093e1264326838706d219e419183aa970b0ebc3e74b8382d6098a5c0c31b055a0baa5bfc3bb088e))) (q (q (ReplayFast.packedGroup 6 0x5b40ce85689c1b11c470e8e0b1c19387e3318a469c1b137c25c8d7b0372001c1748e0d06c63204216860f044213e40624e1d800e38645e48e1d068210941c18e0905d5387670c83bb1c3711c42144e1988e2001c17682ef064a0da424a4e0190b6215436488569af706e4011800708f635ec70a86651c0212e42a984df0a76155432b810707760314174822106c610b2700c47b1af638543328e01077610a41c786b89c03001c23d82ef13660bb41b48e05064a380270bc663100935ee70b83411af5385e21682170d4d385613a8e139c22222c41b86d5111d38466a9880a9c1f1fd46a987f29c1b137c25c81b9000e0ba41b18369085a0e5c110830909fe0312705c3231c130c9424a4e078cba202a4a8c66912a1381621483bb05de0bb41b4831b072d380e23a8097092d380659184949bff0c841b482e89bfb019404682289a4b31f46924dfb830e0a126fcc4a5174537de43e843710bd37d617d83af06221cfc3854df3802e00641334df18a9e25726f7c1bb045537b60f0865d07f619ba02ac3c100a937ae07281f703bd37a63c3877c9bcf19740f6851f0cdd379607b85e309dd378e1b4836f093d27e625489f89b7f1a7c6df86a29bc30eec5e48a23085d377e22883bb16421a7c2d98935010602345e4842f14460f8a6eec6d50d9e20e44cc88929b7f1eb45de88390b8636fa6edc6370c6605e40ac8551034937663258abb14de2daa625cc4b106a1b1c4484d3787fe34da6ebc0d911dd375607081de9ba701644584dd1897e12f40044d37896614f469b4dcf8bfe1aea6e6c4770d71372e0cb812497ff17dc5ff4dc98756127a6e3c9210d493716367888c8c7b164431e4dc382fa18da591c395013e2372052c0a51645370641c8dbf8daa22326dec6390c6605940d24dbb8bee1afa6dcc089015d36de368887c86f314cc3ea431786260de418b4db5801e0cba6d9c01b05ce0f6a6d8c161034d36be1c283069a5f11d46974dad836e06d40044dab875e19844f34c3d86e630f4151808b0036057c1138223012a06ec2258070987b0dcc0b2801b010a30f411281790372069c2d6814c8bcf07f414f82a1033a022c00d45e58bce179264fc5df0952327a6d4c25704aa006a6d2cda50855369e1dd89b11b4b10a4032834900353686328858d0f2a2c620f9c1f30ff52e9624f8ba50929205e3498691102d36364d78d8d1b41368e201855914753686350869f1b3f118c5de4d9d96fa366e48c87a69b3307e44fd420f8426083c0d8823b047222c26cbc2590c9e075c35087ad02d20dcc2e74d9581b213926c9c45d14dd364606b81d69b1f1a8c34f8d8d8b862ef249dc79b094624ea578c50515e214226c2c64d1b0a17fc2fe8d8b804a2f9e13c8be69b13003c1944d87828a00926c2c64d17d61aec6c1c09f08ee09dc0124d818caa036c12f81dc9aff03040a78023157e2b0628685050a7a0c1a1e9c3d304be098456043d38caa07746bf83d3126a1a9a6bfc655008607726bec247048a006a6bdc6a71af3094c128801a9aef1a8c34f825312692b06328801b126a2b026bac64d0ca2182c36083910a1935ce17d89e69ae317cc2fa80249adf35bc3e9852110d535be289852d0fa930ae1148223013630aa6b6c4a30a26132a229c453089e006a6b5c16701dd35a625b84b90011359e5de86a11acb05a40ee4d6388f6358623e80249abf0dc41b983e29abb03945d484e506e231e26adc64b0c9a34da6acc499093a0dac1d54d5782d605a40ef4d559152161a6a9c6cf0da220ca539c09f14e535460c481029a9f116422e801a9a9b1b3441b48699a9a224c34388689a9b1a0c34688669a97162c2c28185029535066138d411a93097c4924d458b0a35142c44d478c961acc2c24d458986350e0c1814a9a83309c69fc4611485309e613869e9a7b20c43658882989b31344474d3b8d862b743fa4d398abe1a0269bc2e5166613842728a9106e634d60b4801a983f07f460f4d3387160ad41a94d31800e0d340a64d2f8692006c226805f085534b633385490a0934ae04380ae9a5314e42824d278a7a1412692c0650451348e2ef87ee9a4307cc3f24d1f8aba18ea68ec4a5185d346e04f849a9a3307d4337497f92fe19ba68bc58f073218ca65bccb71a2b048c0074d13812a126a688c3070a05343e1d584949a1b122c0568d0b94de18da684c095015d33d61678cf49a0f1d8c3e086ae9a0b0bec681c5df1441340602580308d330b3c1f583af094626dc34c875a954b12945524cff8fe21b143fb4cfd869e0d441834cfb859e0fac33083af09460bec28a86990eb61df44db86ab09d91a663b8874f09961a641e54cf98ab20ea42028bf3092a07f40078bc1065e0ab44d04cf7859e0bec67ac515144133ce149849c99e30ebc1f587ae99df0d941aa4a9395261f1a676c431085202140374ceb903e167c40c4ce98a2a14444224c438fe2310c3f64ce78d2227e659689f899cb182435d4ca38316184a553c1890049105e34a8416923b0ec448e4a018ada2a9a4e9c5991401184632f89d28a17020400d45078a16141a307c60f0046184220bc3b1082d1c8e2978722923b06b448e4c9f8a3e327a643c5d9194505ce3318172982f0fbc60b4be5835a2f92460c2b3118108fe2528c8683c7078c11f4afd8d222bf255cc39515712b1629b8ac493a712a44e94b398a2e) (ReplayFast.packedGroup 6 0x46c6f0806d1d1210a423482170d4e01941108e6304d60afc73f828517fa37ec0be8009055a0b5c16d82b3003605b46258b291492031c5aa850f101e203471a86c70f863a3273fc27b1cfd3a2615780089c5b1a7c6a68e63077638b47448e911b89348e69187ec9d1335347318e2d050e062c744817d1d163a3a74bc8711106223c423887b1a0b16546824e958d862032747c3bb1d1d3a4e43a889310962abc64b887e9d231004747c3df03523782746c6af1062177c4174e8b890e18da744cd4d0776008c743ca2308513a162868e67855a0c1a27ec6c309f9393644285df10f938b62398d4d1bc2026c0d483bb08520d8c1578e2c97e315243338bf09a9b046c7338d4d1366391c7268e8388e20092726c9b3118e31842144d4d9cce26cc08d818b030e09c413d817d18c610bc036821700121a946a648999132202a6a6c2b31cb20c6c15f8d4d1ca215642a1855d1c993536287863718962ca46a68e81910e2234554887f10961dbc3bd8ce29ccf046c73389b31c8e0a1c4d98e7f804a11ec63184289cfb0bec6d54e7b851e127a733c69f1ccd39e673c868f0d16207273cc8250d26221a73bc65d0cc2224273ac65d10f6197c4484e679366046c63184291cce11cc739c80f1ce339b44064e6f875e280a736c6c5101106a601381a89cd701fc0574e698da620a255acab510461a4c4424e6782fa062c72c86369cbf0f0c0044e5d8526127a72dc87510b6212c34c887e96e721cc4428b7311152aa655488928f7f0bb417880050f7d3966191836905e1390e0be818b1b522c6e1b4863686370c6c15682ec8237046c58d8e63004a390c72c8e5d1cb5396625c84df1cb1396e721811b1636398c012827b1bc2085c353827102fa062c0038e5b1ca2156431b836905d5396e7218b1b1bc2085c353811b1cc6009413d82711895390e08d8b1b1cc600940c1818b0776396c25c84df0b0e397c5118de10852390c04186a7080200940c5817d08e6121c732c6371b8b202c73286c31b89399644986c91115398e04f809b13613986056801a9cbf0eec00183df03523782724c30715792a5654a8e4910e5396e72d8e5d8986392a72dc01f16360eec00380031bc201bc0d480171c5b39041754b1b8236001c58d8e2d0972137c72a8e59004a01ac04f842d14460d240a482e90b0e14f42a786169cb306e40c38e578286031272ac27b1ca709f40124e2d9636046c00382ef05da005c1b483251c5a1252728c80f1a9b38746a6888a9c3b1b1470e4e49910a16444454e2d813e00941388ba49c0721e46bdc6cd105d310e449887510b62abc4dc4b559af6310a58dc00700062c6c32884d305de26cc00b8b5508512c6e08d8e4906460c9458d84df1c5a288c7258e030049393e54f868f1045392e0c581830b0d38b67218e2d013e00944a78183018a1954217807f093d38b6216805f004a253c0c180c50caa10a258dc11b1c920c8c18d8325000e0afc17789b31c8e005c721801900060094037818b085a1614725842f0c9a2af458d855f01e2252c1404e01912620e4369888c96371a7c514817d0316031c135850f1c5a18dc2b18e0101ae2c6a716ca9f188738b44494b1b963621cc43a86c310e12c6e70f8469099e1dbc48b8e4f0d5e310c5178b1a9c9f224c6e288909c9b18dc2b14e4b800601bc239842c9c93001c17682e90972137c00b83631c87390c723c09f013610b2721c003004a253c0378183085e195406241a9810201ba08dc1a9023638e20a7c015029d38e60108023050d046e71c83bb0352008c010800308f6229c2148bc906820e2c1c7806f002a0204041807f029e046c720c32507bd259e0d6896682370eec00382eb0972137c7218e4511b615a4720811a823b1fb43f78ce30fcd046e062811d02360a9c13f4e458cd2143406186569c8712e42a885391c42390632786b89c73001c71c834107060e34704ce0905d113be25484ee9c7f0ebc3ff4e3d875e215271cc1a908e238e271dc3af102938e60108007000610b471bc06f002e01fc17483250646125a706c65d0cc621ea626c47b085906a601181b9035231345e482211c1a12e426f85510a723882706cc4d077606a40038e0d0ab20bac1b18e1a9c6b28a43b9877f099e38c2719ca291c5d38c6436886b107e0bec3084e2f899e28043f780d30fad38362388e0c9c5b1a0c34588849c570a4431b4e0d835231345e482171c1a01941dd842906820e3c1c1801b0d4e2e2c6254e1990da177c4354e0d979201941dd80071c0a0d0417583250aba006c13a83df04062d0406d8c7e989b11c40d48e19000e153c17483630a72154426f84b90372008c21682211c41312e6258c4c9c0b11ec2fe8e0489fb220c5008870835306e401184fd1c1a2f241dd82211c4e06a4714c4b909be155471041a988e206a2681c1fb1b21291e54a888d10f222044378e25148e340a0d4c4fd1c1a0eec5e4821700ca0884003800308520d04175801b064a157c1ef81a901b601120d4c02302da06a454580449c4f12fc4704bcb911a21e44408e250bbe2f2a643c84911162214643887c9c4b21e417d88449c47212c4468887190e21fa523c65f148d28a6514886d095221aa710c1070189387644686c7106535ee3418685110d13f66bd81b90042387425c84df1c1a2f241dd82e505ce088410b80650cae031400d84fd1bf6)) (q (ReplayFast.packedGroup 6 0x3ac442c4eb390b63ac61fd828e967f05b459f8627072e0092757c27b04fa009423d85fd072d3a462a8855d05d5080e08d844704051bae04f86ea9ccb06e40764d458be2161a591c1b31645080e08d89a11346153c1018d4498830d3c30b4203823626844d1854f0aae14f426f80750a1e0dbc21982bf0896385c13a82031c22216444783ed15aa0a3a101c275040631fa20ec8bd043b0944590407582360dbc10e84d309be01d47258c411a8e1072620c0071cca085220ec11b088e046c20e821d1346153c6a2493987aa310220ec075043a134c08d89390839351e2238b609273106435b8584883b01d410e84d302360dbc10a844d088e006c4d18c41064624e41e1841d0b1604fc00449399d5a392c49c86571d22351a756c097093924e650b8939004908561e082149d230d3c01241f183e20a3a50cc6571542286210ac00506a2085203ac21d02363a4403a854d089639ca755c7df16be1fda03ace9100ea046c2258dc5013e3a9e2388483167e0092752c6cb0d9220ca74dc44d00353a4623980749d1b1d3c4f04a19836e002203ac11b00ea00141e08a189d0b215c42383eb10ae2084441887b0fe60ebc4f084a9035a2e1a731c08f0122077208ec11d0fe1370e442884910fa338c4454d4d9b5237aa03ac11b088e087426f84d302360dbc28789a318822d84191853d0a9e01d46a2c44b1b8901d62258074851f25fc4f0407586de2d842268d4500ea1bac0d4843114460e3c011827f093a1ae4149828f0c9e075c0254d458866383424e8e1305260a3c0ef880b101a2b4636788551c7a26d43f846b3872a009210ec21d02361acc20c8ad1013e111c1b789a11936001c6a246b38236111c359421d8236111c10e4b739b52076259fc18b1b852a1e250850d145128661578215842a10c2375c0210136288c218421d8236112c08d836f05e2268472c89b3057e087450c809f1d0611a455a826b0a1e35342ac8547101e28a45248e6d11162dcc375887c9433046c359c9b31342001410a83c1086108760028215078211cc2184215810a026c037411b82361acc5438a1909a6392c10a821d05be398c7418ea8842b2cfc1288253042a006c1b1858a843b087404f86b31432134c7258e82843b08743598a1909a6137c54380551d0a0d247048b611d49087650c84d3150e1acc75386b70d6a3a442c38421043a25b2591cc7d03b9286674d8e63150e3a9c7468a190d66046c59182d700112c8e5b68b231d213a3674d83bb150e1acc08d818b04e23a347488b6d064a0c8c1ef803f17493aa646380089d4f046c3598a87118e01540044e9b950e1acc08d89b31c8e24447428e8d1d053a462c285890ca208842174e8d8316226c0044e85885210b432882210b152dae1d5849a950f1acc5b584d31c96046c5438e65813e351655c8024950f1acc5b584d31c96046c02a8d4500120f0c54380249a8b026c00483c308552dae5b5811b0d663514731828702361acc6a28e6308e639061dd842908562db40d48e4096d7046c3598d451cc60eec0c5818302fa2b4444d8b6b06920024192832307be06a4020803f1362006c2398e650abe03b40b68e7b1749399634f8d4d82fa062c7324d459366391c568802518c610a455c8395193600646a24ad183162b446a24c99804a11c473f46b38236353426f86b319323a3474188c718c239fe4638e8908513266011818302fa318c5118911085e002410b806505ba3a6a50cc025071a24461e18c988d671a7c7468a1907763a443598dc51a9a286417382e505be1acc73f84df02360afc28785510a720024742880b1d2a212c1f889109d0b36a44f9c1b713e51ef6441884710f61f6c25485df05f6002c3de49119122212c3ef87f710fe0bec6f3800b12212d1642187d7168a21da50cc6b31a9a286472ec54d1ce537ee736880e94331acc74682870046288c08d8c6302fa062c73f8d4d09be0afc50c864f085210bc0d4833b1cb928663598e8d050e05f40c58d4d02360afc6fd8a191cbb37142348e07156a143c2a785390c6e0e646f68e4310ae211c1f58ea69c871b0c75688849bdb3a847544a198236353473f86b31bf63a3414380231446318c0c3818b09be3a146f68a19064a0c8c1718da91cba3aaa50cc17d030e15a40088a189bdb11a43598e8d050e008c511811b18c6062c73f8d4d09be0afc287854f1c863aac7158487101637b444288931d5b216443e8849193f0ebc64f4ded8d86216c425887f1d420ebc5fd8dec9d57077c0d4842e9d0b134c29e8e849bf7318c2698dfa9d4f215c4108883108e21ec75387f29d532094443885b10961fdc43f8ea7835a12a46fa4ea58a9e3712751c3f107da20ea750ce9d10b538261b182af05d11ace73f8d4d09be046c13b81511c120eec17282e71bc23a8433486b30cca1ad42148a2307063a24031801b171615a40ce816d051e126a750cd4d09a6046c2398dfa9c1309dc2698c631d421ad42148a2306c60abc1c18e089d433a346fd8e9f88f6009273fc69f1cfd3a6e0b6801a9cff39fc6a68e9b0a9a394274ec3eb10953a6e73f8c4a9d3300f40184e7f88e639fa747c827105e338c4194e8d8042288c7234e7f8236318c21584290136288c716c02304fd37ee32b842b085200b47444d4d823635341dd8e631c5a37840368e89085237ec71ac2711d0537ee6a683bb1c5a) (ReplayFast.packedGroup 6 0x19cc77c816703b101a60348efb08022dfc72e8e1507763bdc2ac8b6d1a8d3bee0348e5d05da156477bcef71ce5397672e8ddf1cba01a42a989a30d3d3be6327867303b539760348ef71cb92d8e0518b62990f203c4068c870d8a38f2643cc870ffe2f2e362884507d62f2a77bc07501ea01a26a9c86b0faa20bc3cd87ec942f19542178b43142d03d63328bdc80d301a4225806901ea354c29e84471345354e03480f51aa63714223854f1345354e034893901ea137c03a850f088e268c19185570a9e202c706836f089a006c223847308660afc24e86bd0d7e19343278d5301562fa4564866f0f4a1d3c75f8da903ba075c0d4829b086205b42c08a2e9d7f2b443864d539aa63afa034c69f00d23bd64058e95101d3bce23884949de310b403783c308513bbe4078a4b0ff13bb62ef88069dd70ebc42d4ed989160a8a71bcddb0b0d344e23a8d130859388603f8a16981f0d3c6074e1b832605b2606c34f181927a624d807f13d138160418a169aff0d3c70d48d18d8228bc216406980ea38dc23e88d100d12fa61fa83ef10ad2dae3448e0480d301d471b847d01ea3b646bf8a5b003e008426f84d317d210ac1b1809500d23b3400485811dd6193c710855716d53bae71b847d00ea1af26bfc47d003e008426f84d3144610a4326865507760f0c36080090c2614f427c82e9018a00646bf4ed988fa008403a86bd0c9a2fa42158363144617c47664e3781ea134c03a8e3707760b9c23989b11dd2229c76c8ed7804a018c76b801a9dd311cc55484289dcf17c435f4ed99db2009253dc08314f53b963fe89b710092d9e3fe8b67100938de07a84df09a601d42398ee50c9a0f0c3608edf1c6e10b41c780249dcb11cc2148e0b1c113b7e32a8abf18c530b60468c2c9553288c517847b0d7d1ace0128abd001103d675e86b301ea19441dd83c313420bbc1768e591366005c00c83250b0a162c6a58edf08ea2aa2771c1f703b53b7e0378d87072a10b207ac0f51dbe3712770c585030a162a76fce1508e63b1c214842b064a0c8c4d98497012a390276ec13b00123b6e07d80c49db3182476980088e1b216436e87f481f31c3407c4ed78c1204ec2c34ed580d2002252dc66914b51ace07a86b30776268417782ed1cb226cc00b832507862aa4748c4731b891ace07a86b31b89342607081d693d3342424d46b39c2a27a423986b294f3183453c4e618d66378408d83de945f0e3c51149e9934226cc239842881eb03d44f48eb1196127a607a89e90ca20eec4d082ef05da26cc00c85850b16352c2f98d8708ea382a4f4ce15145e27a45a18b6d064a02ac5d849e9945e03d44f48e910aba068c1b182ed1d8e351c1ef8d711d15381611b821093d303d46b880f513d20c8c1928a2f1c0a0b845d88b8b1cc13b4e2618d870b0d381617789b3003216142c484c31c0a052a09fc4c3027e162a766c05f00d23b3400d4a2f945e312a6a3c429023610ba4f4cb6d0ace17bc4f44a2f9a8e28ba766cb1300112d3e0d481dc945f11cc76344fd90fa26dc4244203945e1f8207ac50f040603d41dd83c313420bbc1768e5913660c942a1855d0d3e005c554846909f92aa6216806f012a125a455c0d30f8d046e04e81a881eb3af4101850f1d9a046c2a1855d01e913f6405880f1cee2aa207ace7708d239e415f88ab1552208443888830fb6223c43d84fd0b2a177c3b78a21122e1dec17e82ff0d5e03d45a74aa98d8621cc43e88850fba177c0fa83f50cde1ea43d1878118da32d417e82ff15c522ae4488aa910fe1f7c46287a903ea0fd432d411b84063b3473b847108ea0afc28782eb06d23b4c2a28a290236312c0d186370bae203436184fd108e21ec455876e823739dc74980250bae046a769c4750ace3b466258e831d9f17ec702489991321f82766cec71c2a382a552c6c310e22a944414ecb86461252764c803100e2b1c5514ec796da0bac1b78428840701d41018ec58c9a2f72761c0d30fe93af634f8eb188a22682101c2031a8f0c941918d469ccb17fc702c19b0c6d351e2398e1509291ace2148e410042288a101c075125e2db4175856706d20dbc7028be9004a17fc08dc1990c6d01d608d836f00ea080c6a383c1055e0acc35986eb1d62137c2a68e651d363af41428a631ce53b0676085dd0bb621da760c8790bbe220275ec2711d4e09447284eb18236111c7584ebb83f20762758c0751a8e1acc1e086eb05660ab4157820302360dbc1788e590ab2151c7328e9b0c1e316c7288271004a3abe23883969ccb0f0475e86651d75351e101811b06de399426984df1a8d399608d8e1586de111c1774e0f8366399259fc54d0ab20baa101c0750236385420e82031c2a0b7c26f807507821acc37582b3055e046c15f8b3f1c1e3712753c18302fa05b2707c44d07820014219850f04ea3af42188217043e195c32c86ed1c1e226470888591d62223a59fce1509be01d410183c10d661bac15682af02360dbc226801b1d4e0f042188221042e05b43188b3e8d670acc15783c10b16392c44d82210862027c3594e15823601d475b80751d5e38546e24ebf91161b5441b4ebd84f63a7a75dc431043e195a757c11b088e3aba75cc1410b153abe757807502363ade62d88bc9d5f046c1b782f10a8601d410182af055a39647578e751d6b157421982bf0a1e202c5648eb30d86)))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c0cd85831d9e0da42458d7d0545160e6b084731cee3a0c7488c4b033611a415f850f1c36396431b85d70b060b547498e431d2d160e7488e831896066c2c1807500360bc46be8d050aba31d270dcd6108e63a0c7488c4b033601d416b82db0ace006c6be8d0502420a7a6b0c47309be0b7400d8d0598963a0c6be8bae990331f41114c759c1e088a607c245175f04e470d4b3f90b220ec682885096370ebc4db4a5982f2160e09c81851636006a2c0c3c11686303c7708024863701d4034831b0b021a7c2c188c708523bec45b8a591c1639fc5118b6d0372389c09e80231c5129660348363167e01d47288009048a29622c1c58100ea03d434f8e7300d20c6c2c081990d3e160c5838911085e01942a68559175e0bb22c1c07500d232042c18f071de531ce3328a34975f01145cdc40107bd160e03a806919023bcc5cd807500d2320418d819906c610942c189b316da35f419283df18ea02345d78656973701d40348c810b020c6c0cc84d30aa63c0c7048c7506c61094115896d1afa05043388baf011a2e6a2c0c31b00d201d47748c730b02395c6d28d61048a384a2c0c6a51b8a3c245ee86bf0852193c2c0822298e73ba418d806900ea3aa4785842b1b4a358410d824518e6312a785c07500d23ba47548c811e163bcc1b189b3177235f42398c4a9e1701d4034831b1dd23aa4269869f08e63c0c62583631af93aa652c8ea91e1329647798a591e0f109463a82249903320421283d68b07194c212858294b306e452c4f03885e086c2c543d783720f5a639c5f118e53ba634f8ee91de93bee214842b06c6019400d4ee9863601d47744ef392220022768c0251d9701ac1154ec58376195a6b0c31b00d235846d24ec38a72371275ec391072a143272bc4731cad35d60dc8d749caf1a7c6e24d75897e395c08080249ac309443534a39827a0312468c1b900110c6e03483bb078623444d98f03063515ae4048b7d0f8d0c6e51c83c311a20eec2b588d705da1564004860f063626cc72c865500d201d47808eaf004a050c11584231c1528e62b5807501e923461dd856b00d2154c70488d10d3e19442b583bb09be2d841b488d70aa60c24704854d0caa01a40cc8075057e318c51c860f1a263abc01281430456108c24a83e91bf627b66e189ed0e19331643c86c510fd28e62a684df0caa193432886bd115a11ec55f861291af14ec2a382ec8ad71a7c034856b11ae0eec177801903320bb42ae80f1064a26cc72c8e5f1e0228e252ecec30fb928e632a86511de63c1a46bc0751d8a3712468cc8118c515ae2b583250776101a2b5c3c3001215ac34f83bb0a7a382429c84df00d201d46408dc50caa193432888d111ae29846ba8e5691af195432686511ac208ac062842309f21b022b5c4df0ad6318c03483bb1c123c0417483690caa194446b8f0b1505235e1dd8e0900d23c0417483690ad23bcc32a86511df5234e3ac8ee48ad70f0c004865500d201d4765847108ea108c46b802487af0524115419980d201d40d98a3903320dbc1ec845318fa29745914199947206642008b7f0082010c03a83bb00d20f5c75e8b6d05d63b1c5a1836908e200240d980250286088c1218ba487af06cc26984df05ce195c3398c7e833328e41dd8199064a01a41eb8f091d8e0bac1b48b6d16862444662847111a615ac2398ed08ad73c3c2b548d380ea28e40348199064a0f5c78481b316da2444662856711a6002406b8ee318953c2626f8e8985ce2c8a0ccca3907760f7c020804300d201d474481991e1a150c5b682eb1d8e2d0c1b4800908e23c24012819b17493c3603a8069147206641dd83df1d1201047868b6d0ad63b1c5a184711e1f00240d984bf01ae03f472b4f0d87760f7c02080431d7b06cc75e4c998d92203a0ccc3bb07be3a240208f0d19322db42b380111d8e2d0c23880090366035c012814301f6066411181d1024932661dd83df008606cc1708c989e1b3a2402080430366158475ec2e118fa006c111813d00113a2602183bb03660b9c64ccc7d0036088c4a18139027a01ac64c4a3980d206cc03a8a3906de268463e84df12860774731806d008d28e675e832505da137c03480751d1224440d98f0d0cee28e2786cebd064a101a785c4711e0d234e23988d29dff19342144efb804a03ec72b4ebd80d201d47448ebd05da396418d8efb0ab2151c77f48d180d611f44684eff922233140d980f51e020024640860f1d5e00940a182230486394277dcebd05de005c0348cc51cb201d474489111df6312c00481b30486088c48880bd1dfd3c260d984bf004a04040a1818d045613d421186569e0f009472b8abf02f618da782c42304553c0e64080089e0301ac23a842c9d7b01a403a84df1d7a15347804d618436050c4688c4d1ac13c065458cc501ea394275ec4df00d201d46628ebd16123c046e24e579cae0092780c66917b93af603480751d12331475e891109be153c17480171dfe312c2a782e906d23bea77fc1b304861bb277dc47309293af60348cc500ea3a244888ebd0ad2295c77d8c4a9dfb161477086169df701a403a8e8912223af4174801706d201d4744856914ae11cc216849700d602ba75ec4df05c631f4591894300ca011a744c1b306c626cc63e84df0446250c591806d0a1604f474440699cba3af40344ef98776351c1ef4ef78c9e) (ReplayFast.packedGroup 6 0xbc20ccc2dd089607c403a80f505ba0dbc0348a59033239741e082af05b207c458e800500ea10c4042806f0036008404a8e511ab219dc150816305490c6e0ae86a083e30b7422581f0851f292c407421d889a123c5c7801a83e3066472e82af0782001403482dd06de01d4218808500de006c010801f012a08740f8828f116a05740ac82a31c250a3e30986be83e3066472e82af00d2087470683c10862001416e808500de025452c836f05b2137c2198075057e143c2a88e1b0d7a2ad435f864f0bae1894313849d07d207c41528aa503c23a1433787a90f020a3c429885113ee20ea0f8ce0d10161fec368885903e21f7210ecdc50332397415783c100d210c400282dd010a01bc04a8a5906de006c16c800709be01d4287821d113622d4313815d0546312a10ece75086202140378095003e00841b7801b08660afc73c81510c32312c0d08637054a05b41cc81e11b5237b47428be90cde1e943a786c30e1906660348075063622dc0cc841d05b9066618d821d05ba0dbc03a84d305b2155c0cc8e131afa113400d8bdf044608040ac829e89a7087426f84d314b201a416e836f08660afc2878e0905d200141e08431010a006c75c87bd1c1a27b4568880a8637087426f84d314b201a416e836f057e0c6c2a98b611c1200141e08431010a006c75c87bd0896202463289ed90b20fbc4f6431b85ba112c6e2821d94b201a416e836f00ea15342a8854f043a0ba435e800718de2cfc082808500d6009400d85ff032a29da10eca5900d20b741b7854f1c120ba41e08431010a006c10e831a8f7b011c591431b94b20b741b7854f1c1201a417483c108620214269801b1d72154473a843300ea0afc2878c4b034235f414f81e117d20c6c3de86c3051e216273ec6c7106139de100829e9cdf0e8c75741db81c2076a730cb230366056c6404e5b894625ba70dc5f111352cfe2fe86be883306846be816c80d30b741b7806914b21064466c53b0a8e0bc220cc06900ea03d416e836f00d2296458e8075119a326c17882ef0abe1062466c06905ba0dbc52c8b1d00ea134c26f855516c2106600384190896113423884851bf2394400d8efd0c1e233258ec54d0ab20bc2555c15d0b1529766be8226919b064c151810502ba0632318c251119901a616e844b1d2211cc73b82dd06de113400d84851bf211d452c8631086601d415f850f032a01a4178855d1556312c70d82a51b5208b40f08be914ba0c6a555ca5905ba0dbc03482f10aba37e4241844d0036065431b85fb030a18c42398b551cee106c03a82bf0a1e2eb4113824b163901a6034863108e611a473f4a59888e0b72318c06905660b7420c8ee11bf10c6e73b8eb3112101a616e806906361074758431b86de111c17782e90a9e3a4216ec31b07820abc34f82dd0851160e200849885bb160c03a80f5167e18c418d82af056616042c1807514b20abc1e0800505ba396455542dd9bf2008c15783c1000a0b6416e83ab15573944555842e9caf07e40eb4aab95561efc03f8677093d296616f83c114b138be1ca86149bf311c4643c4750049310e7478830975f2ebc00380ed0aca0b545a24b3f86360abc1e0842f00ca2d0c3188469056616042c180750a1e03d423880251ca22cfc621855f0a92321a621ce511c522cfc5d78007057e143c0768b4505aa37e442d888710ea3bac75087f7094a00e46214df99ca238a459f8e5116aa29246fc4e298366090c0fc8e289bf32ebc54a82b3000e0afc28780ed168a0b542b286670cae06ac6fc86c5110a21643ee88731cde1fd26fcc8811c7a37e44374e29844605e414f4cbb90861f5c3f78853075e0fbc60c4baf89be0b745a2cd7d175e006a59fc00508020b6c1ef8cbb0272006a53dc19b05451efe53d8aaa8c631a7c18d85830c621efa52cc4011cc11efe15783c108ea15642a68a590f7e10ba52cc4011df118c618d82af056611d423880251dc201d42c180f50a82156c2ac854d08d20f0400382bf0a1e10bc032863109122964178801901d62cfc5a28e5b11252d165148b45110a212442c8e5710f92d16363882d105220bc34c8826967f122c5aa8e1f08d2066c54586370bae3a4c514880d168a191c7148e2f167e1dbc3ac83ef0c8e3b92714c83f18d221aa5a2ca29168a3354717876f0df20ebc59fcb3f10a5335641f83f9109d2d165148cd51c5e1dbc3bb86f90e7e2d141d78b3e99ab20fc4278e7d10d5296652c800505b633541ef4631855e0f04217806508ea11c401280f50a8215642a682b30c62396424f86710cae203c10c880d1c361b1c4168829105e366e67d8826963b28a40d5880d100638bc58e87fe99ab02bc65dcd7d19762d3e32782228c6315042ad800708020b6c24f801b020a18c43128a768b070c6c15783c10b0610a2552cda9169e077402f804694bb2974410888f10e21f6c3f98d9b15492976361866f10461fd44398a5d19a92d3e61b8b4e8b070c6c15783c1000a160c714842f168630dc3524e7f8a1e0b6416f85391c87203c721888310f6211c42b84a91caf177c64a4e299d22160c18d82af0782001403a842f16862aac61b847300fe312c70dc4710546066c01245838d3e160a6e0c8890d9a20d26b0cea51b81327e69e86cb104e20a464f882e9a0b1fa406987ce8b070c6c15782b30b020f042178065168601d474884731896)) (q (ReplayFast.packedGroup 6 0x26e41688a85104206b4570870113f21df43c482ff149a08fc47382a902ea1d0a464c50f0d92358443c844b09461eb43f88ebf1192163c58f8b0599ae2c1258fc8810d163b040f688790946102442a83fb0cde1e943d487710f0e1e046b689c90ae615c45cf8611059205d41be8b1e9193112c3d687f103da143c03486a5116a08b41248855103e00e41fd81ad11913afe22587ad0fe207b44f78ae51bc2215440f803907f61a3c0d68e3d0991371e22883bb0d461a7c1278bbd06e20d9c6a3872e93df112c03489ef1b8d0cfe251833e9bc322a422b88bb0d450cfe47a833f09952d065a08de09d7305045684eb580da0022570c68f15c1372e1a8800893df0e944f74da7839637123b4c7951b4d03ee07d8dca8887004c3b484429d6705240624a01810e02240ec474188920e9424a444190aa1b1442c43c9943e1a7a155c4a30f4a1ea43d187ab0ee21ed43c08759167232846b682ab05921a6c11d80ca8557128c3b181b10ee2328422086ef0e820f2436b8a010555072e0e5880e87930b241e4876303621b5a752c1b9045139de3158e77128d2c3e04f8b0e9d2b0cfc2664d3d83060892686c1ad0df129c61228d7d136629c25cec341173a0dd264fc19b0bea34325cec621072d072e40581cb1d2a22ce22889af19621a7c4a38a1f0106378439741cb9d2a266c0e541e7891236220e5ceb31d2a312c2348ea502e61b2c73a850f105a20a441787e509460fb41d78cb11a7a327c34585df0aba28440f387cb05fa19bc3d287710e9e1c745ce89c913a622cc0e54eb39d2a266c74a8c4b1d4a05cc365882d105220bc7598cb11a7a3ad434f862b179d3ad63f2850f0aba0ea40f387cb092a0fa432d87a500721dc43a7871d1392072a759c5c50d3d3ac66be827105453abe00180469d5307dc07081249d4b112c74a4ea187760f6a74dc0390fdd34ee6be8d3a96370fac58d4e97833e3a5a74cc1a303ee36a414f4cb5874e32d274bc1f704aa0a7a749c2cf192d3a3e1f988469d0b092c07081b303ad330e0638cc29d0713041a887949cff02ac4944bc980ca26cc5e48e778112126a72ec1bb0061396669283490b15390e03284309a4b06cc692801a9c6b2ef43514acd898606e45664a77837629da2f4c5e905fe13b270dc27104e600926d3c4531b4d37b60d98c7d1a7537065de86a69a77089411180651b8132d62d780691a751e5e26087968bd703dc2f58cb49bbb006c0568a589b83050400d4d3b8b5e0d24668c44906e927be1a48374916b0eec1ff88b48333143c15f89ef0331331e0ad8cc699430b442d384ca9897112c6c74c11888e315a5d0c0951cd52e7e43c89d111012bce40d85df103905ce0b98af311223774452888c96d301043974af382e626644528d611b812a961dd8b68940f008423a8a2a914b16f4579417382e63712370c0e5096a2e8427346ab89ba2e7a27ec085086105ce4528c9b194212d42d5817309fa224c412854f109615442d584b5193639d43fb81ad046e139c44887df0fee07ac28780c703861c7460844fd89ce039c06f8d4b06920d4400d8009078606dc3554173993605cc65085ab096a139c07388a501be13f2355c0631d3113f66a583510cd6137a237c3bb08dd137e6318a07001111be0218aa482e705cc405435d8dc21d2c1ae41739942153c2a88e750a1e312c69d86c310fa1f7442481eb07fa19bc3d487a30f021d6417d81730d5617a426f84fc82e70bec0b9896f09e611bc6684d19846e06b41054ca18a9e154430d8e750a1e328443f8891110e1f7c4258d190bc2178c42583f110fe0bec370874b03ea002c33787a90e7a0d76189831506ba0e6a68cc3f113ee1e043d481f50cb532862a785510a1e32843ee884910fa22142ef89f70f021ea444783f11a313286361880a9937136c0cc4c118f4a0ff433748a5914a37125e4cda5085a19542bf8228967f09140af8222914b2cfc2d585510a9e17042df85cd0c5a18ac0328c4b1afa30445e481b3114a29cc71a4bc99afa019473b809f04e2326c2298bc90049326e234850f1c8530460328baf179f26cc5414baf88a626c25c7c5ff033606325aec47b11950e7e1cf8636967f3bd4579c44b0d3d2b460dd8ca0954b114c1f14a7b878210ac2148065068a006a53bc06d118e2eb44d94a5993660c9a51cc24514c228e2193c49b064e126203ac78d00ea03a2525c02500d609cc05580a093db36944d9c4491d35250e1a78c10919b09c453d48b5888e0f6a386c3eb15e5137e5ae8643179d10762ef8a1085bb0d2c01241f1928608a40c1814c80eb059c1134069833201a416e836f088e2332034c19900d201d40f886690d790c961e0802500d610c20f8c2dd089629640f882dd06de066417885431b8907c6761819985ba112c03a81f101ea137c52c82dd06de066417882ef078200141928e59136601a4218844d0839137e52c82dd06de066417881f10abe2c7417783c11cb2326c4d98b8100d201d4218844d00d6006c75c860f072e00947288e29175d07c652c819905ba0dbc17783c1000a0bc41928e59136601a4218844d083a01d416e836f14b2066417783c100d207c4706844d003626cc2188433057e143c03584df0ac6384c6be819d053e2fa40f081f7101625fc75f44df967e0094269c5ff0d7d10760378095093907c66e282dd06de29640cc8e751d6a) (ReplayFast.packedGroup 6 0x2022589c1511bf52c362b48824937f181c01245698d8a207a0a8c805001a05444be880f101a00342b4800d137e2a0e2a68802937f00342ac897f8ffa33ec3ff495f835a2d8a051c0a316bd23de39a870a912b07e46d48894913306b45c386dc912b0b3c44a81ab0df21dbc3a688f719860f3a44ac2cf03b2075c01980c712bd1e5e05d80088e5f21fc43e86c7105d01e63a780788e0f216441486c710b5160e363882c8ac70b3c719415182a200342a685590a1e15a42b188048ad30eec22389230802160c6df83de8ac7387c514880f1dda1ff4406896f0efa1dc476487ff059e200a03cc3cb00f20f3a2b0cd230fed0f7642185df10950bfe70c887482e7008400b844906823bc20a8c00d0cca1ae4310806902a2003433286b90a9a175c2ac850f1c2e2014086c7ff101a200c3fe8ac71d250036006810d02e60bfc2258f110ac20b462d9869e82e704340b982d10e5e0f742b042d182e6384c086800d0ac6326c2b482d11df22f7435f864d0c12009476d80ab161a05840b382a28ad3158c64d81731c26043400685690e0e1e5c77c8bdc8f2f3b5c5b74707821a0034303834f1e2e2fac21445639016003408681730ac20b442b18e131c0e3be45ee86bf0c9a182427e850f004a216476d80ab033a0c9c152843303c207dc44a80390fe913f6367880885a3181c77a81758c961ae20b9c10d001a17c435f817307ba26fc64d8bce82e7003408685f117d61afc0b9817505a201a45cf856685a317c45f586b90c9613f435f817507520b44725819993663b0a0b9c80b001a04342f88beb0d72192c27e855d061615443278e0d0d7e143c65a817505e2161c72581cb186219bc13f817303323b6c219815d1626002401880330e0e1e5c44ac3ed12fe275a3cbc1e103ae2262383c8590da220a2337c5f104420092155c3bb08a20a0a086c10d001a0aac61b44438b8e115434f42ab801a1e5c086c10d07ba04340068f230886159c64d815194b2189473a410d90163c8c221850f081204342a78805101a2ad43fc865d158e1ffc40187c7075e0fb41558ac917d2196a086c80d100a201c40586d10ff600344058f230886159c64d861b156a143c7748f250cde189c3128621150626cc0a88203112a1ffc3fe87c7075e04320a8cda901ce0542337cee917d60884383410d85f612a432e86f50df2300c39e87810f461d6c6f284f10cde2424086835c8887110c791800d0aba15444dfc3bb088e10a45b689bf104229642ff86251d8529665e786be937f111c1dd8ee914b218942fe8ec2888726fc406407980f2110a4dfc80510163c8c2a88a290aba143c44a8ac70ffe200c3fe89bf19e20b3c3bb84330e7e2a0c1cc8b669e4b0e9c2248a829e473c744054f219e16088278fc8790d9e21f278ec8091e371b3c4064f1985f627e278bc4b51e0626ca5dfc1b1177d3c562e480dd09cd38b61c78354941b001c25b8a0c986f112c7868f0b1e2619341e189db0d7a30dc7168ca29e27112c1414e2d871e10b21a5c0211c5901be0108005069601bc2184f1188960c9c78686070c123afc2168f0f8af61a7a786c44b17d60a0a785c021003e184a5e7c447179d2ebe5e2857b089a2eba784c9b308553bd6303834f1e0626cc77a4edb936634bc2144b6f93660154326842908560d24697801b00c62dba5d7c05f08592dbe25a864f004a002406c8d871db51cbe64d8b6f0ad20eec76b8453175e1cbc21483490a153b5e0718b0c89ab194c26a81d69da73b4c76b80088dc307dc3704f0781be0022556c4a915593c0e1a7879482a32c34273815102d9382e0c58b1e87bb111c4918e0b064e02541ee4efd917205741324efb83ee035c0ef4b7383ee2dca77cc277163d390672085809deb0e840108397189a3bc418f807f092d0f761dd844712460ffc0d483dc9de7005c1b98ef09dd317fc13b86be9d9f09f453b8008928712d44a14ec38856126c75fc095004939d622389230e5e126c6dfc09503511c1e6df8a8308520e9c1d187069b7f26cc2e081a11b4f24fc0124d6186ca10c26aac0390fd934662f885ab173d308e3448d18979f26c4397809b0351054625c8150973f12d472585871862139a27ec34f171e13f44534769869e1da217fc5f10b5a0bfc35c4b8f94de250a349c6931a192c7e13c802494b308842c049ef83d61e9a464c27b04fa22465ae80248f2f112c3cb483590a2396c41d48218042008c2fe827f0d7d1e5e3cb864d05051e5e35c86210d3d1c1e16e83548d9311cc226868b815a126a315c27b159a00222c0c3bb085606a41f142ff85fe22f434f446f89820d442c0431b8b0e194c11542ff802a17c4325831b1aa90b462f8847307521ae431b864b11c90b2600a846e8553193c0ec423f84ee2e3a110c27908fa1afa0e5c3c10f2d066632686b502e610aa0bac62b14de16c42268bcf14b201fc21541739d9a088413f400d8a1e102473a81730396158c2b0810b061e369c34b817510fe224443a84a31ac2112c6df87f703da0fd433787a50f561dc43a7871d0e0e066445a885b00721b744e08c2305a20b2411f888713a60034221423f8d2e143c20489ef0b1e22a4266807301aa110a0bac1cb02e605d443786c910e105d66d381730396158473a88c910f62224366883508962c1425185dd08961eb43f98add11061644345850f0812215c01c8be9075e))) (q (q (ReplayFast.packedGroup 6 0x25f451b810706ca194432a83c30782002406f88f1029e03121b2c09b0dd610ac218836506aa12dc32b81cd09c90c9e215843106ca0d541938a0c8147028c406459f87d60ebc33184a316590436202898d0d01028e4018b13021a0034051881b102a33ac58686650d722e1c2eb8aa081472014589810d0f4e33a470b800d10121b142cf880f0cca03d435c85d71c160e3c1c486c9014610cc480820314351e9e70b84a30d122c4c086800d080a1a040f081f903fa080c5c38c1919fe192463287250f4e1f625c3c4050d02199407a8c5104ee33cc1d0802496270434589810d196e2f745c3810d1c2e20243628511101e199435c85d7179d32de66f8878983338f43628eea97bb1014086800d147639425c3c4df021b00345ee87ff021a33e40fc81fd1006080c4bf8b871c761f8c3e4881317d70fbc60c497f87de25fa5c3c6891c2e0fbc5c3497f99e21fb2086c7f9100a200c5ee810d001a28ec4bf898d8752127424a808b136602bc010801f196e18ec31c85b10c31043670b8bdd0ffe00341f484050d12330c4be88db0bae2e1c10181fb131a04325eec00d17ba2fac6694cf190821f541d78c1983d23062669c681080a2014661c80312ff25fc4074c9b834604b409780bb1ad603bc153816914d131060d1812d025e02ec0848189030e18e424982a4970f128c1d787630efa2e1c3fe4beb8cca03d45ae8ef897bb003440288030d0210143ff8b9f101e1b1c6cd4b9f8cca19ea596cb2d170f0ebc25186f5118a0b3c28a8e5b1bea132c2eb8d16970b009c040804696f719243928eaa96d3095c04782a896cf148c3e94b158fda1fa43f58cf10fcd0b6e16d8878956b1fac2c887ee864f00141e18e2d0861003600683270896276c221869f0b6624d450cc083011228ac216838309351d56590844317790c9e00687550896276c34f8e7702d6276451e82630b9e020c044842d09360d3c19383aa93b3276c2258b151242233c1b68d131de1257e5c383ca8eab00340a8c44b13b61a7c5de836706da344c77940a39c8e3bc203cc99503f22c5412c87ad117a01be0b48d5700de075a006c00d100901be0148046801b003403c8c9b091e20340a8800d00f2154c4af806f0aaa385c10180f50cca1ae40c585d70a1e028c55a813f0c263c2c4ec838f07121b2477884330fc21d5411b87f88eab07a4339c7550ffd028e00688090ff2155407a86650d72181c3f082030316154c33987ff0f8e08dc05146738cca314401240a3814619ca4eccb850f9a27643eb495f801a01e464d848f101a0544037895f00f12766254832292bf00342aa855319fe2764362882510b6212c4af87de93b3207c42a87d912be2112191cb2d12dd01e603c89d9088e22d4191849b1246025472049d9801a01e41dd8447091e39045b68b4280f301bc0a88079101a200c00687f9040620243ff859f0946157c70b8689075e1be43b787e10ce327c43e3407993b2003433281510a1e1024338888b10e6216442489dd00f119c64018e1713b20034332806f02a2143c5b386710ffe277450c46718cca27743384b679c2e2764006866500de054428786b90bae19c42cf8b67102a33dc4094b678a1e054403789d9001a199435c85d70ce2167c45b82791c2e080c705838f07121b24778843314372d9c34484a3075e33c43808a1b0fcd2d9e34487e9106a08dc3be87b50d352c4e43786d310592a864098a7f8cc633da50ccb9f0ce71b4c41346718946207c71e88450fe21a243318e5b035a2cb226fce6910a9113e0d68bdd09461b142cf87df1dd62dec4f842db90aa21bc67888448593061c08441db8946200a0b9c3730ba901be037817319362862037c1730ce601bc00681fb13f504fe3328a7e80df0034339817302a2137c00681fb0abe0eec0a8806f16da3b1c034842905b617541ec8d5680df00342af81fb07760544164806f03b6002426181b51542035c681867107b6113c2298da918f23b7409f8c411df9076e5b481b70082076c229406f839601bc1854a7f916e1ae41a58ca28ce705cc00681510ce6137a4f9cec10bb2221a339c1510aca0eec0068a1900d20b8416b85d502d605a44f98009036a2a843398c789433123c00644df8b961356034848f8776111c220c40107b505ce4ec800d0cca110464d815109be03d435c8ca31e160e241c7834b02e61b240fc894b1b52006c77884d501ce123c53f84e689bf276400686650882154c64d84b501ea1ae430486070616072c26f827f175e286427383c31e0d137e33284de948f36a450082a093b32c4c40644df89be07e42d1c1b519a51686167884a888311044064079875e198c16783eb1cb6325c3be85a30b4201e2220c15116ce172c03489d908822faa4ecc00d0cca03d435c8f0b194623b40b98389071e27640fd867d069636a4364801b1de2067424782a693b315942028d8888832d9c0a8800d0a1e27642af8cc30d8a110442282cf148d330e42d884b059e3a024ecc15116ce00342b289d91cda38024ecc40503f2252c3a0864d0c9e37746d480151dee075c0b0829f054e38e40558047035200144ec4b6796ce200a5f5c86f17bb1b1443a4b67801a05442878b670abe2c4c33280f50d72175c3038e171c1620247348bcf8ffa2e7e2cf8e9296df005c00c834908923b6c7784b6782a200342b28405162619944a58b6399b6) (ReplayFast.packedGroup 6 0x1b9c11b8cc5046a210401c8b7116be07145ad82cf0faa0784528886a83c706b4428882f045e22fa02dc28308e611c4234805b102a20940f183dd089626644d389951336276c40c8af30b1e05ac4908a7f13c60dc41b681e710250f7640a81bf14560f7440982fb07d6080c6d543dd904608d42b441e3904a20540df881103c6112c34f86a302d6098c04483dd10262c6c3af87810dba207c2ee851c8dbb163c40a81c90b5a20645798a7e87bb209422786cd103d078e40886c71045016e14184731c3e11c423a8469035a016c225869f0d4605ac0f18999134e266c4908e790c1e278c1b8836d0ffe079c1d789cb0e161bd43b189f30e6a1e043c587c11636210c4258025107e280c47386af149a1f34098826b01e62f820f3c471080a127c73d82990d0219f42af864d03ce10bc18680050f7d078e225869f0d4605ac11681ad1c3e06fc51e826301120f7438481e30756127c1f4872d0d1e212c36e8d228e5b06b470f83af13ce0bec71288270d9a212a0f1c709080a078c1d7872c83c7163c3478e79107216cc43a81e30fbe157c5d8cc930cf11cb638481ad0df21d8c38d87c10e592dee0ff86808e5b06b4691828f1012177435747099052216c37ec6cd10a9147628d896e87bb112c35181bf0d3e05ac1318089035a387c2d68e790ffe113c1d7870b0ec61cd43e08b1b104e212c1ee826d0d5d113e2028bb080b70a0c02d880c846b1564698405b88e211cc234851d0ffe06b470f84090d12359c1d7870b0e6a2c6c02d8d6b1089016e34481ad075e1bd43c086490e5a1be438d876f046e10145bd850f0aa6157c227888d0fb221bc2f480d31672328411a86ef0dfa1c2402d4b7b96f61a026b5c6c510952dee0df81fd10121b145bd4d678d1214743ff81ad1c3e35ac2ac8d669ad71a240d68e1f1a62359e1d783ef13ce0bec3fe4b7b9dd62dea698c4050752307c693c00f191d33de2ad8c9b83fa326c60f451d8e0e387c1d78e510a3a349c41b889310e61a3c1368ae10eb61f0458d86af1092175c72683a919ed349e1d781ad046e1a2437c871b1a461a6636387fa8a3b39441d781ad0d3220dc449822f0d1e147234cc3af035a08dc34486990df21c6c69186c7104e101401c81c503c22fca691c8bf1071260e2ac83a91305345e4cc89a71451339613b8ce4939721bc674886f108a0b3c58d87650eb61dc4265843313952fd625a85ab1c951b7638d8759163507262a686dd17ea07224ecc9d91329147637c851c807700ec1e6444f8d12113a065c5170195325e28a8c9699ef16ac67b46998a2a1a6234ec69d14c5334e28a8cd28bd7197c2f549f38c3627ca4b8c971124a363a681c6010cca1ae423984bb08ee1aec04f894f165200940c1858d1c960d9c6994c6d8cc631b2107c689041d132632e84c88647198c1914cff80da3972673c4a919cd0fde32e83f6992f198c64b4bc9802a2f2267bc4b51c6d0e1e200838683cf122c0f34c3d88a22a920f8c1b303e128e60dc8a38843b112410e463d897e3912294c5290c791a7634e8c3c99e300646b34bab83662eaa2f4c6610bd133ae1388e2893ef198c4fb4cd38cc6396a2f5c5170bd5106600c8418998700647304cb7895237924b7c66312dd32161fe8de691d719a447549b58cba26d2315c6090c5531ee0ce8ea893e713ac4f94b6b835a2daa10ac21500a9259e344896697ff19a45ff4c5f8966349a32dc5130cb5314625c8f14989f11cc7864c3988a23a8260cc6511dbd2f763548e1c979f008c6984bb387b232125d7c669189d2e1e10c8e0494571aa47274a1b812a38824dfc2af187122460b58c5e8507202c051c00d014622444df89a7089605444ed869f050628f4454864d0106022433c842d093610141a783aa8dd712d42d984e10dd6138a50cc651078223ba4f1c3670b9d26fe0518943889605444ed869f02d6276451e8a1904c522460518891089632c2448c0a31336312c22589db0d3e28f44a380890106126c1d18a2a8dbb2c842de81c90d3e12dc45e816702c628c46ff863a8a3b1c6c45f41c9888616f45dd4107820e148c28d87d8820f211428e87cc8147028c0068107039207e448086810c96193432784050dba36a422484291c120d9c27046dd83ae07640738b851e1119ce06f8c7a864f0dbc27041c9820e028c4068327039237ea193c1c9001a199407a8c510d7219ec13b829303c226fc3fc820319461f841c489e3046e19ca0e4c00d03920c8625a85ab027e250c270840507522ecc1908db483931fe440283270ffe2a7c10187e1075e003470b8237100e0fbc01c84a90c921be4392874d16be072436e87c7018e0afc498864b09c90c9e3328c511dd22242190cc1f03460c8431d4107820e203209fca1b1659041e05183271626199407a86b9031604fc083827e864f0c9c7288327027e028a1b2c49b1cd610b209fc00d0cca19e420280f50d72062c09f827f096a2ebc27084e31c120d92193c32701452cb625a85ab09c2138c7048b4a864f0c9c589c7fb161b1b1c4074327801a199407a897d11b628ec33d8b5d0bfe101413f81ff01360c9c32883c30782375c0044aa1896a16ac27084e31c12039c06f8d4a943712d42d584e109c6382407180d91a95283625488068f4f037c47746eb9c121b2677083659862162a0a7c34b0d81041e45b8665001a19ec46d85fd0bfe)) (q (ReplayFast.packedGroup 6 0x6ac0dc81e100120b7473782f30ffe203c5148e1f0ffa2d9c43582ff1bb92d9e4bf8cbb0bbe33d253dc01908923102184c3a3171601a44d98a7b09360c240568b9d003519ce65a8d3b0ca619546fc867319de00922e9c02b18ba37e45b38a55004a0e8c31c8633034226cc2e98c4194f60d046f04b679bf233bc01283a3179218ca143c55b0022326a015c54d00222c74596802b074e35f45b38635050e06843c680e9171f06e41114b67874e35f42e085cd0c5e26cc0568065185a024a143c54d14620a1c271402b8c7218cc0d085bf0b9a26cc6be80ad00ca024c24d8a07009200ac2388b8e963b07f46208c1e92c72d9c435431b8c9e192c0a389628397051c65a8de5163a0c6c03681ca9bcb16bc53782f100ca37bc0e54a6d8ee61dfc2b18e3083972b340e5800891b329b446c8007004a37861848e6e97932f245374ddd875e0c8a6cdc85910e621243fa8d9b0fb936fe414882f104e29fc4164db590b221f44398a7f1091366e1d78bea9b13008467786189acf26cc53d4c6f955e34e25e5c64d18de10aa512c3a7091a281a384c17d0c71185e0038afa8b47064c4078c5d06410ace4638143027229ec004428785660ba20c9c66d0326016c0e487e1050e147403c82d1904a207c3628822850f19b402d81c90fc207e4051847508e211a44cc80110b460b4408387ff050e20346c483af17950a1e25a8709050e185c0be8e4b054e02b45e24617896a0a8414f80ad02fe05e45e28586850f0a1c30b8a25053d1c2625a8da904aa0d242da8d4a8327359c23884750e12366c2428449136600940c98eb09b371c2466b8e7296a3021c15347098e12112c72847099ce6359c2348b511b121c2434f858f1d821ffc4018d9b14fe380a5a8cb511ce5366e42286cd104d1c263848e509b133bac71147098e121a8a6bdc1fd0aaa06740718d6b802204ba6b3c6fd1ce534f66f485708f7b039c3de4d3990fe212c53f88749a47338c3fe4d1789ca05a42704cf78dfa3942677cc4b00d629dc1eb80089897007c01086dc8dfb112c4ed86fd19ae094c6bc836d119e126c78080ae971f06ec036802500622d1e5c789d08ba30dcc2e8469d8d3a335a4e8cd3d0451069631d863302fe0692141c1b9168d03be077828292ef25dc4e842d18aaa07ec1684107820e21e43ea853510812f862188cef08552ad655a87f0975b200c403859110112e3e046804a96bf038c27140f182ce03c2134c16b04d123560b588d496bb0dc41784b519bc21bf2592c64d0cf52c6e2f3869c95430d3c526cc63085d291e01c87e69457199451b497b875e25ea4f9ccc701d6059c56848d58baa05cc46a49cb83f629424cdc017002a17424c1c01501ce23c2473c55503f63572452c5b51a492256273806909c51f065d6814c8957198c25547bf8a9a08d23aec47d0e5f09f435e472d96421c262218d788e0f19946398b5d1caa009423e88b68dfb3adc34f462b84fa1bf2067c62b037601b406746fd80d60f5c00f847d1d9e1b761a883248c5718240a3862b09820d442c64673869e390c5c74583880a154c34041e7814611d423881f908e6153413686811542122424381e703360a940c5863883cf186414381e68a3b028c239851d00f239ca28ec8050a3a1ffa2b4c19b0bea327c1538da9196a299a28ec0a308e209b403c84730ac2387c23a846903b60ebc4068803004a1ff40cd8b1b059e14541f5875b112a32743b88017074e175c6858ec8839307243fc426d8ab20a3a0e4c1c904da1d5428e428f880a0ea43408c6b191d09b640281c9014611cc70f846904da1474625844b0d3e1a8c6138a45177a39e41b6880f1d820a3c35787c30eba2c6c3fe840517491586344868f112514760518473027d0c8634c880c84db028c239882910b609b462586fc84db028c239870683931f9405184730fee09b434787ed1c3e11a41908561089622940e4869f13b614743f887ef0b1e24d435780830f861f043bf8787023a2ab42028553066619e4326842e8ac31f9436387f486431f9405184730fee1fa43f687eb06421fd4225869f13b6163c51e816b0036022428e8a7f0fce113c36687f08a3b1fdc2b08cb116490c8636387e485a303943398283825e04ac0bd8108846b12d45a841e78a9a07e448086330c9e16fc52385cc827f2c4c406405b850606fc239805b027e206c41284a30952206440e81c91046079c2b4854d0641079e40c881d0392208c41286c71021072622582d0827f11cc23884690392201468b8645094612a43ff880f03ce04fc738422f96be1f6209fc1bf045e153409f8806845f00440df8873107e08dc58d875b0e3a2d7c67b87d283cf08d473841e383fa34e20e4c47303c6112c34f81c903ce21e46bd887e83cf128c25481e7045e16cc44086cd106108be251822e839307246588a28845f20b4366886e83cf21d42d9888683c711cc3978473037e128c25481e31ca208bc0f3854d027e1472117c875110e153409f41e388e611c423a8e510952128c0f1822f07ba16ac28ece7d11090f764c18024845f128c0f3c58310e5078e0128875110e16ac4c1405b850611cc70f847100b6214440d887f075e06b434786f90ede1c6c0f1822f10fa112c4cc89a7132a266c4ed886b10ee21e40b58921137a278c1b8836d03ce2102117c851075e387c40d887f0d1e06b437c871b0e16) (ReplayFast.packedGroup 6 0x6e44d5802500d619ec33c8405144a079c1838509018208a4115828b012e07fc24d844918f90656051804b01da15043338c630e0e00242d18d6704da292c2a08667032a09a44cf426d8dfa04fa134c48d0cf103b62a086670bde2c0c0768d6704d903b60a085b10b0d012e051804b01da001c67b8933064a14ec2a3830707ba00946ba8ceb01e209a21eec1b9000e000c00f82730c2a0872192c66706ca09b633c8405060d09a60dc80bb017a2ca43108222827306e471380a281db318c37e804b014609b429d85cb0a92158c38380ed001233dc6b38c0f048a009403587070012152429d856301da1bf42e5843108560ad44d9826902723a9c113426d80961bf4051866718c60d942b187070012168c15682b5089226cc192801f0ce6345c2e58cf7181e35f42f380ec80b72c5c43a404b8146199c0258003000e09b42a3830700b6009430286b280b7028c02586fd00b60f72136c0a30dfa012c1ee866704d90c6618c849687bb33bc168426d8ce6016e1398e508097318c05183dd0a761bf402d89ed00961e5c13687888f2f231c75c802511222f6a3c4c00906a21eda025c9ed002a028c2b1804a87bb1bf4051866718c6016c4f68563002a0f74025cc4b0012012c67f43dd8ce629dc1ee80090b6e0d4401286050f6d1c1e0368707118d1d061a7860311d11c260dc8455117a35e409ec13d04510e2e1c58bf08e0f35844fe46738436253c47685048c43062c30a45f587863b122d1c429085601ac10d82b5001115a618288a08ac706cc470438592661a721bac12314c235f41ba8389070a140a28ec85b10961fdc3ef8beb10e90f766778bdb00490d96284850303121852168cacd04db181401242698c2a2fc210fc50502020304768421d8cce2ca435980c11d95086e2848aa70a05079e1838731001104362598307021a23ba0e4c38f0716140a091c50507261422086c7970a11028e0158473014603d413e866517a204342028e550742125424e844d015d0436015847301461c1c015847301461bf4086866501ea2f4423986b90bae09f472a8607071e0e2454a83651b7e36d421986d305b5043601584730146199407a812311920432091c02b08e6028c07a827d04f619945e886b9004a0e3c1c4836500f2112422689b307861ef2086c02b08e6028c37e80f504fa19945e886b91caa181c1c7838906ca26cc03c86550782318c20f89a301ba04f4633821b045101e6218806d043e35a432b405b803211246d2402b8cda00ac086805b014607243f0847103f201e413685830a3a0b42086c02b080a04340f38bf30ab20ea40fc8d3108e233e4679812283cf04345428e72831b10140f18d26824710142a986790c9e192c0f187411afa2f2c0c6822300ca0b643c6801b167e2d82086c02b080a08742ac83a90d02048c086828f08e22632091c49308ea3ab2086c1e70056101410e85590cf2193c3408c5d07520f74086847108ea323c5bd85590246009431c863b030a2f0c134822287bb1564086847108ea0f742e085cd1366019422780890449079e015821d0ab20ea40f3810d08ea124e5fe87090509079e0158405043a156434083a903ce04342388c8f16f6156409180250bea18e2248c00f0661106625485728613274456888d085ff1fec3668808843b00ac728840508961a8c1298d79074a2e9210dc99b04d1079e23a8cee832706ec4b2418d89ca2bec3c68b8e805719b40c9802b00b6028c0e487e108d211c423a81f903ce147440d8815104a204c012881907d61454251856915e63272015c1930b4600ac0d98a8b048607e40ec818d00222e141148cc70ab62c720c6c2431516333406f80e70c9a2e144d981f1085e38243df402b8b46064c62e802b04e609c410d8287101a00946fc87ff074606342f98bc9061203ca0c6c1cb101e124c0c6421b8a9a00941d1847101e60e3c14d8a810b8217344d980ad183503ce1d184710c72068414a89b3093500ae0c98c5d0b46087401582871b361ffc07985d70bea06340e5c98f12c620fa0c6ca290ffa200c4bf85630ede1dec4b740f38326168c10e802b050e008c62e87ff1b360c2c0cd82ff0a1e072c5aa84190b1e203c10d829f03c2295431084910f1203cc098818c8c4338642ef897e8437203c2c78d7d11220d9c10d818d01e6124c248c7fd0922200c4bf89770ac5124e70c8eed12fd124643b8a7f10d9086e0a1821b149910660cd8637074e35f475880ad0916124400d82b308310bfe0cd8a670c7235f475884930916124433c82b3169d00ae0cd854d0056256c0c28d7d1d62088c056864f0b9a29a433c421d832631742d182ff0bae19cc143880d1bf2362401283a3071e17cc5aa821d0c42189c0348cd11afa0a8c14f80ad03c2006c52a841902621ffc6378789945229943c48ac70ae5106663a8418843b064c62e82ff0b4619cc1438df91b1200942f98b5514520e3c1d1880d0bae0a6c540858f11b20a7c0f08a55106a1e242b98131044619543278429043a19e241ace1f0efe200c4c788351a722996401898f14da1ff252accbb10d92366538829911223bfc33d46738a9a004458e8b2d0c320e8c238838f0536256c5408d7d0ba729942e6429b834226cc24d842905362c9217fc19318ba168c01582870ba6143c3398b551bf229dc52a80250612163c3168bc311b229ec6be8223053e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc22384290666248c15580f50052384c2b182dd074e0e8c006835514460aec52c85d70bfe188c75f849907d213844058a2903e60e0416889030f4a1ea43c3878108fa11ec46f84d2870336dc417436386c617f45178ebf1d8616041d3862900be09e400d82a304aa0f721b1c3bb088e10a452c86bf01e6288a159c58106c62aa45178a231b521ae41c182a90526126a036c3bb088e10a4491827500da2f7c35f8aa9071e184c1f182b302fe088c12183808ad312a434285d90b2634f467144d390d620fc28f896e85bb248c03583bb088e10a42b183a707460d5416e827b09a5158e491844713d1067e0cf80e1025d1396008812888fb210c669886c88f721f4424888505a227da1eec3bb154a10aa06ec4b901ba138a168c5130a3e20fa14dc93500361a9c0b384e2850729145c1421f97721a8a0f3c6410ae906f64a788ae837718044ff414f8ffa14ac40140f5888e11cc1dd842b017e19a41c586bd0136009205fc6690ad101a625f8008808b14ac29687cc80531994014840315ce0f72016c79b12322df2014c3dd01ea0eec01684bb0c020114034847b08fa00a40128e6705362bbc20f858680d3180425d866514b6053c10a8307115e140c31e818717e100a6016804507ba0eec46186010976199423d847d0f420b441f18d470052372a022c3dd0776230c3328283019e06ec22680091ac61b72016c3dd01ea19941dd89fb00d212cc29d8657008a02fc16f81bd029e2f847338325005a142400f81e7199106f623d847d064902fe1dd8d1709ca114c0e680bf07c600a40de40458cca0eec1ee84b30cae14ec10f872d0ac606ec00482df1a2e13942708afb08a6045c1f18bff13360112034c3dd080225342478069080228ea034c069176e172a2d1c2b51535053e305814e8ad3183435c451d8cca271a26bc4bd0cad125e2fb88da8927152433d444d877611ec303834f0ed210c42608eb487bb19941ee844d019e1d742498c0b0049124e067875d09263a7c35c44938c0e3952226c665080211cc0068678884b22440b4896888472db42c4841f96da135c2c643dd87ba11ec33283bb0d720e3c22384288837354c40d43dd8776111c24784731d0d0f5e5db8c38873b0eec2288dc70d462edc62383e2871711ec4a843858aa6242a07ac447080211cc07a8bed13f50e06616804486eb11f413c88b6868b06dc47043418c0a314a192c30704350c260e482b504350bc6302858c85a3001c01283070c1a2af210cc27b14f1064e02580f5014611cc09ec9511ca9012e051804b027a12f425f84bb032601ac04f82d08327028c17885410096064c10c8df88327028c333804b05e21504076847109260c24012819302f2267a184c0a31ba204f2178c2f1014604f425984bf0ca6194402584711266374403689f3004a00c45458b4685e3012c23880a3027a194c6e8806d004a2744728844b1af20bb6467891085a3007c00481bb051504f60518667009604f42a08079043a321c10cc5fb0336267c533848b1d6104f60258475009604f421183c10caa028c23882f118c504f602580790432028c4d3866708e204f429d82ed004904f6238867305a211c409e8c86843301e402580a30cce08641c28cd704e2106c0128e2f0e120e445f8821c8433012c05182190caa0f041e18423001211c417842198146158c10c853b0a8e15241488d9b0d8a3bac28e42198096028c333821d004a19cc06d82190caa3c1210cc0a30432087e0dc8e268433028c333804b043a19cc01280db032604e410d807900120ad410c82a3091219e210cc0a30cce01e46be8449085e086432b40798146012c03c84750cce150410e80250bf604e40768638843b0e441ca850280f3012c051866700f217d418480070372389c21182f1003e027c1eb8615043e2f4c10e43098146199c2fa8c611ca2012c23a80a30cce17d432b80090896276c6bc8b87068a10ba178c667004a050c11586730316151c72442ed97b618140a3858d084a0d4446a8308853706040c28b2885171f04115413d8c0a051c2c681931b9504e60bf817b0a0903b6243867881b706040c2850480f3012c051866700463af41c883950a06152403c8cc90cad01e601180210caa318c21183808097028c0258651097a12fc25d80790a8203b406d80090bf203cc53b40ed897612fc25e865101b600840118009050a29da03cc0a3009612cc25f84bd0ca6194467b893300f1036e383800880f3002403688c713e611345458d008097028c333804b00f215042fc83a3039218e431981651366126c216829b174101e6051804b01da1bf403c800702720eb467b8933051614ec2a388d70b9604f419282ed151602f406d8d2485db366c14886c50a390a4617887f0827b06e422489b3083e35f409e428b8372001c0518667024619ec33c80bb0182101450c82ed0b960d04145829102da08a44d98065064a006a1a0c1230176072451c89b306e90c961a0839c827304e403c42f190aa38f4136c86f0fb22fac42240798146012c07680230dfa318c67b80790a76172c0348569001201b4218838f071501e663180230146199c09181c9085210c422489b300da35f40048305057a140c1c4826905e201e46bd8c9084d3101419781e3001d06561f789e081db1d041a786031e06318c4d984288097028c333804b0a8203b40ca8003000e) (q (ReplayFast.packedGroup 6 0x1e63fd8c8d101900a63338541039a1bec4808679080a01e401481d10bee25c409f42658452088c04d8bfc83a3140c28384bf020632cc0bd81690c6901e61838daf00461eda014c5410cce19e4200840507d21bec0e68901160601e45bc84a10ca2194c4b881d103260adc42d8a4916aa22142eb85f90bf60f14145826b001200c401987ff04ca1bb43a68917104a212c3ef8875106a14bc01442658f8209921e2cb85174207741e288911836027423f48858a0e040c0bd81870302299c640485b8a8217dc63981030a0d0746333854112e2240409f85f711b61aec2838479030e09fa09fc6670a82240409f40798a82199c581867b0cf2100437d8901000606d425f85030bee01e40e8813e906f2b1c4064835955e224a412c46d0d5d1f0642e88670b2a2182376cc01079e1a9642482cf10e5099615b885d109a1f44430826510790f160ee8b2304960f120e8c1d103ba097c5de83c5874e06920e8c1d1008e023c35240798bee06d42a086670cf2100420283e90df60734480858f00f2170c5de81dd00661ffc1d78803100e1f1c3fe8265894a0b3c29789b880f312fc0da800317861bb40b5826500f20f1471341cd8a82199c25981cd000e037c33c8405080223ba3dbc5f91b790ade1d78a4e839b1f0425985410cce1bec33d87b7055a0adc4ce81cd11c120861da8800903f20dc21b88288f8312cc2a08667001206dc47386790f6e10146d783070f7a040c09147bd8272267a3dbc4b313261a1210fc45b043d1e86684801a8ed330a4351475d8d421a7c12889248927199c249435583920d523a0c6530caa0af2396cc7b003504b607f8197025919be6d48dd5003516862008bb08ac712cc29e84e0805321d4775885b00523a744dc45298d3e0db424f44ab87120e5424e44978aa6100c6ad44738d42352434f438b8366076463f80431a690dd633384b30a76048c29442218186193c32a865302461414302857b1686009210bcb770d3e023449a40bf88962c12014c85b0b4221d2006c02908e600340518497101202fc66d8216817f0034239802901460e2c05f83750049085e00684730052028c0c98d0312862032006c80b001a11cc11080230c0e085c2b186b8844311cc00684ab0cde0034110880d0e131b443fd466f81ea19bc40444ef8b62239431a44ab801a088478d444982ca05ac151422188e61c243a086bd004a112c6278f0f1c8d085e1a7860708e623a463189ed08623a0c75a41998a7e2ea2006c00d101503ce3688830801b112423981990716003410b87b70bfa03cc35f4217889211cc0cc8217104238420ccc807089211cc3e0800d0e5a1e8410b86970f7a1934012875d0ff609e40558221103e20940cc83ed075e08842eb80ab04f211cc25589030a42147c3e387690ff912ae254865d0f4a1ea43d18c030f021d6410189410f8e1484277890909562b8a412c7c11009207e01487fe833307841528629034206623fac51f104d1f063d0872d0cd21ef66c587fa88931cb43d0844908e61edc2fe86bf04ea1fea3dbc4fd042d112622480248f431b4410b479b8b361674379479783da1f923b4c1a307520a8c76188910c751d767908e12842f085c406444988e609f4035875d17961934224842a842f1da4384872d08e61e5c10b8c3717b2009210bc44b189e085c62c86128f2f1da41c58024842f11cc38486bd0896313c1c78c4d042e276a3b4c4730e121af4225809b1c8e233c503472d8e5a202a3a0c473189e1c240c586bc8e5b11cc39686d10e823ba43fd474189fa1cb623980bf0e5a1d043b485ff189e20323c4c7a312051da62398c3711151d063968473017e186c61b880c8e5b11cc13d86bd0d7e1c242ff8f1c8e1319342398f128e0f152437d46fd9cc61bb236ec2b5060d1b0625285708d0b12cc29c85028c7b03f45ff4563869e192c3268f030b1a158c001814a81830304081462b89c2345c2e84621897e1e7a2fac0df18c5056e0ad814c8bcf12fc07e81228b032a645c487da8aef12cc694452989662b02155c5291405086e29d84b30435099e14f82a51afa36a40b5808904cd0a0e1688841035314ac435402d8ff6200c3f0802d0f8d033e35182830d3d01b642a883b11462142014c06d005211cc608402980da00a41dd80cf088e11cc1ff8923055610a41a48e13093202ac2bb81a916fd15de13a8bdf1a7515d64488d648ad321cc4aa887c8ac700841a78cec89a7155c6ca447d83da1f82067c06d00520eec0678e91088e0ffc21484950742288c45a40cf9bbe033a23dc53d0966345a226cf0b01361b021eec64b0d790d8e2598cca85bb222c3f88237103d079e0f38576819f11446e3869f0d46033c0b585ce85670c0415e40cf87760b841b38c3d085d01b603683630be2033c23983bb088e248c5b788a700aa0acc35c8a590c960b747634363819e11cc036802907762dbc22382ab114e0eac7098ec301eb09dc30486be819f01b406780f50c56009216ec5ab1da50ace02a842908560d2402f8a6f1d9903d6303834f11d21132036c473055603d401483bb088e10a419982dd056601b4423888310f6223c2b4888885670eec223842912463ba4159800d06c50ace774892304ea01ac35f85fd004901b6239844705ba248c1dd8429055603d4790806d03520acc78f84fd10921fd46e183838f021ea464242dd8776) (ReplayFast.packedGroup 6 0x11dc27f450d8c96193c4734509810e0a84153817d034d0abe25a85b3121a1a7c048801b02ce0abc5b045018b721a7c467836f11ad13fe23c802489f7048c2848af11cce185a27ccd2f168513de1ff83c4850b008414242c78db60b1c37844f5836608a220fc2370ed50efe2c3858d06ce0d4a1decd7908c631621c5ca450d410d366be8b1a810b089459f808500350d06200819d07be2cc4182c03f00110ace1d883f918020f2c656803718090aa61e08926853b052475241cf877e0ef4004865105ca134a0dbc4bf02022afc282419f87ea3a3a0cecd4f1b65065e27184e101ce24f20b4c043025b11741ef412b924a1254613869f06da173a07fc9a109060ca205fc16901d5029e29f84b31ab9024e0fb809301360dc41b3836d06e6065c053825903ae035c00484bd077a0acc15e8011060a04ac09680250156346c15040a78126026c1b88373032e246c0fb80ff017e03f406b84bf018a06742e5857d1a5a029c32685050a960044092828d183a3712053cd2d014d06762a281a3024d065e02083bf07c502fe07f809301360dc448d836703ee002425e83bd05660a740ea8011032e02fc2a28bd6832f199c2a4890081ff024c04d837106ce07dc0ec81d70082035c00484bd077a0af407f812b89f6195a07fc093097a0ef44708093077a026c1b8891b03ee0d9c25e82b3057a00440968305004a39fc05fc5cb014f230c6e2409b83ee2b2c6d487a0812707dc0da81b70126002404d80bf01fe0b7c1b88bc30cde073c05340ff817e024c04d81b7036a194c004865503ee246c2e581a301fe0d9c1b982b307c6073c6b540ff817e024c04d891b0b96068c5e1864f036e06d432980090caa07dc6d4801b033e0044159812b061102fe049809b0c9e06dc0da8653001219540fb892d017e246c0cb85cf02d203fa0cbc3730f5903fe2e7819d025e049c00880ff06020acc28181c90c2a00341ab40bf83ee0b7c1b88a450b9e05a4053409383ee15142a5853f017e0dc40cb8093148a19bc5d987ac81271bf404941978a9614fc1b882eb0a8a172c62488c109f2004463d40bf8a9606dc0da8655017e00641b3837307c6073c00887ad032e1d0400441978a7e15142e581f709fe13dc0928197156d02fe29f854b0a8a06dc0d981b503ee36a415485cb0b9e00240ce801118f613fc27c874106820d3405f8356869b38e414f43418c9e1954329800d06ae2acc35c42a98a92152c2a281b7036a193c04980431152006c0088c7b01fe13fc0048741069a00945f38dc482570a9c04b82668137024c0e781b50c9e195402188a9008212ec0fb8009014e026c00d819d025e004418082b30af6140a053c37105ae006c00889808137193c25d83410caa00641b38ab7057a0acc28080110255024e25d84f5014e0a7432783410126357c04d429d83ee07645b98891022b0dc41f140a78caa0efc302409b83ee355c6a68b730baa17bc55b409389ea07dc6ab84bb0b6622a456d85b9147e262c0ef82a91df60e2c32a81b7001230c41f182d7055a107c2848603022a2a9c053809301360a7227acae50a1a14fc2a281f71aae12ec0b985d5131a0dc427a83e3151e1954302c3bd1dc6035c004450d8a7e152c2a281f71aae12ec011860501fe14340b985d506e20f8c32683bd180d14366ab84bb15b616e451f898b055219542868b8107c5263629f854503ee355c0b985d5156e0dc477183e301ae25fe1df83bd001125de21b89e08bf716bc1d3863284e735f413982a28bf317ec2fc802492df12ec5cb47158e2a240a4b4c3f307de20ea0acc159034d0cbe1978494820702ec08148398d1e1a5441c800d10552596332896397ce33944a0c02508ee304a386c3b108da1c3249dc75d126a094e23082530d451076236841c924714d4372873d13ca29f4189491983f21a021c2c49707091e4e27184e1022e0f541b7879292231a7c270890b86de2eea288c8091006144440248bf917e1fea477c2ff101d23b669f86a28577162445c863705760e8c1a941db83b61c02474c34b19c21aea472c37107b50a1601182848dfb010c45441f1849e1a8c0f886fd001a1146228804a83e3093c35086a306e607c40d980030eda290c00d8bab004e33c23b6c015011e1db237ec24f0d421a8c1b981f1036630ac0af8a3f00361bf404780bd0ed907c60d9824f0d421a8c48689350b92021473180df03e109060fc87fa8387201c4de880282af20fc2c8884280ef071c0e1807702ae090246fc00b06b923663488b7491af16cc25a8b4c91ab14844da47698ed21d72468c7a5120523260d1855d12ad1da645d87688dd715542d9875d0dd5231e0d6893a8f370b04000879a914f101445348bd88b632c245ac3b5140519fe24b867e914f15645da48a396ee116c0b5869e9143116c1ef43b7876e12bc3b148938122119a447c36906de126a2c1cd510a110e4e6478021159e125424e832f811602ba147c667080a154c1d4828f0b06008c0fc8c6b1b7a0e4c1974885866e17842b844c1880a078a157c89101221304273836f055e2aac00d485b83ee3a12343c687101e20d600688008f830dc449047bd88022dfa3dbc54113bd061e2d180690392344209fc2cf0ff900a64b886670a821bec0148007097a04fc2a086670bee141408181870f7a03b435f43c59dd60a2e00682b683a3200c0e6c4a5100d))) (q (q (ReplayFast.packedGroup 6 0x16dc2da8c7d06120a742bf810308620aa472f41038b6e0c242be8bc500ca16d463e829d036627440068a73004a318c1428aa1072225b452b8b691cc6040c0fc84dd0a0e19aa184c4b5114a3962142c4b5001a30342da82851bd90c1e01286031311022e1b982a1053e022c0b2801a855f19742968d1c85371eb41b986a0848305f46d841e59a820aba0e6c499093e11dc1d541cb82a2094445d8af882a31a8c2328a42827309d415041198cce32aa086c09f0ce503c6330888c80d31f840f287fa80af1ef424784471681012e28281190c71011e2258057008e001422880a30cce1a7c025853b09661d5422189350cf60d5409c81fe809700ac22880a30cce0034023800500ae012c0678dad0e0e0f0c34f86a302d6278c6a383450c420904404805b8d9a203a02bc451014626643d68c21126638fc1de4047805611440518667001a012c0348dd1008e26644ca8933148a1a8c3d68a1701e2195c1e0800900ae151c32b83c113b237e42388abf1c91015e01584510146199c6e88069001a012c0238999132a291450b8657075a1a8c49089330f5a08b41ce867b0cf2292410181e107d204341b282f30ff2072c0e6815100ae10b4234864113ce201c252805a839b1ffc3568803039a36aa0e5c8870fee223443a8a030fbd0546101820d03961caa086c021043a3bca023c451014637440348667001a012c023853b021a24d450b829b0d4e138c32b85f51479043622880a3008e14ec6e88667001a012c086821d128504362288069008e054400380a30a76199c610810c827300ac22880a3001a04e40a8cc63085e020c59041398a76199c003838701b2179c07e873109a634b418e8615027204a2023c02b08a2003402580cf0056011c00b8a451b81011e03484510146199c006804b142e011c00483c109ad011e2288047014601a4006804b142e389c6c0801b0cce001c1ce83090a1e151c23981510b1e11a42388475060e00943598a491dde203c60c85d71006031c35781cd12c10c2622880a3001a012c25f80070d3e0db43338c2102a2344c238832480d31a7c01584510146199c006836700d214ec2e7816b0d4501a618485a300d20d52184c38f0c2a38b400f8dd1061111461768a2683ab02340b381d504c50e76371800d16aa39e4176c00d08a2064c3518d7905da0e72382ca7909fd04f609e88b68dc7201c3488800869b335c531827506e60d32114c22913a2053233acd77147e172462d432f89560e24197462d8c5a19be04b8d58814b029421c86e30e0918b66ac862d015d106e303860900490f263f8866f0fd50e1e25c8dd6857700ac20083870cf9047e17d8a0f136d00ae08f83c9005605ec3ff402b8056150440283c90ffe0aec33a841b005615042ad8e170f8e20043fc87e10d2a231c49687fa8c0b0f1c1de43c98576047c1e38675005615642ad825c823f00ac1e4855b023e07e412c86050d411f2643587c91081096e350825b0d3d0f264b883c88f931fb45f587d48e3f2e041cb4675883620822cfca2909ca1d8a15dc11f1005058e0ae816305750f261e4841b8056150445980a2879300ac2ad81ff0ab2047c2cf867d0c9a106c4d7845b07922282324c3ef0ffd167e01585590ab6047c200841b856e0ef6401825d8fc21f1c3ff8beb0ff905ee1de89ae81df008400f8618805700ac07788a91b1e19ec0bd89470d4609740ff44038f9206b43e2402b81de05ec4a388a90d46022450f825d1b1e31642d6858f023e19345cd802a83971c7c1b5402b8406199c51486651cf2196401582b70c921bd439288c50836113c0e587fd100613342cf8d0481df05ec2d688a918b2235c3328e791b1e080c08f85c50d46287c07786671452196401582b70c921c944a3825d045a2302077c6670c9a0f7c20183e30cea004461d800701dd00c6018800891af235c33c88a918b205ec2d68401056e250c23a80a308e203b42fc89850049235e0bd894711521a8c12e8c5911ae16b473c86791b1e080c116811f08022924460871b03a21be2460c20311821ffa46bc8a902f6251c351808911ae306c46d48d789fe03b451948cf9b9e230e27f86bc918322fc3f048a982f617142d6811f1349205e59387ea8f5f336435d47a784f20a8a320cd070c822412272c817103a1a5443042978e6a3b920d2c8050f5e1ff20bdc69f08be069433386650cb20a5c34f86a10122047c00d8bbd124235e40ae816702c63bbc101863b0c6a2a042eb845b08960ea415b8c9315a605ec27281db0f861abc5c8874109461d8c3be879999a61ff23a0c46d10bd076e101871f03b6106a0bdc17b021218640038a0486d71f8440187990f8d069634f86a10122069214bc69f0d42024432581a58cf2117c00d8163091a18ea08fc54d0b7a1d043d3864b0cf61a7c350809102c60a5c00d836f06d628c408f81a48f4f16f42a689108f43242c34f47418b7a153431d87410b7a153431d864b0cf2123434f4741935a2eea0bdc18902f618d237ec665197d19be3f389bd0fd118b66ac80170116343a2c1c19b04ee0a92042c37311220212280c1ed0f8912b62568763016e13c2171c5830a050b2617180108187030c164438b84c20e2a157c501055d185e00384b90f4d181612c89470b8a18b45a88a968bab152c12f8261126a16e6492869e8a971a8435185c9124900f601e800889ff) (ReplayFast.packedGroup 6 0x1fec21b81ef0f761a6a2bec991100613e42bdc437100115861f484010a0e0034287853b10021ffc401850d886e13e20d3c0ab05420a9412a81a689d710143fe42b38a0e02943fc8187073a1aa420083c5080a0fa400684eb0cc6143477284690d7e175c40382b30efa348a159c7870e9e12a42c98c030ae606c409988010ffa1ffc21b82b28a1b1d7c3c08d230ebe1e043ad87b50e9e198c430884310a610dc17d851b095a0acc11c85a50d35141e40685070cc6135c0c3839d0d5210041e2840507d222b445b85d708d2120434f858f1dca1ffc3ad850d0baa200c53f87fc8a1b080c50687628a171fbc2548c448a0f135c40242e38e0e185c17140a5814a202216ec863086e1a5c4228881073a2b1c43782cf09f227844c887510e0e1ee416e869a89f30b3c2ca89e10eea2a8a272c4370e9e1ed446c81b1056608e42ce869a814b061c403892f100a061c1ce8401080a029226ec0391099029625486a9078a0fa405284e509b913b640688010ffe1f1c5f286fb0fc113961018a2b0f8d137633184eb0cca1c2c39a83c3979a3b92052c02b0cca00340528663005620343fe88010ffe148c21b83c30e9e27841678a830cf5029625486630ff21aa41e2800d03c202940fc82030df21d343ff880d0fc2302440040a5901a1fec33182310ffa20043ff852300160f0c21b80a50e9e1ed446c89e10d3606c43cd421998e6086226bca79043313fc45b413d827a086427f44bd880a157c51d448f8e8e0e6a20fcac71006201c26b80e90802201460f800f0f8e145c20f880f1c3e177c24787fd0752229c5e082f3057e288220fc401183e1f1c07488051b3212f420f89fa891f100460f87c701d2201428b800f01d220142ef83f309ca325c3c182bf0e6a123c6578800883f1fe410187e103c2107a26bc803100e0e7456384d709ba1f1c3fd84a50c3603a440286c7101e00343328da310021ff470b83c30ee21ed426589cf058613b4639844d09fe17f472988b689db1a5c03c869b087a032a1e1c00b0efa0f0a272c5df0c2227dc17988a70ff913763fd855b0d8e168226bc80309ae1ff428a80e91009135e3fd8da31619134e2ac83a9080a18ec3408d15072505de278817709d90dbe00b83a706de2e9225ec66518e613fc5e844b789820a1a229c1a308a511c66a78c5688a70ea468f44518cba0ed41f88c2e889b28d427f86b8889702ac31483a704e510b623c842c888719845354441886e25ea0d4c2d1035110c631a8a810c310e7e2fc8c15073d10b613c8dba873f17e4012819b0c690a366d4828d073d109e27f86be88431934220441d81561e9a1e9c5c11be103a6200894c817702ec07441ef83de002c25986e512462bdc65343c3996e0d9a1e0c55312b90e562a68678870f12dc00443758cca0aea1b9c1511b3e309a1b3c3f305f61cec3ad88ff06b90d9622d84010c9a0f6c35187c10d3d0d564a581f91b2d0d463648894863b0c742724163801a16b42f88cb108c2249422f816311d90d3e2198c26868b068c1d4855d119218ec2d685bd0b8a251c4d2868b015a0e5458788dd05450d061e980df12fd0c760068e78863319a450985450bee24bc47487af09fe04344a78a33097a141c1d48dae8613200c2928808823f128c08f40a5806e029208fc663023d0c1e254841c844325fc1a0409d813a113210bc97f044101c62548884808f116c10b4041934e011a004c04100110186030800880cf019c004402f805e0022013c0270011001600280708007000c03842a7903e20aa120c2410b6616ac739429d8cca339435c86bd0c0e2c7a140c1ff0cfd09064b285b30b5606da110c45d068106de3fd880d01b71b4c404406380c6036c091c665030e09f413d894081b7018c5e285b50b56036c2a984dd0d5619dc73181cd0207022404381dc81b7040c06d81f9096a018c332865711ce00fc2db8bc50b6a16cc2d5858f147623a420083ab0c2e0ae40c38d430246163421986090d6e126c0548024830f199445b86bb0c1213fa091c66503f223a46a187fb101a163430486b70246009406380a91cc6126a091ca8d0ff2041c118869b0f721c443fe880912f21f1a081c063080a28ea06dcb9f00c716cc2d58e510b6a36a40fc80630b6e2f142d589010aaa137428481de814337dc42840638c9e2f142da85b30b56018c63c864f140214347288da900cb0a9c12082a080c716cc2d581f91ca100fe2d9800d0b5600fc6e2405f936613e2024c561153e208a01fc5b713662f1425a803f000600141e18063085635fc1a084750146199c29d8c21064900fe2db89b3096a00fc00483c100aa0d446fc83410146199c29d80db05e100fe01f800d178a16d402f8049036a037c63c81f90502019405180430f79019606f81b5096a199c470853b036e0eec1428a19060e02a4050405f8b6e26cc01f8bc50b6a12d4285805f0f7a028c333853b0442195c21381030c06368409140498b6e26cc5e284b5009219341dd80a30a760a14216834f0af6061c5058aef00ca101405d8025133a02a418c428588ea11c42108103804a361c17840498b6e26cc2178d7f1a5e15ec0128065014601243de4065800e04041ba4049978a021c2db89b31afe16d42d5804916a610046e4403f8b6e2f140328103050a064c1dd84530f7a0d0401f8c4705390a162d985ab001a3712081cbc500ca)) (q (ReplayFast.packedGroup 6 0x1f1c00588211476143c09e87f91a06159470b88050d72186c25182fb08d2279c1f38a1103621d6c3af87710e7a273c4e683150db60dec3a4839a830f1ff41f9800d10020b3c21b819509f21d4c403873d1a06305c402407b801a013408c812b0ffa0fcc41086650cfa07ec401802b08e60dd46a0858f00f61ffa0aac00d056e0dd41da88668257199409e804d0232252c51d850f0cfa07ec5ea85471c2e200c5b188db09fe05bc2348c6b0ff20034402880110121f1c3fd880d1042128c08b818f08e60dd46a0858f0ffe201c1f785d914220bcc5df870117461e4415f8a530c3d0316062897e823304ac40281c30cca013433e8a3b0a1e05540958803001a086c0fe8565005604640c38e170ffa20044068807106e107c47987fe8437200c0e18665009a28ec0aa812b027a003410d855b052e11a44108e17094600343fe8801022e0fcc6b942978d7e0d2c316421b8cca01340ff867c83871994026867d097a22b43d78dcd004a09dc0ff4123873a12f40268a3b0ab2199433e81e10a1e1fe4401800d0fc2048c70b8a9514520ed437c876f11561332091c1230fa105563328203027b1aec35c827b09fd04ae332804d0cfa0784610894d100604ac085813d0ff2340c00687e11002201c4048d9d076a20341ba83bc8257013451d85490f8d048e43388631b3a218208cc27704f2009427f8154822f0e7434a81230ff101e60f8804d0cca252c4748473005613fc35c862d025630842dd8612809b04644018401009a340c33281170e0e046403c87ff08e6163c01486a9078a10141f4807b932200343fe8801100e20243e382cf0386002c25289b90eee1de401b86e70e7e1ba44f089cd086610d461287ad194e1fea03cc04d00f201ec13b84ff04f2086a03dc00d0cca0fa4200840500f601346818117005204643fd87ff101a1b4c16e4119809a045c0148d0300f601e420284010cca046429d84b30baa07e4171834b0ce604340f28e67012e18ac24d421b92a2009208bc04d043614740f085410056045c03d87f90d5210041e2840507d2199400687ff0ffa1f842768beb1005086e08b804d1a06100420283e90d520f1440487ff0ffa2eb440387e1100600e416784a51949045e0268d0300f601e42008405023212cc14b82b3069607fc08b880d0436202208bc4b30a7617dc5ff8aef022e399c4ce42b3896614ec3328277126615f214bc04d096614ec08c807b00f21014332802b13520d2c0ff8673021a025c0f2849b124a17243c941e5935a0eaa0aac6651195013603d87f90d5210041e2840507d2385c02681550e761d6c3be8ee508d2079477284690cca00343ff87fd1002201417d846b052e1f1c291800b06260b0457189dd09e50a5e08589cb0aaa24c403484ec83cb01ec03c84050802199401586b9135223a40f28ca282ab013470b807b0ff201e43548401078a10143ff87fd100a05544038241096a259472587fb09fe25f440486d3101a079637581e482ab0034400869511b2139410180b98baa2032026c803080210141f4800d009a00ac40280b90e9e1ff43ff8801101a0b3c4bb40b980561aa41e2800d0eb63b94234897d100e1ff428a88010ffe1434406404d900a003420284010d520f1403d87f91012385c1f48ce909461ffc3fe8801059e0bec34a80b90e761df4188831319a6013430e8c3e81730b3c25187710e9e1d8c50a81c313c2080c1a7880c80f701e4332827b04fa13fc01286b90bfa2024091813d017228a403d807904fa09ec012866509fe1ae42fe85d7071209d43548401078a10141f4880302aa07c43ae858f148a2f1c24d8433162a1ffc3fe82cf1375055642c887d10922a543528c96817301ec49d880c80f701e413e827b004a199427f86b90bfa175c091839d04ea04f43548401078a10141f4800d052e0acc3be87b51012337c3c3874f1c2e201c2c98c03155a106405c88090b2620042058339066a1a6c00084df00f6055437942b380f209f413d80250cca13fc35c85fd05662022036c85110a620ec28d806c856704f409184eb100e338c402429787d20acc14b87828567036c62140798d5210041e2840507d21994006818700f204f435d8219116e175c785846909fe12040c28ee50ffe1d7c3c0813f03e206cc675880d0456088c6218083000a000c0178657094213144e581070566325466e42b38da6211209fc6a9078a22dc2348ee50ebe1e043ad874f0ffe029408e8dc31aee2dc409f8802814b1aa41e28ee50eb61d3c3ff800d014a142c2bd89c0814b1a5c00687ed10a202844e088d30e9901e60c38401080a0fa4052850700f2135c3fc839d0d520f140068e1704060acc2b083c30a3613ee3f6853510bd0f0e2b083c309f61fb429acbe510a113ee27d88068787217c78c88608567080c70b87f90d520f14332800d03c20c941598a510b3e1d6c1e142b38c361f5408382b30fa21f3427dc2fb19cd0c960f487e084371a5c3fc83e90cca00340f0867709da1994006810b056614d4080c4fb0afa008c00f8101064a086c1568afa8a6b158429a88010b2a213c6ce87e88b2b10dc27c8be50fd515f657a84fa8ac320f43f38be510750ace43088530fde1f5c0f48be483df04fc3ff4079830e201c27583e908020acc2838697014a186c0c3839d080a19940068593100a1c1c2b089010ffe15f440087c700f2) (ReplayFast.packedGroup 6 0x2e610c86c71052028c38e8237035a02e44e187b6843708dc0d681c511f206fc01c8d04843320043ff874f086e27020ffc36106be1a6a0fdc019002a119a0fac447014500c615e803083df14843ef41e3894e06c437c406b888e01ac23a89b0809321a40c9804883b7101448c402d805a39ca0e9c861086e214a01ec4b503a600f45e284e2831f30c401189be805b154c4d4802c8317028c63188e0816705c42d385a90de61bdc38c8191047a02cc000417385f61c8438e878102ee0d9a0aec52312922cda057c4051299018e2c3858b071e0d4a016c18f080a00840f183a500c6308433c864b0cb202bc3ae8473017e2eec34f86a10ff23bbc4048c93124a118422d868f005a057415b81db11721f0c2eb86cd0d5e11b441540af831e02ba05fc3d70145018e0f183a5080a063c010806316f638d473940639122003c0f183a1080a063c610867916f6192c3278063065a0c3405f8d170482152c2e840bf800e2244010876d017e0774641845b1ca1018e3278c2111220e9401081ef0316183c03188ed05de10940b941ef9122001c16c82d70eda02fc64181dc831730840f7818b0baa26820f7c3a1074a07bc1c282410146266c23341ef8c96172c0b98e1506a61e52016c02d0ff1078e202800f18420e4a0e1ca7300490656011801f08fd063e1d48559080a003c4538331055a0dbc0c782ef01d20e4a0c7c559080a0e541478b7a8317116c2108b7708e60dc45de417f87f205fa0c4cb571d1a1d6a0bfc039187d05b64808bdc825304a440341558cc204fa016c02d100d04fe010880e8253008440785db1011048e200894a824314ec576411d8cba148446c88d0822f14dc0fa890281cf19a45d788c281b707d41fe800b0e2902e634b80af8042394203dca3f04be01ea052c4b9070d01ee2328a3f126a039c03d81dd0ca636b416f84e680f728fc0738465126a0f642738c51070d01e61fa8902809b13fc3978024805f038c094402180f21994026867d001a2f9c05c84ff015e09ec37e8185004202b414c822301fe089a010c079017213fc05786fd030a05fc13d804d0042244c332894b072a28ec2a98809135225944068be7073a0034151822d048a091c08b88070b26029403d81ab0d3608ac3dc8003000a1d443bf802f023a06744e087fe814b013403c80b909fe02bc37e817f1d62378c13d82a3048e091401089a912ca244c51d85530cca0e54234880d1296003421980db0ffe10dc41e83f30149036e026866500f2252c06d8020822f013401089131009036e1108ccf07c902e64b28665009a008433e8913072a1ae445b8ca3052612aa057c04d004201e4332894b12ca28ec2a9850f122613fc13b86bb0bae2014101839d001a201c254882106461ff203dce170952164c34d87b910421c0203cc7fb00420134332839501b602e402680210cca2fda010c04d0cca01ec03c8021129602bc014860d0c1613fc31686bc818b006c6a7849506d20f6a057c0210cca013433e81fb1476143c4a5807900f6175c4018565005617fc2fe85f10c4a13fc012839d1452125424e8433012e08643fc880d158e107c6df82310d361ee43b981ef0995008603c807b009a02bc2fb860d0c16135c27f8025004219ba057c07b009a28ec05788b7031603142fe86251d5a0092062c665009a19f451d807900f615940fe862d00420cba057c665009a19f451d807900f611e427f86b70c1217fc0c481850aca07f408b812300f20e7440180c50ffe02bc3fc83ef027d0316332804d0cfa28ec03c8565024228a4287807b0bae200c1ba8a9502aa0afc1ed86510caa03120aac4cb0ede1dec0aa4123801a0eb415b83df07b634ac6f181cc822f01e403d84ff0bfe11e4332804d0cfa28ec2b2812103fa18241ce818502fe1adc2eb88030866045c54a85cb101a048c6a7816d045a1a6c3dc877f02ab1e64402412385b61b4c6df411780f618241ce81850bfe01e4401800d0d2e0dd4230892502aa02bc3fc82510c62088c07fc00518ed02be3ff8e171452081410188090dea23143fe89bd100d01e609187e10cca013433e8a3b0a1e045c03d807909fe18243068a29073a17fc23b8479100600346358e1716c60554406837508e60e2c2c780af031e1a8c492845f06ae03fc64185750ca619540d58ba3057e202440382bd100a0bcc4fc418f977a224429440ff861a03fa0c3c45b019d04ae38d89ea824706fc332804d0cfa12f408b81fe82331dcc2b58806822f0134332894b00f601e427f86090c1a28a41ce8803147619f428781e11c2e045c34b834d06ea05543fc82030df21ffc38d87e1162204642c7825a82331bd44628e951745045e03d807909fe18340268e170cca19f451d850f03c6252c304839d030a05fc2ff86b708f2175c00686a9152a172c08b82030245045e0078a29022e19540d58c771c1e046400b80ad1d6104660028cb9168a089c1d282d5045a0a6424f832907c210cc17983c50dea1be43c087b30d3615a208bc2230456091c0028003005e275203cc07b009a199403c829d0cfa2f5457486bd19e60e84651407980f622dc0c5804d0cca19f425e811700f207fa08bc66517aa06da03dc12b02321994026867d03f628ec287894b10061f1c3fd807b101a061c3ff8117083e036a08bc803009a046403d880d001a200408b812b0ffa0fcc332867d03f6)))) (q (q (q (ReplayFast.packedGroup 6 0xea414c82f304d10a9e17d83eb12f50a96255847f093101160228aff0fa50a7e36a8808853b1b2c40741798a4221e20acc17902b104e6121813884bf19b448185810fb2085c437417d90c610dc42a41498d061a1a097c0e503ee068c2a8812f0292097c008414983ee154407281a3025e36a42df82c909d102fe0518401017d019e2a1899f02fa24ba02ec1490282019c02e834700350a663ff880100720fbc2368440852f10fc56c42938cd20132147c4a508a10a2e3d0856284ff15741d48a3309fe232422981a30bfa0094055841d1122126a026c44d146a17f4026427b839e2cca133c0a507c5097e2ab80e503ae194c4c38dac81e7114c1a285c312410216358808501e50186030801a846f193c124875d010a1a8a118c55112b5089e16b83da843b096472b42178a5a240a02dc02100b5081676a84750855074e0fb8702821b138427182e701b2038c10b801a815302a4086880e82eb1d64657410d8d860872073c66901ce08bc3058ef8816b19a4300822e815301a440584fd001a01a4054827b021a02a43da82370d1202d42c7869b0866003435480690d2e06b40df820502ea13fc2ff82770336089c31c823103c2074c1da886484630a7c6f9826683a7143c32183ad0b1e1c743b881c500660f7c1f184f7057e136c265883f08a221720bac10d01520eb43da82370d1202d42c7869b0866003403487290e3a06b41028ee901e61afc135827912ce10340ba886481e73ba4079410d851602a2079c5fd183602ac01240a98d1206b405a821d0cba1d8c368820500d21ed411b858f0d3602a4006869701e60a9c08680a10cd208ba086c4a90946074c2d5884f086e2172079c689035a02d410e865d0ec61b4410280690f6a08dc2c7869b015210cc38e810d01e636141188ee90d7e09e40ba423188d213fc113819b0c72143c118849f0b060fa41ff81e1047b240c46987a28463327c05685cd1451089e27f827706da18bc243848b044d03ce41784a9094603cc2d5882c844f112400d8c2d1b0a0f7a086c689035a087432e876309421b4438e822708ee13fc497866918aa043413b85390f9627bc4164227840a06b403480b50f6a08dc344858f0d3602a44ff4175804a0e8c24d8c5704fe07b43458295038a173431c803307c62db41b8871e815310cc00685f10bee17f42ff862309fe009424d80a90b9a38342cf40b5801a01a40d680b502ea17dc11381750bfa17fc01285f7016a003403481ad0cba1b441188279105e09ec6014231846219740ba85fd0bfe00942fb80b50ada003438e82370d2e06b40df82051806167c1c080ab047a031c50e81e103d60a940d18500847b17fc27f823c846305d42fb80b5001a01a413d82310bfe13fc1ee86a9078a17fc27f85d7001a0ed4147845308e20f4c12f428f907a147c1c189f684f70ed413d42279c1a089a13dc8650da220aa12fc0690e3a21943e889ef10b908c61da885e82eb02d40348689035a08141188174844f21ec1138864846308bc334800d104208c212dc6bf1df224fc1d181a1052a353c24d4231835a01a47038c03100908be35d8d830d7105d6703800d045e1b4441583b518061d8c41784a50cd224bc0ba882c845f381c0068865076a300c3b1887b094a19a4497887102eb1ae4474809f129e15da05ac069046e06b405a80f302ea0876034880a82eb17c43448729043a0ccc00687610d2e1974368882b076a1d8c25085870262082c13586bb0d7e109c326846908ee05e420889bf1d1610cc1ed82a681e703cc44140b5801a01a4394871d0f6a1a2411b81ad040a05d41178883158e218443682310cba27bc34d88f90fae10ec21e80d50de602d42cf82518a8a10b41cf422f801a1aa403487610e521c743448237035a06fc2f8821d0666094407386bb1dce109c1178e070c9a11a423b8e6503c226fc1d48483090e07141ed83c5033e137427d87630822128c21b884e84a309ac13b8c2309fe04c463886b8845f17c47738427193e160a0bac0690e3a08dc0df8175018e28741178230848b12d46a2423183da220a0bac23104f209dc01284ff127e0e8c2fe81a1052a18cc24d849d1a9e153c122817509cd091649c8e09055a0e5a118c69704623ba435f823d8bfa009411e824507ba138a122c0ab111e00343138625083a126c24e83d5112508f61ee84e684632c2435480690e3a1a2411b81ad08ee13fc70685ff1cca066c1d48483090e122c152863503c2143c0e280330462139c1f284a1078a1d8a118c00d00d21ca43448237035a0afc4df821d1106218443b8843076a0fc45fd8902845f12d42f885870f1a08ae2a88c8a844f0ed46014221871a26fc27340b5881a0ee405a8b6a843b16242c281310c9627d4105412d843a0432034c069027d02e60fe8a8880d339b405c84010d8e1c7411b81ad044201a4416854d0d02078447c81c5018e00cc0964069817203a43638221105e197c38e8689046e06b42518763080206fc03481c5076a00cc5bf882a844302e4200871d046e06b40df8c1f043623e40e280c700662a4c096c4010a9a0e54325864d025a23c210dc1bf04330c943e340b9817208640518667037e088410d884f184224cc29d84b30201086e11080b90e3a06fc26386c510aa12dc10d81e90f9d088610c80a30d8a1c7411081ad046e277c2a08549045d088611b81ad1385) (ReplayFast.packedGroup 6 0x24cc0c98017129607e4043804100ca02b424481d51d763abc0c5408784aa36a412b89b30692285c32b80871de2007c72381a68083077c0eb80411b5904a6251880482430f1c12e41018762181205fc4bb0bde25bc58184ef163233f4471406d896601b2057c021101e005c20280af072a00b45ee40af8042203c1e380b9015e1a6205cc0211bf502be2ac83a9015e33e413483910319016e3998b8c807f028c2598193007e07d470481208083320c00a85088057010402d802a810f318c25d82848057203401588088083203405c804105da20043ae858f0ed224ec00b82bb03e200ac40488070fc2200c3fe87ff0a4e129405f4041901a02e43fd80411352200a036c017126214ec4838100808301044008add0056005c263806d0246252c48081f907d2143c15b8087035608744c587ff0ffa2eb4063803303b5021e0108a49005604a440787f90d1e201c40484a50b22021a036c01705760084020880f0ff21a3c0ab87e9035a0adc0b98add10a61294015885514061d8c3e7877d126601b20b9c02115bd055e010804110020ec4263802b15ba04a4407868f02e621143f3884302ae06b4252817f05561f320bfc3b10d1e24cc420865f010f1bd43c5808682e7008402088010762131c0158add0252203c3478017059e0fe40bf81fd126619ec514850f1c3e22640b9417f80420104400802b15ba04a440784c713220ec434782910cc205cc0d68beb0fae1644479417387f20ec426387ef102e2ad41e48c3f0ede00dc0b940878d1e15c42b983370672021a0b9c7850df215c42b981b106720cd409988b0817f0ec40bf40b9901a005c202867d03c219e42af85530042308405f81730056082c4a58add0252201405c826b0d3a1fe41018809100e2eb43f088030f8e27c4103876a817300ac404820b15ba201c20280170cf2157c10587c7080a005c33c8553100600ac6108405017e00840b980171c3e252c56e81291002203c3f08b7d01721dba105c021101e00ac17f40b9922e2092016c017128a02e40164181801a12ec30085050a060c0c18083bf0183060406041b5836a32a2102c5bf064d07d601f835083b70b3c48f84d083ab36b410a82a914360a820e1c26b0415026622d808d02d6006c294836d092a02641b883db12fe36e43d68cce833b209c365884a832f19441ef40678a8617dc0338dbc832b0c6c2134173901e0e74434876915a503fe0dd812d183902760d98be280c700340318a5d0446027407f4169811e09840ec40f981f21bfa0b2c6e105ce026a0b0c7430679057600483de81030b9c040414b802e10041ca402f82ca00ba08fc99b199d04661be83770629044e273873709d104361ff83e48207075427340ef8c7e082a06ec54f1669032e34f86a108c62482043c135026e227a040c5bf09d101ae06b81d280d316742cd86ee80c709d411b405f8c9e25d407285cd1cc6040c24d40578c9a353c472801a806b1f6436287dc802f199c00b880d017e199440780350ff21a3c5ad8017101a00ac40485dd0cce1964400882105fe0d9456e89a90ffe201c51488030a221c343fe840509820d543e387e10406280a01ac017101a094c00b880d03e21f845ad8665101e00ac40485dd0cce196417f823705da092413588011486152c5bb868d08da200c2888a290ffe1abc64a87c30ffa130408c4017854e20240ed8665101e1a0c5ad86590c9e19342008169002e00d424b85cd04821ff422e880700ae0bec1f983df09522004410808d010e11b424c849f13ce06541d181c3040500d600b8169054e20240ed84010cca193c326841f14de16c422e8a9107be02340438499093e113c1d1862318761e7423f8423000e0654539814a802f0a9c40481db0cce192c065801707820ea4269841f0c6617cc0c64017819605a43f082a71012076c5ad8665101e192c3fe82fb002e1384271810d057e0b9c16f878d0f8e148c01a88070bbe27dc3be878300d21cfc3fc805f0c660e641f9831080bf192c27082e705be00d427184010cca199c327864d01de017c6a7819d07be37f404382a480bf1994333864f02ce0584132822304e210c201ac6670c9a192c031858703ea35c410280dd00bd005e3fe80cb054e20240ed864b083e005c01a85fb09de006a01acb5b100614540ed82a71012107c17d81690fc21004332880f0cb2175c6b889550efa02a43fc806b0d3220044108c1f0069005e20086650c9e19343258017002a117454883df05d62db40468081010e001c237889b1a960894152809f0931032e0b487e1054e20240ed8b5b0cca203c32c850f0ab615342ac84d510061ff4059c801104200d623682fb09461f1c069821b00160fcc0b9815d023e31b401a82cd05861dbc38780cb0166044a0b4c2a71012076c2008665101e1a0c5ad864d0c9605a40cb8803083e128c53782ad0a1e156426a87fd100220841f9846d195e31a43ad85d70ec22aec6ec833311fa1082156c1db08021994407869712320c820cbc54d0b9a065a153c66518c9076e332880f0cce196405182a70ffa1a5c3628321055a20243f0855903b50a9e332880f0cce028c400846d0ffe10dc34b8b5b0cb2193c32582fb07d61d941538189100600cc15f86c506420acc40487e10a9a3aec27085bf1b510ace33380a316b619944078659055a1ff417d8298855b1a5c1908e6d0ab2)) (q (ReplayFast.packedGroup 6 0x17dc054880d045e02ce00b8709101502a61498017101630cc5bb802b1b1a24b42de822d08fa0c641b540978dbe1d9c01a800d10421ff44008029100e1a441e3801710161dec3938733007e201433482930ff2025c50988cf0d2e2ddc015846904d6111411680ee812f00d400b880b0052201c3fe877b007e20142fb8669101a1b4411787fa807f147c4fb4035802e202c4048f1b0ffa005c4058531001a200401488070d22116c36a87fb13521eb466b880308fa080c147402b9b1a05ec101402980521f1c00b880b07fe1ff401585310a3e202401a88048057005c40583e900520ffc01587fb0f8e00fc402829f006b151401a403f802e202c1f4802907fe00ac0f987fd001a200401f880d18661da42d983730ff2080c40186950946114201fc3ff002e202c1f480290e1200ae00887fd0f8e005c4058ae5016a203440289630a3e193c01587350f56321448187e103c21b3c56588090be2068c04b8d0a80572b9440689630c9e005c40587fd016a201428f800d1042200477288ff08d200ac64289030fc207843678acb101217c4537825a805703d4572880d12c6193c05a880505f6005c405851f02921f1c32e87a50f521e04256802b02ca200c251895302ee03e2015c01710161e943f080a90ff2021c27e402987d2005c405810b0056200c25a803f0be216ac2c38df101821ff429b80b3100a0bec00581170f521e8c39e8759062a00a41cc846904b6376a059c6690aed00fe0158803002e202c404803f0b663c6a01fc809002e202c6198f1a8057005c405802b101200fc57280b18daa1fea01fc02b1012005c78d880a806b12ec33480fe80570ffc3fe861b002e202c296800d10020fa432e81170f521e8c39e87810eb200a4234846b0376201425182fb02ee237a014c00d1042005c405865d1dca0f9c33480b5183a0a4c0dd82f3013e23a40de4017827e00ac01a80170052201405c86971ce22f543fe80b10802107c40186c5156200fc3e3851702461f843ce80b2817302e440680b101c6052c40440b98d2e00aa014c02b00521ffc07480b881c71b1409f40bf8586132a01fc0b100560084200803f1bf500d601a87fa81631ffc014802a812f0e8c1d38e991b5224a404b80ad129e1cb2057ca6f1ae218cc5c5831f00360d0c1cb4035806a00aa051c64f045d021e13a84270bfa0094055844b0936353c22c81a104e501b61d483ff1cca13fc238849d034202ac6d340558a9e0b941ff83a900960cc4071800e8097153c17283ff0752353c13d849080930cd421a8410808315440d185d3191500fe00b855b0cf100d60108b0c805303b401f8021101e1b140578029010e0a1c4044029809201041f48035007e008440786c5015e005c0148801086e012c0fc89010a1e01543fe84f91005015601f80350042203c36288810f6e02c2025c7e70fd61fbc3e2852f09f100a61e380a30fc200a44044049807e02bc1d78803037e0482020c03f015e005c4a5804102022002020c6970042203c05786c5007e005c4a580bf078e2534051403f8042203c36387fb006a008440780af078e005c49880410146200401f8395199a0fa41d7846d1dca1d6c3af874f0f0230045238e9b1aaa0bec30885230f8d00fe1d783ef007d0106057853b009601b201fc021101e1b1401a8881015e0f1c0518cc5020e38941838800806b008440786c5015e1a5c1e38049002e15b4020803f10020ec421b8055156203c44e583ef02aa33344228cc5006a041c0058e2508da32bc63681890eb61d7c39c82cb05821d843c08411095a04643a24155815e0fbc0208021101e1b1c02a8ab1078e00fc400843717ba209c41787bf08da0bec15f818881e301541e380af008200fc4008021101e1b14078854d0fe22114662803907f2055460040f1808209041e380af096a008440786c709c2138c7048b4b002e24c43fd4055815e0104010880f0d8e14ec025806d0ff5012e010880f002e00a40b640418ada008440786c5015e1a5c1e38049002e012c02a80ed129624041f4850f016200a425d884501e221bc01a80411c7a0b3c400817d08da27840c4874d0ea60bd417b87330e7a1044585835b091e0cf2058c803078e028c400843701da0ebc0108e1f002e2404057850f12960fa40fc86970092203c0ab88410f9a02c43b7877702c21b9c14b40b188da128c21b8697167232840b0874d0dda0f2c0198037165602c43cf8ee5035623da0b0c46d09461dec3998c6d0bd617a420882fd02c1055e1e380a3100210dc1d78021002e252c1f480af101e0b3c4f0874d0eb233ec010880f0e823b92076c021162501561e38021101e02bc0258055014620041d887c901da1f9c67d87ea81db008440780af00961a5c02a83c7014620041d887c901da20fc66a80390dda05560ba874c81db0f1c05188010762097205fc7f1108a21bc01a826d00720fe406981e90c8e2c04391406583921b7202ac021101e1b1440484bb009602bc1e380170bde15044b785fb0a06030402a8d3311c501562a08017032602fa025c021101e1b1c05783c7002e021c03284bb0a92124c499867917ba1f942f78b030096055417980ed091a36bc02a829880cb021c010880f0d8e02bc0328287104e20b467d882e80cb008440786c5015e0192043c021101e1b140578017146e1c1c032c84510de33ec66240418146) (ReplayFast.packedGroup 6 0x3d449041018202046c082410d8cd21c1435e40dd8a7a12cc145400d8c0219a46e6800d1839015625485e105f1012e02a804b0b82037204cc8391a1901be04c8c32802b005403740498d220122001c409000500162048004821710241a9410788120d62082c42f10010406214880081ff10ac40040f988ae200207ac455100103c61dd8800813302645bb40ef84320daa037c16b00dd03b605c8ee480930ec402440db8a6e036a075c2590535022e448808a80e31a44038409f833a027a074c30f0351038e184804e81bf12cc0cc406587020192060c501015d02f60f68d20802f005c08940bb802e2d2205cc017033d02de00b8e06816b005c57540af802e1f6a051c0171105028600b8888813f005c4234087802e215a03ec0170fe501d600b866a80cb005c43d4047802e21c2014c0290ff6058c40686d1009d003600684bb0376027c27f894f030622bc17882b5077d00ce1fa865a8063005c0f9880a805317c4117802904f21ad477c8031010e00cc6c9806c8067005c01482790be208bc35a80e7100a3be40188087086601941d18275008e2b7405980a3001a1aa41e28be9009e35bc564890300ea01f40fd8032810f0e8c24a868b015d01f6146825714dd00ce00b8be91ade2b2448187a50ee21d3c3ff83cd006601d4401833b152e031c4e28e2a80eb005c3d28e0704062b5c4014031802e019401480e71df20e8c2f8822f0d6a011c32585670c6618e42778a6f052a00c2032c01700523be41d185f1045e1ad413f81a3127e29bc2d880ad00631a2c24e8d4f080d00a600b80470be208bc326864b0146039c7738427193e11dc0cd8583054601942c68585157605144488257185a020c018820104fe2d7401483de8063005c100827f061600c2032c0170be2109c7738c9f0b0607840cd82a308ee11a4023822f0c9a039c00686a9137e019453785af0afe22444028c2d06a608fc1f18007020a0f1413f819f009e0b4411e4065802e07840cd84690d52399431a8e8b0752120c28783db078a067c11e804f802e202a023c5f1001a12d42d580b70b0a019411580471dce109c1c684791cca26fc01f87b0808f17c4032822f008e12d42d58585009e346435a825b1c11019625a85f10b56161405b800d1bb60e8c4df806517ea009413e8d1880cb005c2f885ab016e376c1d184b50b0a00341d382b906a6013c0328333016a1afc213816308d2121c09d80b9010e143c2a8880b0d520f14059800d10023a8c44b89030f4a1e8c3b0875908221ff44db80a0808f02dc2f885ab00fa12d42c28047001a09d4115892b1dce01d411040b98b5612d4271818f0469019633486850a72019205bc5ab048902d60ca804c8167052440640a98bfe0092052c3fb07960f3401b8b2a80f701ec3514097817a056a043c58511360d1c548801a806b130c01a402b947e00aa03ec4c3198101ce05284d91d11019e328807b05ce099a031c4bf0c790186496824915ca09d466b86a1147e118c232815f00c5017612181b303ba07640fb80ea805725fc113802a80a70ea40334051834608c2027c3a90a9e18ca023c147028201740128343179e018201fc3a3074e00946d48ee904ee066c76c401d92fe24dc00e403583723aca010c4b30a7a00d447582790bee008440480b1101500d629e84b30cd204b435c402d9a6e00b4172847b1a9e0432016c53d096625740e7864d05ca11ec4ce80350176317c1e8802d05ca188c248402d808e0f4429e8035039e00fc010802d050100fe0e7864d0a7a00d44bf8dc50a7a12cc4ae8181023d00d6172897f01be2672015c97f07b60f7c1708305003500764bf815c80270ffc00688010052201c34886a907d2005c40587fd104200d430d80130bae00ac3ac804f003a05bc2f184ff13fe201200ec65d0eb20dfc3bd801d0f1e17b428f82fb007e13c2027c0171016197400688210bae128425284a91006201429c86690a060bcc5fc83e6807f197437c80b701f2045c48a88de8057186c3fe801710161e8c39c80a9100a147c17d85e30bc2240c029835c802700d43fe8029100e005c40580130ebe1d643c080a9007e2012009c035001a20843fe8029100e20041f48017101600ac04b801300e6013c3bd87270e6600fc40285f705261fe4028880d128e30ca028c0590d2210f411d841508260ce419b84690d7e09ac106820f036204d444f404f801a20843fe8801002e202c3d180a9100a3b9428f8c85007e11a43f0878312e22034059843d12063ba40438051009e1fe402c823b00f9025e00688210ffa2004348801710160cd404b87a3015220142548c85007e1f843be89710f0e20342cd8570812f003440083350d22005c405877b0f0a1ccc01f880505261fe404b880d0876166c20881e70ae211ac09b8135095e227a04bc00d10021a44619845b1726163c36088028057003441087fd10021a4400b880b012e1dec3c28727007e201433485f705261fe409980b5101a2ddc01588cf045a070a05ac1330d22005c405865d0b3a08e42b981e70c8a12941088803081e28243424097801a20843fe88010d22005c40587a30152201477284a9190a00fc23487e10efa25c43c3880d0166167477480870ae604cc3fc4013801a20041f48017101600d430d87fd00261d2c04b87a30e7202a4402851f05f623fc1cd831500a6240a054c71b0cd2))) (q (q (ReplayFast.packedGroup 6 0xfec01c84c918ba100a000c06f15aa3174000886d10a61fbc40e852d07f6034c0d683b31205000662e806f15aa003c34680010fd6213c40c83b107f600e40d6808b01060114236803b0eb6110c179832b057e0f3c02c874d0eae1ccc3498725009212bc0334083835a00e41fd83b1136a240c21c84350f4a1c7457e80678192071a000c06f15aa186c0008649061e14b434682170f4a1e8c3b8874f01a2019c3f487e3076227240f180a508721bbc252846d0bca020a033c52d042e1e943b880d10e3a1294069808d099e133440a8597035a1c4c57e82d30de50006296806f15aa25a410b87a50f521dc43a7873d01a200043f487e707622724167800b062e019c1e740018a5a085c3d2877101a21ea4372871d094a001c14480d3011a0004267883b0e260b34044407787f60232000c52d042e1e943b880d10f521b9438e84a5000e0a2434b808d01a6133c41d84cd01b62b1416682c302e2064403b80010e2d022e6b78a29185d022637b800b0e32043a037c0b7000e26a40128c5d004a25c40458089063a009400380f3009e074410180c1076a02e43b1806e81170084012406f8f4a053c48140218042001a030c92d000d009600a804e8043044c2e2894701ea265a00bce1b0545005600380170d5220d402987ad0866005407389a91a82040c22d8925023228a43fc8153078a19743248ac904be1e943a787630362200c05287fe802b001c02980eb11f607dc0108025002a006a012c007002e014c3d688fb03ee022c13b8279004a09d412c8b6902d2023c3298deb1df6291455c841b0d71014e00389a900c2024432480170112144406087e100a620d2030c0c1002e001c3f0865d01962b9404880610a2228a4101831d16ee116c116892106e202643d2890307d201bc1f240998e3a1d8c0e283ad16c9024600b80e7000d00ee0d6846d0cba1d3c38e87290ec22b841db803b0466012425884170de2374c19b856f1676084a044cadd000d0086003845b0f59005e64c8808801b001c22d8cd715ca03c408989a916ee05ac4f1892102020452003c0cf009e003403d8007172610cc2de8959005202c405e865d106a03b41d880170042201c4928691095204740b3895f0f8e0afc5f74021816231741014017802e2012003c017016201ec3f080bd0cba003441a8007053e20a44178833076224ec2a58519023220441168903035a1e943b188d90e9e1c745d38831018e16cc59e869f057e03e200bc00d0966152c00b8b930b7a024200bc07b021a003449d80b10a9608b433488e9040612cc3f080bd000e005c49a889101121ffc04c87a51206143c096849b0042079204cc71d117d003602780cf001a02c403d80bd106a1aa4003809900521da410181190a22240c1e287a50cba1d8c09488028133003451480b100f61f8405e865d106a1aa400383c501323174101831d0ec603ba04cc0bd0a22014e48187a50ee21d3c3ff803b0a22200c5d6833f1009003600683ed000e20a403d809f1d46041418c8052801b01ec41a80ed0762003404f831d0ff202c4101810d069619a405e865d013217dc50983190f5e11a4029894f008a240c3d287a30ec61d645048a86813320d41d887e1017a197414f8831105a20cc252852501321e22081c9710716040a04fc09f021902c6058804e820b1b5442a40b1816225c4404410388e620d412781b30d4624940af8575191213d413e80ff8006009a076c0070ffd0346252859901a21332067c0070c91023606986910762129448182af0f4a06bc3b8874f13a6133c01d8b2a81071a343d287a30f0e1d8c48b81e30d5e09bc081403b876210e401d4067806e2cba015ceaf170a2eaa003c0670106072c0a88a3d019e20d422d88a304c6023404480ed07fe1264015819708ee11e40038d870216106c2c640ed810605440e58067019e00a445182630112116c51e80fe819f020c45e88ee8107020c033845b16ee228c1ff806f07ca0b9410f818704c60ea4044849e8107033c33a80670106116c5bb88a3172628f4131808901fd033e0278067010602f432e8835019e28a40768c5d04060c7405c8b5901df1e94401865b100903b6041845b0d3e228c2e78a450209033e0418b77045a116c03387e1017a043404f87f9019e06b418c80450172240c3d2871d01dd027e3348e550c1604f2041c8ef08b62e4c0278c3300ce23bc04f8947053a1e5c41688310a56129403387e518ba20440d6831d08b62ddc2288082800306bc00040e9876a03b205fc0e9017d046634a87f881ff004c0e6408381e2023404180ff07c5019e033845b06e601ec6c684731c6a0e2c082c36d00262e9203dc7fb053a013a033c45b00ce01ea081c2090af20ce419b889e81ff041458380fe80cf2ef412783410b8e0b9c033810307c503f600e801a805f010c06f853f12360b9c16f801b001203f40174117824a049c2ae801081b336b46c88008806b036407e8034818311f402740a98346322c54080a880b706fc0f580c080b310e402c805b0795024604885391612081448740ab815617e206ec19b030a18da013c005004d00662a881a30156256c13940178a9616e40b3801901ba12cc3348117002e046417440738aa201ca08cc2b11459045e259853f16bd03e621983ca80e703944b9807309d103d607c80f480b7016c3a640f581ea006a089c6a10d3e) (ReplayFast.packedGroup 6 0xfe003802104ea026c047803100260144014803f170a026403480891482025c35f80230336233424580170b9a399201fc0210052001c13a809b011e20d4009804300fe02542e68003000a00fc06e814d00120222021c03100a20a8c46681a114be025c03480431585014e00380711591009e00e855100e602042e68043010d004e0068007002a004c0138b6304ea0432013c01500260a4c0034013804e004c00a86d10ff6001c0288031011e09d45c2809b198e01a2013c6d10ff6004c00a803b14522b1c003883500a200c404782750136331c0348043004e056420e80fe804f010c0038275013604c4047803b159220d402a890300a6175c35f842708f2050c01340538f4a1e1c029880680ab001c13a809b07d202e4036804d02be015a01dc6cf00522022009c03b002a1c2400380510062004c0478b8500a900ee384800700a200c4009806b012201e401d80a100ba005441a808f04ea001404d801f012d017600380510062004c035803b014201e454e8075106a023c0028095012500ee045805c805700ec03b401980560062039c0730031028606c8018805f00bc00c409f92d6006202ec05d003102760538018807f00fc00c406b80d6006202fc05f0031026e04e8018813306d400c409382720062048c1d3003100f601e8018811f24ac00c400980120062046c0df0031022e42d80188113330c00c408796460062042cc7d003101e6565801880e3295c00c406f92360062021c043003101a60ee801880ab076400c405183660062024c24b003100ce12680188063090c00c401d81ca0062009c1f70031001e003803100262b24003401380320034009812f09f9004e00684fd0042200c41a800d00261ffc21b83b10052039c13f8ea3158e0692009c019002604bc00e40138042004c024801c8027004c00ec4fd0019004e0108835000e078432e80291452201400688030a2609fc6c280110112353c00980870ede0ed400e81ab00dd007600c8d4f1596026c01980c5003a03ec27f403b8a320de2003c00d000e00ec00a40498032024c1284045803212cc4c14037803223240558928800f003427e80070019000601b8521000100de36887ca8017000436887f4800f1c2400c8007025e02144028019000e04bc01080290c36197401b80b9100e240c3d486e50e7a1e043fe8055001500de00c8021000e04bc01488350cba012c1da864912061e943d487a30e9e1ed43c087590ff2201c25488d9036224243ff87c7086e275c65b80370db20b140348050808301142898000800f1c240038d6f011a0082003c805000e01043248902808300840148ac7000e012441a87a50f461dc43a788030ff21ffc3e38b3900810126010827f12d2240c00c827f034607dc41a87a50f461dc43ac880311ea031c08b80491dd211a40744049803232f40844007900a022c6b78079011635bc0108029158e20d432e87a50f521e8c3b887b50f0e1e046c287f9100635b41da8007100e1f1c0438cb700e22ce4219889d058e08ec024408b8042022c046c27f0505022e010808d0116240a046c27f0171022e01080290f4a1dc46c2827f002202246a78086811300640fb825518f634240618e96810f004c5ca8ec8810b201429087c680ef05e43ec406580ca210429b87d480a308e402440418cba0ec421b8007014900ce00c80e101ae353c07e4019809e003427e80c1016e013c00680190e1100962e68a7500350066027800d004a039c01287e1106a010400c8805076a1ffc04587c68033010401287e1005220d4019827f00323a8c1018089010e14d403b4041804a00a441a80330c36012c0208807100a02e4254806512061ea43d186e50e7a1e043ac83b512121ff4005c7c705f6002a020c033009600940148835100e00640438804803301442a88275009a00646be864f01520214020408784060ed405c88d90f4a021c4814077903612a403b408990a60fec0464077902620540448076811b20744298e9b1239022e21b88d48017237c00580f7022213ca044c81b0a3e204a043c51f0ff90196290851f0f9900ce019804e800f001c0f1400180020192041c001133501f60008e7280ef001c1fb406f800e1be2033c00111150186000887c80b700044244059800221ca029c0070ae50126003869a808f00043ee40458da220b2019c803001a13f40198709001900ce01080450fc20034019827f100a011c3d280b90cb5011e003803304fe00a456388050946144c41a865d0ee21ed447a8d6d16b2001c06680d500522b1c41a81c10d3607fc21e86ef0dae02fc3fe403380522b1c40280330ee219c2019c7a500650116010800d00771b4407387fa802f02b400b4039800206da012c021009d005e12380168043003400ac6c3101d0036000880c800f02cc000c0b7000e26a4027801512e2001c037800108b62b9466b831d004202bc03e8047016a1fe40d68061014222d400640218002001c4968052800300940038add00de0004057807d010e011c05d81e918ba1fe403780af01460ebc06981ad0d2604aa000c02100de001c00087e100b6011401c87df0fae1f3c62e80e70d220ec4201803a808b01bc00087e100b6001c436884f10ea1a441d88c5d01ce080c01dc3ed011500e603787e100b61ffc403852d00ee1f82000c68d00de2b5400087d30fae1f143e784a50762)) (q (ReplayFast.packedGroup 4 0xdc41588085001e021a008c00500f9003e00780830031003e003801d000202340378371010e014404e80030a1e00d401e400b800e0074000808d00de0dc4043802d002200ba004c00501c6000a002c0010006143c0038051000a12cc022801d011a009c04f88f10b7e00cc0438b850012018c1144009800e0014038807a800b0004003829300f600140a78002800b001c0008031006d0006001800100c21464290851f00ce011c007805a8003000c00580010012000c015802900ca001c002850f00a200c404782750136012c5c280690132022404b8a410336255a005c005000e01c401c8005000e01c4001800b001f00240028007004e0074028800f00d22e144e8804d075213fc02f4009801a002403d400f8006143c003804900660092004c0050006001c03886c303de21fa002c003000a010400182831ade144413f8015000b000c02c851300c1000e0028039000e00841498002800b00840738003801a1c240038021106a004c0288031011e09d4038809b001e00fc0ac800300a62e1404c80690112002404b8a410046007c00b83b50c920a8c35f80050036240c234848b0912121408387a31732323c469400980760082001c013000e01c40108275013600fc0ac808f006220d420e82a300fe000c002897f001202246a78c350035) (ReplayFast.packedGroup 1 0x9e00340028003000214cc3e3400190120004003829300290016000800700a200140088009003a0234037800b06c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439041 : (runProg 6 (evenMask 217) (s2439041,get4 s2439041 0) p2439041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h64 h91 h112 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2439041 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R Z4068 u27 27) u91 91),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R (R Z1425 u76 76) u91 91),(R u112 Z2261 112),Z2843⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1582 u91 91),(R u112 Z2462 112),(R (R Z3104 u122 122) u128 128)⟩,⟨Z937,Z1775,Z2639,Z3388⟩,⟨(R u71 Z1148 71),(R u7 Z1978 7),Z2742,Z3789⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4087,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1468,Z2313,Z2886⟩,⟨(R Z735 u75 75),(R Z1636 u128 128),Z2488,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z992,Z1836,Z2656,Z3568⟩,⟨Z1204,(R u112 Z2042 112),Z2765,Z3854⟩⟩,⟨⟨⟨Z457,Z4107,Z457,Z457⟩,Z1505,Z2348,(R u57 Z2923 57)⟩,⟨(R u65 Z830 65),Z1695,(R u121 Z2531 121),(R Z3263 u125 125)⟩,⟨Z1039,Z1880,Z2678,Z3661⟩,⟨Z1274,(R u121 Z2107 121),Z2792,Z3882⟩⟩,⟨⟨⟨Z612,Z4135,Z612,Z612⟩,Z1526,(R u112 Z2371 112),(R u57 (R u43 Z3011 43) 57)⟩,⟨Z882,Z1730,(R Z2588 u122 122),Z3328⟩,⟨(R u70 Z1095 70),(R u6 Z1924 6),Z2694,Z3722⟩,⟨Z1375,(R Z2167 u122 122),Z2818,(R (R Z4048 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4073 u27 27) u91 91),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1439,Z2276,Z2847⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1587,(R u112 Z2468 112),(R u57 Z3112 57)⟩,⟨(R (R Z950 u67 67) u91 91),(R (R Z1796 u67 67) u107 107),Z2644,Z3441⟩,⟨(R u71 Z1155 71),(R u71 Z1994 71),(R Z2750 u125 125),Z3805⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4091,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1479 u125 125),(R Z2323 u125 125),Z2895⟩,⟨(R u112 Z769 112),(R u1 Z1647 1),(R u57 Z2499 57),Z3211⟩,⟨Z1000,Z1847,Z2660,Z3591⟩,⟨(R Z1214 u72 72),(R u112 Z2054 112),Z2771,Z3862⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4111,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1511,(R u112 Z2357 112),(R (R u57 Z2929 57) u58 58)⟩,⟨Z847,Z1701,Z2557,(R u64 Z3269 64)⟩,⟨Z1048,Z1886,Z2682,Z3690⟩,⟨(R Z1294 u58 58),Z2122,Z2797,Z4034⟩⟩,⟨⟨⟨Z619,Z4139,Z619,Z619⟩,Z1533,Z2382,(R u121 Z3036 121)⟩,⟨(R Z892 u66 66),(R Z1741 u66 66),(R Z2593 u122 122),Z3339⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),Z2698,Z3749⟩,⟨(R u12 Z1389 12),Z2223,Z2823,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4077,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1453,Z2297,Z2854⟩,⟨⟨(R u70 Z679 70),Z4166,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1618,(R u112 Z2476 112),(R u57 Z3122 57)⟩,⟨Z976,Z1820,Z2648,Z3510⟩,⟨(R Z1187 u8 8),(R u71 Z2002 71),Z2754,Z3828⟩⟩,⟨⟨⟨(R Z417 u75 75),Z4097,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1485,(R Z2328 u125 125),Z2904⟩,⟨Z792,(R u65 Z1675 65),(R u57 Z2506 57),Z3254⟩,⟨Z1004,Z1851,Z2664,Z3613⟩,⟨(R u57 Z1234 57),(R u57 Z2070 57),Z2783,Z3868⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z4117,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1516,Z2361,(R u121 Z2942 121)⟩,⟨Z858,Z1710,(R Z2567 u58 58),(R u64 Z3277 64)⟩,⟨(R Z1056 u69 69),Z1895,Z2686,Z3710⟩,⟨Z1307,Z2147,Z2803,Z4039⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4150,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1562,(R u112 Z2410 112),Z3086⟩,⟨(R Z897 u66 66),(R Z1745 u66 66),Z2618,Z3373⟩,⟨(R u7 Z1116 7),(R u70 Z1950 70),Z2721,Z3776⟩,⟨Z1393,(R u43 Z2231 43),Z2834,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4083,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1460,Z2304,Z2858⟩,⟨(R u71 Z721 71),Z1625,(R (R u112 Z2484 112) u128 128),(R u64 Z3172 64)⟩,⟨Z982,Z1826,Z2652,Z3550⟩,⟨Z1196,Z2011,Z2760,Z3837⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4101,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1490,Z2336,(R Z2910 u128 128)⟩,⟨(R u1 Z809 1),(R u65 Z1684 65),(R u121 Z2523 121),(R (R Z3258 u125 125) u128 128)⟩,⟨Z1032,Z1869,Z2674,Z3652⟩,⟨(R u121 Z1260 121),(R u57 Z2081 57),Z2787,Z3876⟩⟩,⟨⟨⟨Z590,Z4121,Z590,Z590⟩,Z1520,(R u112 Z2366 112),Z2999⟩,⟨Z875,Z1722,Z2577,Z3318⟩,⟨(R u70 Z1086 70),(R Z1904 u69 69),Z2690,Z3716⟩,⟨(R Z1318 u122 122),Z2161,Z2807,Z4044⟩⟩,⟨⟨⟨(R u6 Z651 6),Z4154,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1570,(R u112 Z2418 112),(R (R Z3099 u122 122) u128 128)⟩,⟨(R (R Z919 u3 3) u27 27),Z1752,Z2627,Z3380⟩,⟨(R u71 Z1139 71),(R u7 Z1965 7),Z2726,Z3783⟩,⟨Z1414,(R u12 Z2238 12),Z2838,(R (R Z4063 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4070 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1426 u76 76) u91 91),Z2263,Z2844⟩,⟨⟨(R u70 Z667 70),Z4159,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1583 u91 91),(R u112 Z2463 112),(R u57 Z3106 57)⟩,⟨(R (R Z945 u67 67) u91 91),Z1778,Z2641,Z3390⟩,⟨(R u71 Z1150 71),(R u71 Z1988 71),Z2745,Z3791⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4088,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1476 u125 125),Z2315,Z2888⟩,⟨Z739,(R Z1637 u128 128),(R u57 Z2490 57),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z994,Z1837,Z2657,Z3569⟩,⟨Z1207,(R u112 Z2045 112),Z2766,Z3858⟩⟩,⟨⟨⟨Z466,Z4108,Z466,Z466⟩,Z1508,(R Z2353 u48 48),(R u57 Z2926 57)⟩,⟨(R u65 Z832 65),Z1696,(R u121 Z2532 121),(R u64 Z3265 64)⟩,⟨Z1041,Z1881,Z2679,Z3663⟩,⟨(R Z1291 u58 58),(R u121 Z2109 121),Z2793,Z3883⟩⟩,⟨⟨⟨Z613,Z4136,Z613,Z613⟩,Z1528,Z2372,(R u57 (R u43 Z3013 43) 57)⟩,⟨Z884,Z1731,(R Z2589 u122 122),Z3331⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),Z2695,Z3733⟩,⟨Z1386,(R Z2168 u122 122),Z2819,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R (R Z4074 u27 27) u91 91),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1450,Z2278,Z2849⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1614,(R u112 Z2470 112),(R u57 Z3116 57)⟩,⟨Z951,(R (R Z1797 u67 67) u107 107),Z2645,Z3456⟩,⟨(R u71 Z1156 71),(R u71 Z1997 71),(R Z2751 u125 125),Z3806⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4093,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1480 u125 125),(R Z2325 u125 125),Z2897⟩,⟨(R u112 Z775 112),Z1661,(R u57 Z2502 57),(R u64 Z3219 64)⟩,⟨Z1001,Z1848,Z2661,Z3593⟩,⟨Z1216,(R Z2060 u72 72),Z2780,Z3863⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4112,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1512,(R u112 Z2358 112),(R u121 Z2936 121)⟩,⟨Z849,Z1704,(R Z2562 u58 58),(R u64 Z3271 64)⟩,⟨(R Z1051 u69 69),Z1889,Z2683,Z3696⟩,⟨(R Z1295 u58 58),(R Z2138 u58 58),Z2800,Z4035⟩⟩,⟨⟨⟨Z622,Z4147,Z622,Z622⟩,Z1534,(R u43 Z2393 43),(R (R Z3050 u91 91) u107 107)⟩,⟨(R Z894 u66 66),(R Z1742 u66 66),Z2594,Z3341⟩,⟨(R u70 Z1103 70),(R u70 Z1946 70),Z2699,Z3756⟩,⟨Z1390,(R u43 Z2225 43),Z2824,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4078,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1454,Z2299,Z2855⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,Z1619,(R u112 Z2479 112),(R u57 Z3123 57)⟩,⟨Z977,Z1823,Z2649,Z3512⟩,⟨Z1191,(R u71 Z2003 71),Z2755,Z3830⟩⟩,⟨⟨⟨Z421,Z4098,Z421,Z421⟩,Z1486,Z2329,(R Z2906 u128 128)⟩,⟨(R u1 Z795 1),(R u65 Z1676 65),(R u121 Z2516 121),Z3255⟩,⟨Z1013,Z1852,Z2665,Z3620⟩,⟨(R u121 Z1249 121),(R u57 Z2072 57),Z2784,Z3873⟩⟩,⟨⟨⟨(R u12 (R u11 Z535 11) 12),Z4118,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1517,Z2362,(R u121 Z2943 121)⟩,⟨Z860,(R Z1715 u2 2),Z2570,(R u64 Z3279 64)⟩,⟨Z1057,(R Z1900 u69 69),Z2687,Z3712⟩,⟨Z1309,Z2150,Z2804,Z4041⟩⟩,⟨⟨⟨Z633,Z4151,Z633,Z633⟩,Z1563,(R u112 Z2411 112),Z3087⟩,⟨Z898,Z1746,Z2619,Z3375⟩,⟨(R u7 Z1120 7),(R u70 Z1951 70),Z2722,Z3778⟩,⟨(R u12 Z1394 12),(R u43 (R u12 Z2232 12) 43),Z2835,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4084,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1462,Z2306,Z2859⟩,⟨(R u71 Z726 71),Z1630,(R (R u112 Z2485 112) u128 128),(R Z3183 u58 58)⟩,⟨Z984,Z1828,Z2653,Z3563⟩,⟨Z1198,(R (R Z2035 u8 8) u48 48),Z2761,Z3839⟩⟩,⟨⟨⟨Z440,Z4102,Z440,Z440⟩,Z1491,Z2337,(R Z2911 u128 128)⟩,⟨(R u65 Z821 65),(R u65 Z1685 65),(R u121 Z2525 121),(R (R Z3259 u125 125) u128 128)⟩,⟨Z1034,(R Z1874 u5 5),Z2675,Z3653⟩,⟨(R u121 Z1261 121),(R u121 Z2096 121),Z2788,Z3877⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4122,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1522,(R u112 Z2367 112),(R u57 Z3001 57)⟩,⟨Z876,Z1724,Z2579,Z3319⟩,⟨(R u70 Z1089 70),(R u6 Z1909 6),Z2691,Z3718⟩,⟨(R Z1319 u122 122),(R Z2164 u122 122),Z2808,Z4045⟩⟩,⟨⟨⟨(R u6 Z653 6),Z4155,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1575,Z2422,(R (R Z3100 u122 122) u128 128)⟩,⟨Z925,(R u43 Z1754 43),Z2628,Z3382⟩,⟨(R u71 Z1142 71),(R u7 Z1968 7),Z2729,Z3784⟩,⟨Z1416,(R u12 Z2239 12),Z2839,(R (R Z4064 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4071 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1428,(R u112 Z2266 112),Z2845⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1585 u91 91),(R u112 Z2465 112),(R u57 Z3110 57)⟩,⟨(R (R Z948 u67 67) u91 91),Z1784,Z2642,Z3433⟩,⟨(R u71 Z1152 71),(R u71 Z1991 71),(R Z2747 u125 125),Z3801⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4089,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1477 u125 125),Z2317,Z2891⟩,⟨(R u12 Z751 12),(R Z1638 u128 128),(R u57 Z2493 57),(R (R Z3208 u125 125) u128 128)⟩,⟨Z998,Z1839,Z2658,Z3570⟩,⟨(R Z1210 u72 72),(R u112 Z2048 112),Z2768,Z3859⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4109,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1509,(R Z2355 u48 48),(R u57 Z2927 57)⟩,⟨Z840,Z1698,Z2537,(R u64 Z3266 64)⟩,⟨Z1043,Z1883,Z2680,Z3665⟩,⟨(R Z1292 u58 58),(R Z2112 u107 107),Z2794,Z4032⟩⟩,⟨⟨⟨Z616,Z4137,Z616,Z616⟩,Z1531,Z2374,(R u121 Z3026 121)⟩,⟨Z886,Z1733,(R Z2591 u122 122),Z3335⟩,⟨(R u70 Z1099 70),(R u70 Z1940 70),Z2696,Z3735⟩,⟨(R u12 Z1387 12),(R Z2169 u122 122),Z2820,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4075 u27 27) u91 91),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1451,Z2283,Z2850⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1615,(R u112 Z2472 112),(R u57 Z3117 57)⟩,⟨Z959,(R (R Z1798 u67 67) u107 107),Z2646,Z3501⟩,⟨Z1158,(R u71 Z1999 71),(R Z2752 u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4095,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1481,(R Z2326 u125 125),Z2898⟩,⟨(R u112 Z781 112),(R u65 Z1670 65),(R u57 Z2503 57),(R u64 Z3221 64)⟩,⟨Z1002,Z1849,Z2662,Z3596⟩,⟨(R u57 Z1223 57),Z2064,Z2781,Z3864⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z4114,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1513,(R u112 Z2359 112),(R u121 Z2937 121)⟩,⟨Z854,Z1705,(R Z2563 u58 58),(R u64 Z3273 64)⟩,⟨(R Z1053 u69 69),Z1890,Z2684,Z3707⟩,⟨Z1297,(R Z2140 u58 58),Z2801,Z4036⟩⟩,⟨⟨⟨Z625,Z4148,Z625,Z625⟩,Z1538,(R u43 Z2394 43),Z3052⟩,⟨(R Z895 u66 66),(R Z1743 u66 66),Z2615,Z3352⟩,⟨Z1105,(R u70 Z1947 70),Z2700,Z3763⟩,⟨(R u12 Z1391 12),(R u43 Z2226 43),Z2831,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1456,Z2301,Z2856⟩,⟨(R u71 Z714 71),Z1621,(R (R u112 Z2482 112) u128 128),(R u57 Z3124 57)⟩,⟨Z978,Z1824,Z2650,Z3515⟩,⟨Z1193,(R u71 Z2004 71),Z2758,Z3833⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4099,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1487,Z2334,(R Z2907 u128 128)⟩,⟨(R u1 Z798 1),(R u65 Z1679 65),(R u121 Z2519 121),Z3256⟩,⟨Z1019,Z1860,Z2666,Z3629⟩,⟨(R u121 Z1251 121),(R u57 (R u43 Z2076 43) 57),Z2785,Z3874⟩⟩,⟨⟨⟨(R u12 Z553 12),Z4119,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1518,Z2363,(R u121 Z2944 121)⟩,⟨Z863,Z1720,Z2571,(R u64 Z3282 64)⟩,⟨(R u6 Z1065 6),(R Z1901 u69 69),Z2688,Z3713⟩,⟨Z1312,Z2154,Z2805,Z4042⟩⟩,⟨⟨⟨(R u6 Z648 6),Z4152,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1564,(R u112 Z2412 112),Z3088⟩,⟨Z902,(R u43 Z1748 43),Z2625,Z3376⟩,⟨(R u7 Z1122 7),Z1952,Z2723,Z3780⟩,⟨(R u12 Z1395 12),(R u43 (R u12 Z2233 12) 43),Z2836,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z4085,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,Z1465,Z2307,Z2862⟩,⟨(R u71 Z727 71),Z1634,(R (R u112 Z2486 112) u128 128),Z3204⟩,⟨Z986,Z1829,Z2654,Z3564⟩,⟨Z1200,(R u112 Z2039 112),Z2762,Z3840⟩⟩,⟨⟨⟨Z453,Z4104,Z453,Z453⟩,Z1494,Z2339,(R u57 Z2920 57)⟩,⟨(R u65 Z824 65),Z1687,(R u121 Z2528 121),(R (R Z3260 u125 125) u128 128)⟩,⟨Z1035,(R Z1875 u5 5),Z2676,Z3656⟩,⟨(R Z1263 u91 91),(R u121 Z2098 121),Z2790,Z3880⟩⟩,⟨⟨⟨Z609,Z4133,Z609,Z609⟩,Z1523,(R u112 Z2368 112),(R u57 (R u43 Z3002 43) 57)⟩,⟨Z878,Z1725,Z2580,Z3320⟩,⟨(R u70 Z1091 70),(R u6 Z1918 6),Z2692,Z3719⟩,⟨(R Z1320 u122 122),Z2165,Z2811,Z4046⟩⟩,⟨⟨⟨Z656,Z4156,Z656,Z656⟩,Z1576,Z2424,(R (R Z3101 u122 122) u128 128)⟩,⟨Z928,(R u43 Z1760 43),Z2629,Z3384⟩,⟨(R u71 Z1144 71),(R u7 Z1971 7),Z2730,Z3786⟩,⟨Z1419,(R u12 Z2243 12),Z2840,(R (R Z4065 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4072 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1430,(R (R Z2273 u76 76) u107 107),Z2846⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1586 u91 91),(R u112 Z2466 112),(R u57 Z3111 57)⟩,⟨(R (R Z949 u67 67) u91 91),(R (R Z1794 u67 67) u107 107),Z2643,Z3437⟩,⟨(R u71 Z1153 71),(R u71 Z1993 71),(R Z2748 u125 125),Z3803⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4090,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1478 u125 125),Z2320,Z2892⟩,⟨Z768,(R Z1639 u128 128),(R u57 Z2497 57),(R (R Z3209 u122 122) u125 125)⟩,⟨Z999,Z1842,Z2659,Z3589⟩,⟨(R Z1212 u72 72),(R u112 Z2051 112),Z2770,Z3861⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4110,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1510,(R u112 Z2356 112),(R u57 Z2928 57)⟩,⟨Z845,Z1699,Z2541,(R u64 Z3268 64)⟩,⟨Z1045,Z1884,Z2681,Z3689⟩,⟨(R Z1293 u58 58),Z2117,Z2796,(R (R Z4033 u27 27) u91 91)⟩⟩,⟨⟨⟨Z618,Z4138,Z618,Z618⟩,Z1532,Z2380,(R u121 Z3027 121)⟩,⟨Z889,Z1736,(R Z2592 u122 122),Z3337⟩,⟨(R u70 Z1100 70),(R u70 Z1941 70),Z2697,Z3746⟩,⟨Z1388,(R u43 Z2191 43),Z2821,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R Z4076 u27 27) u91 91),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1452,Z2291,Z2853⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1616,(R u112 Z2474 112),(R u57 Z3118 57)⟩,⟨Z975,Z1799,Z2647,Z3508⟩,⟨Z1181,(R u71 Z2000 71),Z2753,Z3824⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4096,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1482,(R Z2327 u125 125),Z2901⟩,⟨(R (R Z786 u72 72) u76 76),(R u65 Z1673 65),(R u57 Z2505 57),Z3237⟩,⟨Z1003,Z1850,Z2663,Z3602⟩,⟨(R u57 Z1225 57),(R u57 (R u43 Z2067 43) 57),Z2782,Z3866⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z4116,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1514,Z2360,(R u121 Z2938 121)⟩,⟨Z856,Z1707,(R Z2565 u58 58),(R u64 Z3275 64)⟩,⟨(R Z1054 u69 69),Z1892,Z2685,Z3708⟩,⟨Z1303,(R Z2141 u58 58),Z2802,Z4037⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4149,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1549,(R u43 Z2399 43),(R Z3076 u58 58)⟩,⟨(R Z896 u66 66),(R Z1744 u66 66),Z2616,Z3372⟩,⟨Z1110,(R u70 Z1949 70),Z2719,Z3775⟩,⟨(R u12 Z1392 12),(R u43 (R u12 Z2227 12) 43),Z2833,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1457,Z2302,Z2857⟩,⟨(R u71 Z720 71),Z1624,(R u112 Z2483 112),Z3158⟩,⟨Z979,Z1825,Z2651,Z3547⟩,⟨Z1194,Z2005,Z2759,Z3835⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4100,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1488,Z2335,(R Z2909 u128 128)⟩,⟨(R u1 Z806 1),(R u65 Z1681 65),(R u121 Z2522 121),Z3257⟩,⟨Z1022,Z1866,Z2667,Z3635⟩,⟨(R u121 Z1252 121),(R u57 (R u43 Z2078 43) 57),Z2786,Z3875⟩⟩,⟨⟨⟨Z580,Z4120,Z580,Z580⟩,Z1519,Z2365,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z873,Z1721,Z2573,Z3317⟩,⟨(R u6 Z1077 6),(R Z1902 u69 69),Z2689,Z3715⟩,⟨(R Z1317 u122 122),Z2158,Z2806,Z4043⟩⟩,⟨⟨⟨(R u6 Z650 6),Z4153,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1569,(R u112 Z2416 112),Z3098⟩,⟨Z905,(R u43 Z1751 43),Z2626,Z3378⟩,⟨(R u7 Z1129 7),(R u7 Z1962 7),Z2724,Z3782⟩,⟨Z1412,Z2237,Z2837,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4086,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1466,Z2309,Z2882⟩,⟨(R u71 Z732 71),(R Z1635 u128 128),(R (R u112 Z2487 112) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z988,Z1833,Z2655,Z3566⟩,⟨Z1202,Z2040,Z2764,Z3841⟩⟩,⟨⟨⟨Z454,Z4106,Z454,Z454⟩,Z1500,Z2346,(R u57 Z2922 57)⟩,⟨(R u65 Z826 65),Z1693,(R u121 Z2529 121),(R (R Z3261 u125 125) u128 128)⟩,⟨Z1037,(R Z1876 u5 5),Z2677,Z3658⟩,⟨Z1269,(R u121 Z2100 121),Z2791,Z3881⟩⟩,⟨⟨⟨Z610,Z4134,Z610,Z610⟩,Z1525,(R u112 Z2369 112),(R u57 Z3010 57)⟩,⟨Z880,Z1727,Z2583,Z3321⟩,⟨(R u70 Z1093 70),(R u6 Z1923 6),Z2693,Z3721⟩,⟨(R Z1321 u122 122),(R Z2166 u122 122),Z2817,Z4047⟩⟩,⟨⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1581 u91 91),(R Z2434 u107 107),(R Z3102 u122 122)⟩,⟨Z931,(R u43 Z1763 43),Z2630,Z3385⟩,⟨(R u71 Z1146 71),(R u7 Z1977 7),Z2736,Z3787⟩,⟨(R (R Z1422 u76 76) u91 91),(R u112 Z2260 112),Z2841,(R (R Z4066 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439041 ok2439041)
