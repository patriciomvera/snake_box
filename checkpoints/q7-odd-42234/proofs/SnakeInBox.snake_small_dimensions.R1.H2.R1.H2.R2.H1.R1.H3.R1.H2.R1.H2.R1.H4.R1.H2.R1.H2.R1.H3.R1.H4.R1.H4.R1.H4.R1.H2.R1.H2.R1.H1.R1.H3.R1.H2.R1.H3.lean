import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2407795 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128108608659657) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 12483338298) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 6107619411)) (node (node (lf 385041) (lf 7584211047) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 12483436602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 15101272279)) (node (node (lf 14429642899) (lf 3162371) (lf 14429642899) (lf 14429642899)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (lf 98531217821735768159698950) (lf 9298167940976811344028)) (node (node (lf 14832345237) (lf 3178813) (lf 14832345237) (lf 14832345237)) (lf 279253416822489110) (lf 6241755211) (lf 7181492323))) (node (node (node (lf 1335443) (lf 61030076604459) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 414379549934633028)) (node (node (lf 1187857) (lf 131407344681134) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15436226662) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 414381199000682522)) (node (node (lf 14563860617) (lf 3244301) (lf 14563860617) (lf 14563860617)) (node (lf 106114751783085) (lf 128655746220096) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453641) (lf 6376087631)) (node (node (lf 12819112095) (lf 3227975) (lf 12819112095) (lf 12819112095)) (lf 3825639465) (lf 15906480325) (lf 130307766132933))) (node (node (node (lf 319495) (lf 59930565189709) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 12214919222) (lf 127005338427555) (lf 127005338427555)) (lf 4228309023) (lf 48934106488855)) (node (node (lf 5570224147) (lf 2072795) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 125355600674856) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 51133398294557)) (node (node (lf 32437539397651) (lf 3227927) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286643) (lf 126458065109076) (lf 33538930286643) (lf 33538930286643)) (lf 128107132035269) (lf 1004422578034032798)) (node (node (lf 123708011454623) (lf 3277151) (lf 123708011454623) (lf 123708011454623)) (lf 34638710399019) (lf 14966989007) (lf 495453140528185382))) (node (node (node (lf 630789) (lf 130307900350669) (lf 630789) (lf 630789)) (node (lf 3837138962656239321096) (lf 15301927012) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356162593) (lf 122060220711062)) (node (node (lf 117108525670547) (lf 16980484285) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 12080513076) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 139103322218715)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328519692063703115) (lf 141302345490641)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 62128917192777) (lf 57731273498665)))) (node (node (node (node (lf 286727) (lf 128108541542600) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 13422862408) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021045) (lf 6107586579)) (node (node (lf 647215) (lf 7584210991) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 13422960712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695649) (lf 14564368585)) (node (node (lf 100615985488019) (lf 3227907) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 125356808634426) (lf 35737416622121) (lf 35737416622121)) (lf 118211393167559) (lf 1826911)) (node (node (lf 2214846487) (lf 3162431) (lf 2214846487) (lf 2214846487)) (lf 104465954168982) (lf 7315529805) (lf 7181459491))) (node (node (node (lf 1089541) (lf 495455339819909162) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1089648) (lf 56628540203047) (lf 56628540203047)) (lf 4362592315) (lf 414379549934518292)) (node (node (lf 663569) (lf 62129856716849) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 1187952) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 14832853147)) (node (node (lf 14563942549) (lf 3162383) (lf 14563942549) (lf 14563942549)) (node (lf 864788446912544912) (lf 117661166649416) (lf 864788446912544912) (lf 864788446912544912)) (lf 3837319124235667931144) (lf 105784551419033653416149022)) (node (node (lf 14966579355) (lf 3260747) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 5436465227) (lf 129757943210180))) (node (node (node (lf 1368199) (lf 68727060930661) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 12886007872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405471) (lf 52232641372183)) (node (node (lf 10403094675) (lf 1794235) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 138549740404776) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 68725987057749)) (node (node (lf 10404224882845128286226) (lf 3244315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 119861129461846) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443769540) (lf 53332690051105)) (node (node (lf 15101075617) (lf 3228003) (lf 15101075617) (lf 15101075617)) (lf 32439015923739) (lf 16040714443) (lf 128108608413863))) (node (node (node (lf 9887797121271134814212) (lf 139104127590605) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666468384) (lf 5973401685)) (node (node (lf 14295670933) (lf 7449862207) (lf 14295670933) (lf 14295670933)) (node (lf 7449468971) (lf 109963377180726) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 121510733455517)) (node (node (lf 6241394717) (lf 3162411) (lf 6241394717) (lf 6241394717)) (node (lf 103366241058964) (lf 15033303136) (lf 103366241058964) (lf 103366241058964)) (lf 120410282221763) (lf 141302345441441)) (node (node (lf 1351717) (lf 1106053) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 114912858317001) (lf 7047274569)))) (node (node (node (node (lf 548899) (lf 1925227) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 48933972369429)) (node (node (lf 1695889) (lf 7449960495) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 52233044189259)) (node (node (lf 7896026205551422750854) (lf 3326211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (lf 127007486173379) (lf 53332690001999)) (node (node (lf 4228112411) (lf 3309887) (lf 4228112411) (lf 4228112411)) (lf 1515577) (lf 14027432139) (lf 59930162520101))) (node (node (node (lf 565253) (lf 15906726059) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 1187847) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592303) (lf 120960776315076)) (node (node (lf 1712273) (lf 508967238012370992) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 999920078253801626)) (node (node (lf 828750302433935496) (lf 3293455) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 119310502125765) (lf 123710025162959)) (node (node (lf 8191210140627843104918) (lf 3211601) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416639145) (lf 5302214727) (lf 129757741613220))) (node (node (node (lf 9740205138888510980100) (lf 68727060930605) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 14228185172) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 423386749323493398)) (node (node (lf 46731190509587) (lf 8389492828) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 109963242962996) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 68725718556749)) (node (node (lf 120407060603027) (lf 3244321) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638464533) (lf 128657222615126) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769480) (lf 436900847076180000)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (lf 270248416591036442) (lf 8781650092566125297862) (lf 1071984270166769830))) (node (node (node (lf 1286277) (lf 1067481769849749676) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 16912539772) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 53332287332425)) (node (node (lf 47830836371475) (lf 7382745150) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 123157516910646) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 139103322218709)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930775) (lf 15301738596) (lf 34638441930775) (lf 34638441930775)) (lf 129206509461699) (lf 9445746397716005191840)) (node (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 941365585509941392) (lf 62129454227497)))) (node (node (node (node (lf 1597573) (lf 59930565173323) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 15033475168) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 51133264076869)) (node (node (lf 1433759) (lf 131407411994831) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 15033573472) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 52232909905947)) (node (node (lf 14563860629) (lf 3227913) (lf 14563860629) (lf 14563860629)) (node (lf 91882494582086001678942224) (lf 119859653066816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486430125394151096454) (lf 6510338079)) (node (node (lf 6375858207) (lf 3227973) (lf 6375858207) (lf 6375858207)) (lf 4362543159) (lf 14027432133) (lf 486445941139456068))) (node (node (node (lf 1613957) (lf 68727060930667) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 11275395112) (lf 100617059377319) (lf 100617059377319)) (lf 4228341815) (lf 120960574849172)) (node (node (lf 3422724115) (lf 679987) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 116559507521576) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 68725987057755)) (node (node (lf 972878685320429704) (lf 3227925) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3691405331) (lf 117661971955796) (lf 3691405331) (lf 3691405331)) (lf 128107132035271) (lf 1008928926708973774)) (node (node (lf 10625612834976808796176) (lf 3195229) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12953526441) (lf 7449731143) (lf 56631493189671))) (node (node (node (lf 368657) (lf 110016824881924623630434348) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 14630838362) (lf 26940786647049) (lf 26940786647049)) (lf 860289795624386718) (lf 122060287959238)) (node (node (lf 10182981046450943836164) (lf 68726725247036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 105181121517887267174711324)) (node (node (lf 981886983952629915) (lf 3195173) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 252230719546621972) (lf 125358956118106) (lf 252230719546621972) (lf 252230719546621972)) (lf 58829979639883) (lf 123710025212121)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 62128917192783) (lf 1908841))) (node (node (node (lf 1679517) (lf 62129856929895) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 12080783412) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 123709622509781)) (node (node (lf 10256777031044682629126) (lf 17249042624) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11745452199) (lf 12214730806) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 139103053717709)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 279253966913945638) (lf 138553901154406) (lf 279253966913945638) (lf 279253966913945638)) (lf 1053962173398221003) (lf 6913040483)) (node (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95507501207548606221221916) (lf 5839167571) (lf 7584161865))))) (node (node (node (node (node (lf 286725) (lf 128108608659625) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 12885426181) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 5839151171)) (node (node (lf 647185) (lf 62129856897103) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 12885426193) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 14564384969)) (node (node (lf 12282224791) (lf 3187075) (lf 12282224791) (lf 12282224791)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 9298167940976811278492)) (node (node (lf 14832607389) (lf 3195197) (lf 14832607389) (lf 14832607389)) (lf 101717107859607) (lf 7315497035) (lf 6913024067))) (node (node (node (lf 1597587) (lf 58830516477995) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 15704342533) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808193998979228) (lf 414379549934632980)) (node (node (lf 139273) (lf 62129856946257) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 423388398255423514)) (node (node (lf 14564139159) (lf 3260685) (lf 14564139159) (lf 14564139159)) (node (lf 106114751783081) (lf 12885819456) (lf 106114751783081) (lf 106114751783081)) (lf 44535120437257) (lf 6376087583)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (lf 4362543145) (lf 15906611405) (lf 130307766132901))) (node (node (node (lf 581639) (lf 59930565189677) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 12482723847) (lf 127005875298467) (lf 127005875298467)) (lf 96111964126363120197550110) (lf 52232641470535)) (node (node (lf 5570256915) (lf 2072763) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 126455112319016) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 68725718605901)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 128657088397396) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906181) (lf 1843297)) (node (node (lf 12953329821) (lf 3318163) (lf 12953329821) (lf 12953329821)) (lf 34638710399003) (lf 16040730831) (lf 495452590436827174))) (node (node (node (lf 368669) (lf 130307900350637) (lf 368669) (lf 368669)) (node (lf 3837174991453258285064) (lf 15435874311) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738221944865) (lf 1777753)) (node (node (lf 117110136283283) (lf 16980353213) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 7822338331541218279556) (lf 123709890977949)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (node (lf 103366442524836) (lf 125359358771296) (lf 103366442524836) (lf 103366442524836)) (lf 113813212455107) (lf 123710025113761)) (node (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 101553310987325458780586000) (lf 7584161895)))) (node (node (node (node (lf 548871) (lf 128108541542568) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 14227767301) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 102157552558725185994768402)) (node (node (lf 9961593105864873607174) (lf 7449960551) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 14227767313) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197630113) (lf 15101272265)) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 126456320278586) (lf 62125695688745) (lf 62125695688745)) (lf 127007486189767) (lf 53332690034775)) (node (node (lf 4228128799) (lf 3211583) (lf 4228128799) (lf 4228128799)) (lf 101167352037526) (lf 6241755205) (lf 106993846205060452603936802))) (node (node (node (lf 73733) (lf 486447590205374506) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211759) (lf 121510599237829)) (node (node (lf 1187977) (lf 508967238281003088) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 16912449553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 3615931174303144902723) (lf 14967070923)) (node (node (lf 14563844233) (lf 3211535) (lf 14563844233) (lf 14563844233)) (node (lf 864788446912512144) (lf 119860189937736) (lf 864788446912512144) (lf 864788446912512144)) (lf 3837319128084159971336) (lf 123710025195735)) (node (node (lf 12819095703) (lf 3293515) (lf 12819095703) (lf 12819095703)) (lf 12416639157) (lf 5436465223) (lf 129757943210148))) (node (node (node (lf 1630343) (lf 62129722662989) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 13422362631) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372719) (lf 423386749323591750)) (node (node (lf 10403111059) (lf 138554170359994) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 100067638165556) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 53332555767837)) (node (node (lf 10404368998033204142098) (lf 3277083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 123159664394326) (lf 29140480991253) (lf 29140480991253)) (lf 7969930299079227113608) (lf 53332690018385)) (node (node (lf 8265006124671624773776) (lf 3309923) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 279256166205636650) (lf 14966972615) (lf 131407143297191))) (node (node (node (lf 1286289) (lf 139104127590573) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 917511) (lf 92919941079177) (lf 92919941079177)) (lf 292768064398032928) (lf 53332287348809)) (node (node (lf 117110136348821) (lf 901214) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 139103053766861)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 138553498501216) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 141302345375905)) (node (node (lf 29139809902627) (lf 139269) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 123709085573325) (lf 7047274537)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030211084387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 51132995625029)) (node (node (lf 1302663) (lf 7449927759) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 14630469649) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 52233044189211)) (node (node (lf 10805764245) (lf 3350935) (lf 10805764245) (lf 10805764245)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (lf 127008023044291) (lf 6510338135)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (lf 35737953558581) (lf 13758980293) (lf 55531981545509))) (node (node (node (lf 1122437) (lf 1071986469458493610) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 4362592287) (lf 990910679573102740)) (node (node (lf 1204243) (lf 508966138500743216) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 102265856147496) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 1810525)) (node (node (lf 972865490509791368) (lf 3326223) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 128106595147973) (lf 123710025162911)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 6375989323) (lf 1892455))) (node (node (node (lf 13490266249) (lf 68726792429645) (lf 13490266249) (lf 13490266249)) (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299327662) (lf 423386199232135190)) (node (node (lf 46732801122323) (lf 8389492796) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 68725718556701)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661720085) (lf 14362214486) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443753096) (lf 436900847076114464)) (node (node (lf 3422855203) (lf 3309933) (lf 3422855203) (lf 3422855203)) (lf 279255615845777434) (lf 1712209) (lf 127558852591782))) (node (node (node (lf 1417349) (lf 1135037413930401964) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 11274616849) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 6510288981)) (node (node (lf 47832446984211) (lf 7382745150) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 34638307680295) (lf 138553766936676) (lf 34638307680295) (lf 34638307680295)) (lf 129207314800843) (lf 9445746397716005126304)) (node (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 1008921229322190992) (lf 7047258185)))) (node (node (node (node (lf 1204359) (lf 59930565173291) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 15301640197) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401697964) (lf 51133264076821)) (node (node (lf 1695903) (lf 131407411994799) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 15301640209) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 423388948615282762)) (node (node (lf 10805764233) (lf 3293449) (lf 10805764233) (lf 10805764233)) (node (lf 91882494649641645491191824) (lf 123158187999296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8486466157489704943750) (lf 52232909938767)) (node (node (lf 3468267126628559306774) (lf 3342661) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 3825655849) (lf 14832771277) (lf 486445941139456036))) (node (node (node (lf 1105927) (lf 62129722712141) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 12080021511) (lf 127005338443943) (lf 127005338443943)) (lf 4228341807) (lf 990910679573102740)) (node (node (lf 5570207763) (lf 6577340466) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 117659019165736) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 53332555816989)) (node (node (lf 972878685320413320) (lf 3277077) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (lf 128107668906183) (lf 1008928926708973726)) (node (node (lf 10625756950164884652048) (lf 3277149) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 864792845495992488) (lf 7449862223) (lf 495453140528414790))) (node (node (node (lf 630801) (lf 110016824868412175078228012) (lf 630801) (lf 630801)) (node (lf 57727649128485) (lf 15033171975) (lf 57727649128485) (lf 57727649128485)) (lf 1581121) (lf 122060287959190)) (node (node (lf 10537312403) (lf 17249050861) (lf 10537312403) (lf 10537312403)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 105181121531399715324264476)) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (node (lf 270245118056103956) (lf 126458467762266) (lf 270245118056103956) (lf 270245118056103956)) (lf 58829979607107) (lf 123710025212113)) (node (node (lf 6644097059) (lf 3342703) (lf 6644097059) (lf 6644097059)) (lf 35738222026797) (lf 53331750395977) (lf 62129454243941))) (node (node (node (lf 1679533) (lf 7584211051) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 12214255633) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744801) (lf 119311441764553)) (node (node (lf 10256777044239291965446) (lf 141304157438144) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819226795) (lf 138550679928886) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 139103053717661)) (node (node (lf 12684894365) (lf 3178809) (lf 12684894365) (lf 12684894365)) (node (lf 279253966913945622) (lf 15704391786) (lf 279253966913945622) (lf 279253966913945622)) (lf 1679437) (lf 7181475939)) (node (node (lf 88255274378863047984037892) (lf 12214255621) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714830349899919622172) (lf 6107603027) (lf 7584161833))))) (node (node (node (node (node (lf 548869) (lf 128108608430249) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 12885991488) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 5839151123)) (node (node (lf 647175) (lf 62129856897071) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 12886089792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 123709622493385)) (node (node (lf 14429708439) (lf 3195139) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497987) (lf 9298154428528259072156)) (node (node (lf 1302559) (lf 3277117) (lf 1302559) (lf 1302559)) (lf 105015642742935) (lf 5436448837) (lf 6913024035))) (node (node (node (lf 1597603) (lf 495455339820105802) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 15704563818) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 396363501956268052)) (node (node (lf 270353) (lf 62129856946225) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 14967087323)) (node (node (lf 10805747849) (lf 3293453) (lf 10805747849) (lf 10805747849)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 3837319128084159971396) (lf 6376054863)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (lf 11511056563710617616424) (lf 8707854109071898132676) (lf 128108474179749))) (node (node (node (lf 1122439) (lf 68726792478797) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 12483354682) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405495) (lf 52232641470487)) (node (node (lf 3025491222364862709779) (lf 1925339) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 68725718605853)) (node (node (lf 50031738740763) (lf 3162395) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 14227996756) (lf 31339638579221) (lf 31339638579221)) (lf 128106595131529) (lf 53332690051161)) (node (node (lf 15100813469) (lf 3342687) (lf 15100813469) (lf 15100813469)) (lf 34638576115755) (lf 13893198023) (lf 131407277777095))) (node (node (node (lf 630813) (lf 139104127639757) (lf 630813) (lf 630813)) (node (lf 3837174995301750325256) (lf 15436144742) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533936) (lf 53332287348821)) (node (node (lf 12147990677) (lf 141304224522429) (lf 12147990677) (lf 12147990677)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 121510733455565)) (node (node (lf 2214830101) (lf 3309863) (lf 2214830101) (lf 2214830101)) (node (lf 103366442524820) (lf 126458870415456) (lf 103366442524820) (lf 103366442524820)) (lf 120410416455883) (lf 141302345490593)) (node (node (lf 11476983971) (lf 1105925) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 101553901283135817486237712) (lf 62129454243913)))) (node (node (node (node (lf 286739) (lf 128108541313192) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 1744981)) (node (node (lf 1302673) (lf 61030076833839) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 1008925627905638600)) (node (node (lf 118209782145171) (lf 3260675) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 128655343566906) (lf 62126769446959) (lf 62126769446959)) (lf 127008023060679) (lf 6510338139)) (node (node (lf 6375612447) (lf 3244351) (lf 6375612447) (lf 6375612447)) (lf 855785096552431766) (lf 7315497029) (lf 1876069))) (node (node (node (lf 172037) (lf 495454789460115498) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211743) (lf 119311307415701)) (node (node (lf 1319057) (lf 508967238281003056) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 16912621692) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 14967070875)) (node (node (lf 14564139157) (lf 3244303) (lf 14564139157) (lf 14564139157)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (lf 3837319128084159954952) (lf 123710025195727)) (node (node (lf 14966579351) (lf 3342667) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 6376005711) (lf 1062977070777794724))) (node (node (node (lf 1122313) (lf 62129722662957) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 13422878792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691372703) (lf 423386749323591702)) (node (node (lf 84672462880915) (lf 2072701) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 68725987057741)) (node (node (lf 120407194837147) (lf 3178785) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286629) (lf 125358687682646) (lf 33538930286629) (lf 33538930286629)) (lf 8560226109437932765320) (lf 53332689952801)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 279256166205636634) (lf 16040714439) (lf 130857454854342))) (node (node (node (lf 1417361) (lf 1135037413930598604) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 1106032) (lf 128104447402149) (lf 128104447402149)) (lf 292766964886405152) (lf 6510288983)) (node (node (lf 7822230220957683957892) (lf 901182) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 117659958689846) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 139103053766813)) (node (node (lf 6241361941) (lf 3244331) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 129207314784459) (lf 9445746397716005191888)) (node (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 123709085573321) (lf 7584161893)))) (node (node (node (node (lf 1204357) (lf 61030211084363) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 51132995624981)) (node (node (lf 1433735) (lf 7449927727) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 14630920282) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 51133398278171)) (node (node (lf 10134659209) (lf 3178761) (lf 10134659209) (lf 10134659209)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (lf 127008023109831) (lf 53332690001951)) (node (node (lf 4228112407) (lf 3178821) (lf 4228112407) (lf 4228112407)) (lf 3825655861) (lf 14832738507) (lf 57731139018789))) (node (node (node (lf 1220741) (lf 1941613) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 1187975) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148527) (lf 120960776315028)) (node (node (lf 1543675923) (lf 811091) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 105564391079976) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 53332555817045)) (node (node (lf 972878685320429716) (lf 3178773) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3959873587) (lf 13422690376) (lf 3959873587) (lf 3959873587)) (lf 110514274869385) (lf 122610245099727)) (node (node (lf 53330676293663) (lf 3162451) (lf 53330676293663) (lf 53330676293663)) (lf 12953526453) (lf 7449731147) (lf 61029808365639))) (node (node (node (lf 7379454313395251101828) (lf 68726792429613) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 14362402902) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299327646) (lf 119311441649815)) (node (node (lf 46732801187861) (lf 8389361724) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 105180088500219139439820828)) (node (node (lf 837756402579759250) (lf 3293473) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 270246767524986916) (lf 138552827412566) (lf 270246767524986916) (lf 270246767524986916)) (lf 1663051) (lf 436900846807679008)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 53331750412361) (lf 1071984270166769830))) (node (node (node (lf 1679493) (lf 1135037413527748780) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 11275477032) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744829) (lf 5973385289)) (node (node (lf 47832447049751) (lf 141304224555201) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 126456051843126) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 139103322218701)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 34638307680279) (lf 128658296356966) (lf 34638307680279) (lf 34638307680279)) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 1008921229322158224) (lf 7047258153)))) (node (node (node (node (lf 1335431) (lf 61030076801099) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 15301910628) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401697948) (lf 48933972254741)) (node (node (lf 1695919) (lf 131407344877774) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 15302008932) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 423388948615282714)) (node (node (lf 12416458903) (lf 3178765) (lf 12416458903) (lf 12416458903)) (node (lf 91882494649641645356941328) (lf 125357211287616) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1646665) (lf 6376087639)) (node (node (lf 10805829787) (lf 3162439) (lf 10805829787) (lf 10805829787)) (lf 35737953542185) (lf 15906513101) (lf 468429893160960036))) (node (node (node (lf 73735) (lf 62129722712109) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 12080701492) (lf 127005875314855) (lf 127005875314855)) (lf 4228341791) (lf 1761367)) (node (node (lf 1812127763) (lf 7047159865) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 119858042454056) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 51133398294605)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (lf 128106595147913) (lf 1008928926708908190)) (node (node (lf 12953329823) (lf 3342685) (lf 12953329823) (lf 12953329823)) (lf 1531963) (lf 14027448523) (lf 495453140528414758))) (node (node (node (lf 237573) (lf 110016824881924623227781164) (lf 237573) (lf 237573)) (node (lf 2066251531580122365960) (lf 15033491552) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356260913) (lf 118761685827734)) (node (node (lf 12147925139) (lf 17249050845) (lf 12147925139) (lf 12147925139)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 123709890978005)) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (node (lf 270246767524872212) (lf 128657491050586) (lf 270246767524872212) (lf 270246767524872212)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 62127843418185) (lf 7047274597))) (node (node (node (lf 918828892453732484) (lf 62129856929871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 12215001142) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171377) (lf 14564384981)) (node (node (lf 10671546515) (lf 17248813248) (lf 10671546515) (lf 10671546515)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 9298167940976811344076)) (node (node (lf 14832378013) (lf 3211577) (lf 14832378013) (lf 14832378013)) (node (lf 252231819058266134) (lf 138554169589866) (lf 252231819058266134) (lf 252231819058266134)) (lf 5436448843) (lf 6778806339)) (node (node (lf 88255274414894044227608580) (lf 12214902838) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115557187765) (lf 5704933443) (lf 62129453998121))))) (node (node (node (node (node (lf 155655) (lf 128108474212521) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 13422362629) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 6107586627)) (node (node (lf 385055) (lf 7584211023) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 13422362641) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 15101272277)) (node (node (lf 14429905047) (lf 3219847) (lf 14429905047) (lf 14429905047)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 9298167940976408625308)) (node (node (lf 2214846491) (lf 3309885) (lf 2214846491) (lf 2214846491)) (lf 104465954168998) (lf 6241787981) (lf 7181459523))) (node (node (node (lf 873787397950718084) (lf 495455339820105770) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 917509) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244535) (lf 414377900465750036)) (node (node (lf 401425) (lf 62129856913489) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 917521) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 14832853195)) (node (node (lf 12416458901) (lf 3326221) (lf 12416458901) (lf 12416458901)) (node (lf 797232803100295312) (lf 116561655005256) (lf 797232803100295312) (lf 797232803100295312)) (lf 3837283095438648967176) (lf 6376054815)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (lf 106115288719541) (lf 1695823) (lf 130307497435301))) (node (node (node (lf 1237127) (lf 68726792478765) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 12885426183) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405487) (lf 47834326425623)) (node (node (lf 10134659219) (lf 1925307) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 11275206696) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 53332555767885)) (node (node (lf 50031738707987) (lf 3195163) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 138552693194836) (lf 33538661834789) (lf 33538661834789)) (lf 128107668971721) (lf 53332690051153)) (node (node (lf 123708011454621) (lf 3195235) (lf 123708011454621) (lf 123708011454621)) (lf 34638576115739) (lf 14966972619) (lf 131407277777063))) (node (node (node (lf 630829) (lf 139104127639725) (lf 630829) (lf 630829)) (node (lf 3837174995301750308872) (lf 15704342535) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533920) (lf 48934106603593)) (node (node (lf 14295474325) (lf 1153060608667254972) (lf 14295474325) (lf 14295474325)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (lf 8412670170696942895236) (lf 139103053766869)) (node (node (lf 4093911069) (lf 3326247) (lf 4093911069) (lf 4093911069)) (node (lf 101167217803412) (lf 128657893703776) (lf 101167217803412) (lf 101167217803412)) (lf 129206509478091) (lf 141302345474209)) (node (node (lf 93469629776035) (lf 1089543) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 101553901350691461298487312) (lf 62129454243881)))) (node (node (node (node (lf 548883) (lf 128108407095464) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 14362001413) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 48933972369477)) (node (node (lf 1433745) (lf 7449960527) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 14362001425) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 1794139)) (node (node (lf 118209782210711) (lf 3293443) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 12483166266) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 53332690034719)) (node (node (lf 2080595991) (lf 3277119) (lf 2080595991) (lf 2080595991)) (lf 104465886920854) (lf 7315628109) (lf 59930162520133))) (node (node (node (lf 303109) (lf 16040960235) (lf 303109) (lf 303109)) (node (lf 88859811120685952419553286) (lf 139271) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 4362592311) (lf 121510330671253)) (node (node (lf 1450129) (lf 508967238280806448) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 98967321215016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 14698504347)) (node (node (lf 14564139169) (lf 3260687) (lf 14564139169) (lf 14564139169)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 114912455614661) (lf 123710025195679)) (node (node (lf 14966841503) (lf 3178833) (lf 14966841503) (lf 14966841503)) (lf 12953526455) (lf 7449747535) (lf 127558718357668))) (node (node (node (lf 9740061023700435124228) (lf 68727060930637) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 14227767303) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 396364601467912214)) (node (node (lf 1220629) (lf 68726792364093) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 105565196386356) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 68725987057693)) (node (node (lf 102814874558611) (lf 3211553) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (lf 8560262138234951729288) (lf 436900847076180048)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 279256166205571098) (lf 16040845519) (lf 130857454854310))) (node (node (node (lf 1679505) (lf 1135037413930598572) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 16912449543) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421881) (lf 5973401673)) (node (node (lf 1237015) (lf 770110) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 123709890928845)) (node (node (lf 6241624093) (lf 3260715) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930791) (lf 128658162139236) (lf 34638441930791) (lf 34638441930791)) (lf 120410416439491) (lf 8302034753247350751392)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 123709085556937) (lf 62129454227529)))) (node (node (node (node (lf 1335429) (lf 61030211084331) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 15033171973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 46734814781461)) (node (node (lf 1695879) (lf 110620845065368920025317422) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 15033171985) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 52232909905995)) (node (node (lf 12416376981) (lf 3211529) (lf 12416376981) (lf 12416376981)) (node (lf 91880723694654925561987088) (lf 117660629778496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7896134315035445444742) (lf 6510338127)) (node (node (lf 6375596055) (lf 3195205) (lf 6375596055) (lf 6375596055)) (lf 35737953558569) (lf 15906480331) (lf 59930162274341))) (node (node (node (lf 1351813) (lf 62129722712165) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 11274616839) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 118761551593620)) (node (node (lf 1812111379) (lf 811059) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 109962437656616) (lf 4094009387) (lf 4094009387)) (lf 46734143692867) (lf 53332555817037)) (node (node (lf 972878684649324680) (lf 3195157) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 3691405347) (lf 138551887888456) (lf 3691405347) (lf 3691405347)) (lf 119311039013063) (lf 122610245099679)) (node (node (lf 53330676293661) (lf 3277139) (lf 53330676293661) (lf 53330676293661)) (lf 12416622761) (lf 6375989319) (lf 61029808365607))) (node (node (node (lf 237585) (lf 110016382146554406048989228) (lf 237585) (lf 237585)) (node (lf 31339370061861) (lf 14630469639) (lf 31339370061861) (lf 31339370061861)) (lf 864796144299262110) (lf 122609976533143)) (node (node (lf 10182836931262867980292) (lf 68726725247036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 105181121531399715726917660)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 270246767524986900) (lf 123159932829786) (lf 270246767524986900) (lf 270246767524986900)) (lf 58829979623499) (lf 436899747296051232)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 62127843434569) (lf 130857387475110))) (node (node (node (lf 1417373) (lf 1957999) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 6510288969)) (node (node (lf 10256632915856606773254) (lf 17249042656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040468655) (lf 128655075131446) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 139103322218653)) (node (node (lf 14832345243) (lf 3244337) (lf 14832345243) (lf 14832345243)) (node (lf 34638307581975) (lf 15435956326) (lf 34638307581975) (lf 34638307581975)) (lf 1053955576194228418) (lf 9445746396616225063072)) (node (node (lf 55528894341157) (lf 12080021509) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 1008921229187940496) (lf 57731139051561)))) (node (node (node (node (lf 1597575) (lf 61030076801067) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 15435874309) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401632412) (lf 51132995510293)) (node (node (lf 927837191354318982) (lf 131407344877742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15435874321) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 423388948615217178)) (node (node (lf 14563942551) (lf 3195149) (lf 14563942551) (lf 14563942551)) (node (lf 97318524526761) (lf 126456722931776) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 52232909938719)) (node (node (lf 10805829783) (lf 3211591) (lf 10805829783) (lf 10805829783)) (lf 4362543157) (lf 14832738501) (lf 486445941139210276))) (node (node (node (lf 188423) (lf 68726792478821) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 12214255623) (lf 100617059360931) (lf 100617059360931)) (lf 4228309039) (lf 52232775720983)) (node (node (lf 3422740499) (lf 2072811) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 68725718605909)) (node (node (lf 17044376608787) (lf 3211543) (lf 17044376608787) (lf 17044376608787)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (lf 119311039013061) (lf 1008928926440472734)) (node (node (lf 15100813471) (lf 3211615) (lf 15100813471) (lf 15100813471)) (lf 34638710399027) (lf 14027448519) (lf 468430992672604198))) (node (node (node (lf 368645) (lf 139104127639781) (lf 368645) (lf 368645)) (node (lf 3837174995301750325284) (lf 15301640199) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260897) (lf 999917878962077846)) (node (node (lf 14295408787) (lf 16980484317) (lf 14295408787) (lf 14295408787)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (lf 125908377215173) (lf 123709890977997)) (node (node (lf 1946378261) (lf 3162407) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 14630649946) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 123710025212065)) (node (node (lf 3615787041520735256611) (lf 3187075) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311931) (lf 62128917192781) (lf 57731273498697))) (node (node (node (lf 253969) (lf 62129856929839) (lf 253969) (lf 253969)) (node (lf 128104984289417) (lf 12482723857) (lf 128104984289417) (lf 128104984289417)) (lf 106115557171361) (lf 123709622509769)) (node (node (lf 12282159251) (lf 141304157438144) (lf 12282159251) (lf 12282159251)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 8265136760400524181660)) (node (node (lf 12684861589) (lf 3309881) (lf 12684861589) (lf 12684861589)) (node (lf 279253966913847318) (lf 16912449648) (lf 279253966913847318) (lf 279253966913847318)) (lf 5167996997) (lf 6778806307)) (node (node (lf 95119098552483) (lf 12482723845) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 5704933395) (lf 7047028777))))))
set_option maxRecDepth 524288 in
private def p2407795 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x287c6918d1d13f5348e077838b043208f44f987ff18b9348610c83789a3f10e46484d1d86ca33e46488a0308720ff44ff4c0d806200ac3f48c0c9a37198c5078d198d061a0468bca071a23285c685cccb144d340663b8a0e995734140778cab13f60e242128d011a16283c63b8a0b01d204d41b281b308f60f5c2338a029a1703bc1c5838905fe342c5058d0f93da27946048a130cba196c39b85cb013d342e07780e90a6a04dc13583669957341407789ed13ca00a4680800118ee282c0748137026a32ac02a86370c6a1acc2cf817d00fa082c1b583d7082a23545154cab9a0a03bc680800118ee282c0748135026e014c4f98c69143e342c6878a03090e0d92000c0ef0002278c507865b0e1223bc475819501f22504513890b125a32aa680cd0501de3404507866d0cd2285c50580e9026a1d9c31a4d019a0a03bc68889f30a6a282c3398a17193e284c6808a2b11ea33ce5138cf3140514d607789ed13ca00a407481370c6e197429a80549a2303bc6888a0b0ce619d450b8a071a2b014c689c1390eca196a688c0ef01d204dc31a865b00a61d745038677142d343e43b8d0d885e23b2685cd0714361fd462e82190f9d34263fa8a1b1a0f137c31b4d05876a280c1db89f31a07289c679c02f00561fec6794d018bf600c401686bf0c4d33fe4fd87bf04320e2a67ec835115d33ee0d181ca99f31c4c67b4cd1806200bc0168cd0984727fc611838899ef10bc4774cf5841e0a1a679c31504cd33c650f8c31143533be44087e311d619243dd498f8116110c49789d7131d33b610c87c0930727844c14ceb989e27fa674c71d19cf10a44774ce58f021f8c4334ce386ba313c1f789ff118628aa60fc7eb0ffe307a651c5ad1945307e60f8a1e99c30c8c2464ccb806200ac3fc8cca999b00c40168ccc99bf0f5c1b14cdd87fa0d8a634c22318d132ae4f589e3195524ce4e289138116244c4994cdb87ca0f3266cc5e10ea9335e47786490a51335636486b519a728ac4608a1299a30d6445c8624999f12b428c4ccd8d9218a2665c5e10a59332638487549943289c6038ca10a1a220450f4cc791da22045134cc5912623aa661c71711e1330641a88d2997f137c3d44cbd910232ee3bc87ba99731de43df4cb7888a0e2265ac23d0f9d32ce28687cc996322544764caf847a312a656c2ff013d32ae4438889011532a627687ba994f1c8444788f2994b1c5c3aa8ca38b5e23aa650cc6d0cb5327e395865a8f87222c3e14c9d89b618c264dc33506f125164ef8944993323bc2dd88ec992f022c0a5892b192b27844a34c93884a324638988ee991f1364646c5630965322e38e8c89884a23ba643c88711d5321638e88ee9907138431c835f0f6132061f7835c98ef00c40168c7698ff08f450f4c7d900e1eaa63dc7810f7931e6270807c98ef17e43124c7587be2352639c4d50c6131c6435807c98df078c1544c6d8e1223aa635c5130cc131a63f58c5c981300c40168c0898cf00bc0168c65865a0d62631c70d11dd3186384865a98bf0e9c1c44c5d805e00ac1314c5b8e6e198262cc70911dd315e017802d06b9315643b86610e1223ca629c87711d93146208807c989f0cbc626c02f005a0d62625c3a90715312626c8630988f1e0444587ba988b137c621c6f10c6131062768660987f0ecc1078282987b22044764c3b876630e61fe8c3698631de46184c37841e0d8a61ac4d3004d30ce4248a1a986300c4017879c985f1ae446a4c2d89ea1eea615c2eb11d930a64f5800313c6022c118892d184f27744b14c25871e308e4f689e508a2113c04f4c218c9616e44754c1f940e30762868c069837137c2a94c05806200bc016850d180e282c31288b50f3a301260cc4ed0c95305e28687d2982b00bc0158266982724b4608c9dd1341303e3c088ba981b13dc2944c0b911623b238dc6010e3613ec3254c03874e300a604c5fb0c49301e33d865c980b286c40087d2980300c40158c009807103c24b4c018a5216ac296496f93ae25ba5ffc32f07ca0d525fec4c50f392fee3bc879a97f3213c428806897ef13843168369081a2fd6205807c97e717ec45d42dd85ba0a4a5f8c9a513be26525f7c7af0f5616842714be98b9a2fa25f6c77b106e209a5f5c77b107e20925f4c303013d2f9e3bd882c97cb21e45b24be3860e22b25f0c8370f312f7e07a80f317552f7643c88aa97b7033c3114bd983d21ec25ebc0cf06b12f56111837897a724140094bd181a6188a5dec01303ee2ef2375c6eb00f92f3e341865c979b01a40dd891f13c2253a5e5c92b179301a45e3c907123d2f1643c87bc9787240c0698bc19202004a5dfc013177b01a448089df12392eee3f6879a977324a44ef89ae976f1efc5b2486789ee1eea432c86710ca01f25dac43911d92ece4248bb187de234a5d7c50d0cb12eb62628b2c8adf15bc2594bab844e08a45d4c013011624144f0892a974f241c5d2c92b01152e8e19a88ba974308e404f80ab015a2e7e1d88138973b041c32e4b9b847a1f4a5ccc0e90c6d2e5e10787ae972b2b743f18ae097272b9c1d18ab097232d043f18b44971f198c5c1863109be2e365c68b4b0cee2ca25c6c66d0cde2cb25c5cae90cde2bb25c4cb8715ce0e7c5654b87872a0e645674b85970a2db43f18b70970b1f743f68b7697072e0459c866d16792e0633986691695) (ReplayFast.packedGroup 6 0x14c61189f7183e04dc06f89e500521f6469a839513f631fc2a784d11a5b30fc0134c7f984627dc02980ef183e04e409b817918fe18fc50181bd0fb2331c6968a1e9a6b014c0778c2313ee307c09c813702f231fc31f8a031a33319c4fd8cb719d531fe3ec80ef00a6308c4fb8c1f027206fc6968a1f18fe331e4f689e50a16027c11d828905ee1f3a31fc39f08b627b40e58c67013618fc4fd4c7f8a9e137c63f4ba1984627dc02980ef13da27943418d190272197432d85090346027c6638a03174234ce1ca8c66998f03bc3418d190cba143450f8cc7084a10bc1c489fa9a5b1f8c5134d19984634064fb8c1f805e00b41c88c1e9847308c5078d011a23198c3448d0f98ee282a680cc23141e0edc02980ef026e03a467fc8ff141530960e48713142d308e07786830cba33fc0778053076e1a0c09b80e91416309450b867301ba143450f8d0f1862026450d8807184533fe07786830cba1f640778053076e1a0c09b80dd0272308c0d1865a984b03bc02983b70d0604dc06e8139037e30943ec88e4984b308c2a887630cbd308e4f689e500521424282809f004e080418fc233050d000607789ed13ca00a40008391063e308c5058c2513e60e6c1d083a313f627dc5018c5f08f631dc5078d01140e015467f81389a0327b44f28001184a27cc1cd89fb0746280c07783a113ee317c225844d013e1a0c677c5090cb930966118a0b063e03bc63b8a0f19de281c612865d19ff1a046884c3f846a0e2a612c31f1846282c61289f700020e544fd80ef072231dc5078cef140e13b461f8d2c99df30944fb868319dd30966118a0b063e30946804c7f944e1fb450d4c25863e3464611831f01de309432e8a0709da30fc50f851319fe281c01487d90fe6286c1078bee987f1fa467f4c2580020e440778053027204dc06e865d00a600041c880ef13da279401485090a0a009c1008c2513f60e64501848b037a0a04119809e984b08d46254c2380020e440778c23063e00041c880ef184a283c61f86870d12285c5038c7f13ee0e5460689fb143e08f4698cc93071931fe61f8689140e3094507831f01de34c44fd8c4b181a31fa698c00106e230fc3438a17184a32445074cff806200ac2944c3f984a283c18f8001072203bc67f89f7072a27ec61f8a071a5f3034696ca1f1a2b08f41c54d0598a61f5a61fc00119fe30fc4fb4cff872203bc4f6802919f703a409a86370c6a05f42cf807d04160d9a612c001072203bc33e865b19f627dc0748c250eca04d267dc0ef0cfa1974276831f006200ac6778a0719e714a43fc8a2699df000461fc39513f60e7c501839101de014c09c847b07113096077867d0cba196c2e58001072227b44f2802901d233ec09b81350c6e18d402981a302fa12b42cf809f03961464272848b047630fa18fc00101de27b44f28663063e282c33986690cea285c5078a07184a27cc1cd83a1074627ec4fb8a0318be1134225809f19a31cc4650c5090cbd309618f8a0b0cea281c3348a0f0ce6285c3318001072203bc68a431f8cc600041c880ef063e283c336866f142e281c29a8053184727cc1cd83a1074627ec4fb8a0318be03a423a83648a6b0e440778139026e07240748a03073e27da18fc66300020e4418f89f3074214d44fb431f81de198c32e865b0b9600041c889ed13ca0c7c3b28733026a027c07489f7073e0e545018ba193f61dae2258ba107190c7e07786630cba196c2e58001072227b44f28029142e19dc503850500a604e409b8179034603a406f81cb013e27dc013847b04660e541c689fa800300044fb831f0ed63344505476b800227dc6798d0519e600044fb8c6713f603bc017802d0ed6283c1ac88b7071608f450f8cef144d1dae00089f718ce27ec077867d0c83197432d85cb0c7f03bc6278c22863f00044fb80ef13da279401486631942283c334866d0cde19045058a17140e18fc0298c25027204dc0bc81bf0ed6037c67f8a1f100a154c2a884ad09b6142c013807d013e08dc18f828899ff03bc017802d1a5a0d6445b832d19fd34b63ec87dd0aa6137c50d463f9942283c31f800113ee27cc68d8d2b81de00bc016802b06b2098c196821913f634a6644838e9a2720d43d44ca18cc600044fb80ef1942282c3398675142e281c6798d1300a634164f98d051a371fec5134d0581de00bc016802b06b2098c1968219071627ea679c00113ee34144f9802f005a0d6419689fb075e33ca650c663000227dc07789ed13ca00c4017802b0cba196c27687090b961d9c4f98d0519421d943ae87330272027c0298a071a36287c11d8d270f9e1f644018a27143623ac3cf88a30a4d349e43b88ea9a3727943d985191a2f12b43184ca181de198c50b86771942281a682c00113ee3096017802d183f0ec463289fa8ecf03bc017802d0056307c1ac8c4f04c60cb44ff8219184a27ea000c0010cc61d9c63b8a0b0d0e1a2468b4cab84321f5a3b3cd1b00031d9c505800111ff19a463b48e5900e20146784767995603bc4f689e5005203a46828137026a18dc2a2805504f618d41b5876711ca121c47f4d258e161d42691c4ed0fad33ee07480ef13da2794014865d0cb618dc31a85330b9612b42cf875d0a321394401853500aa0ed4099817d19f5347626f863a995732ac3318d051a3631dc50580e90d0e1a2450b8a07181a)) (q (ReplayFast.packedGroup 6 0x4fe09f8aa5120e2aa2485c8770f99241e3bd88370fda1e6209fcd19154207a455280af01562aa409f8a7d047a21f61d882808f2b10941c7413f896a2a846958a99027e21f43ca8a88920b2784482487d816202ac402850d0a991e563ca87970337178443d88aa827f34ac54c87950f2e2a8412781e9146227b405780ab01422a4463f8219039e0a1414088051512130c25c85e1077222cc4558a8505760b8c43e822d12be25844b18903120e242c48e8905125a01a4009808b036e03cc09f8715085a066a63fc79703d202bc05680ab1a6a03bc63f8391072a0a2c0988a79100a03a43464c7f83d21e5c3ca8d3501de1dec63f83791a6e0ee42178a8497a7241c25f8bd29a7306dc5e5cbcb011534de2128a99015e02b4055828b026220140678a890d1a178407488b314f20d5c1eb845d091a2a1263fc24f03d228c44f68335065a0dd463f8a8114f20b0415d83b719ba11945424d3595222a643318d350e26193269ac0af015a22e41be838107220e641ca8425150a29e424683d7081e234c5564d2b9a5634be2628d2d8d162a2263fc1d3066a0ce40fc8957120624044b48013093a209463f882a9a571a1c5464d1b865e2fca68ccaa50ef62aa441b88790fb607a433180af01561e643de88ad0432073c15d82811a320edc53c4d19849e28c44f680af015602843de87bb115622b410c849b0b0a147c2d58281072234644838905123e265c009806909920ccc06885ff06ae05bc3114d1985be28c4050892b12c225d44cf808b04560c5c27e842d01ea0cb41bd4d11905a209c2c1855c9a1f222c6864d0b91161ef2684c3d908cd340e1cf832f07b20d52679c8050f9933be11e838e99c724740344cd7815e02b41c88395091a111453e4cd587ae2352663c3e511a931763f98c5c974f2e9c48f4c7f85d20a4a5e0c903178131a627b864a98cf20e44684c5d898a1e62628c08b112e24c44e189d8979f041c5e749a593be269220ec4af0b2613a220dc41d00ee106a614c1e107060d9a612c3ad184708f41444c0d88263142602c59d0b321ea2600c3ad070d1d9e0e386f70ee105360a686b08ddb167c27146eb8b3e13a231fc7af143914d637686ea80bf0ee40e48138800303bc6638a030c7e27cc02f83a113ee0e6c4fd8c5f084a1d9c29a8a0f006200ac0008a070ffe335a000c0ef198e280c31f89f300be0e844fb839b13f627b44f28c5f0896113404f84250a6a283c00088ef19261c2450b81c90bda1a2c3ba476b881e0d92320c50b0f99017e02f89f7198e1904501405f8a6a283c3b3863f13e61dac50387ff11fe282c077802913ca27b402a8cc714060ed407481370d0e285c02f89eb005e00ac00189e304c6099c6068c0119960b7c18d8973120624a44af808b01ea08c23b5ccc7140614d45078767180a23fc5058689076a03bc07481350392285c0d9863f13e6338c017802b04c6099c16f8ca50ed63242602c63f13e61d9c29a8a0f19e6343a3b3ccc714060ed429a8a0f01de19a43368a0b142e072460f464198ce309229ac7670a6a331c501863f13e619044fb83a118463014612c9fb075e3462320c683198e280c31f89f301de27b44f28641073627ec62f844d089633bc04f4c0581de31a462e8a1f04323012611c6830c7e27cc07787eb18451d9e503863f13e61ffc29a80ef006200b4015852909da340450586291812284c330872b19aa285a320ccc714060ed463f45358cc6331c501863f13e603bc4f689e50052190450380550ffe19d433b8a0b142e072429a865b02721c241da8d2b13ed19063318cc7140618fc4f980ef13da2794320839b074227ec4fb8c5f089a112c04f8509180e197c50587310ce6285a320c6410cc6331c501863f13e600040778031005e00b40158767141619cc50b8c9f0392284c2fd862704c6099c35982df0ee21c2451388eb11de2204443876b832a0ddc61447678c8218fc4f980ef183a301c50f85090ed61d9c4fd89f707563092680c67d0cb933ee0d0838899e71a240748d0899c71fac61888ff1436282c669c4df17331a245cc4cc78c7e27cc1d18d0298ff03bc3418c23184b18fc4f987eb0c7e27cc077802f00561dac4fd838b0432098a611ca1f1743143432e476b8c7e27cc017802b0446098a320c63f1a3627ca31fc0ef17420e443b589f7072a27ec31f8a070c82283c3378d2e983f03a4343813497431dac4fb8c6713f60ec431f8a070c82283c33780ef1a5d1dae3208a0f0c7e281c47f876b14161a1c50b866f1a151dae1db80ef13da00a447f8cfb14151906320867d14161a0450b86630c7e281c6118ccd19a5190607789ed13ca2e8460f89f7184a19041cf8395140627ec32e865b0b961ccc3b5809e8c83309460f89f701de319c32089fa984b340460fc0ef1742327c509863f140e307c5058c238cea302260fc3b7174203bc07481350c6a1d7c32d4ba1942e18fc503867701de00c4015865d09da33ca472cc6713f518fe5d08a0f1a222e845078cff00a603bc61189f7183e04e4017802d0c7e14d40e48ce3140518fe63f88e501de308c4fb8c1f00a604dc06f813902f218fc5018d19072a27ec66384d1184a153a663c9e5005234b2612cc2313ee2e845078c1f18fe285c336805301de04e409b81790c7e280c0de81b3198e309450f8c310eaa286c2e98c1a9a3303bc68c4c7f81de) (ReplayFast.packedGroup 6 0x250a70ec32f06a9386e077864e9c3320fc4684e1784321efa70ac3151165371605880ab09da13dc6e24e138fb61e62708c31508d5383e3bc87e11b2d383633d8bae9c17041c32d4e0981d20d926fecdfd1551381e2128dc29c0b1e044458d889c0723245404e01865a0e541bd4dff898a14926fec947155a23743598c671bdb23145524dc1877212324a3c8c111b924b643c8aa491bb1d6405880ad00d601bc4a3892d0dfe1c1446e8774925b37b43598759152a251c3788a99125a2aa24d0cdc106b124b6386892d1b262a82496c70d1b4e2a243d98baf152219b4300870d1b4e28c405088eb1112221c3a888ef0316022c49689dd1342192c34d84a309fd37ee0fa8358995332a432c4df99b86196a6c0c66b1b0137de11b87ce9beb22043dd4ded9bda2a7455686b31b6a2aa26f9cdad150137b64a38ded00d601bc38187050d661d6405880ad0eea2ab46e38df314f136e66dc8d8b14f9371e6638a811552231c6e34df391f20ed405680ab1b6d37c61f788d49bdb23746f64def8c021c2c336864a9bdb251c54a8759016202b4035806f0d661dd454c86ff155237b460d8def1511306e05880ab183537b66f68aa110022a2405880ad0eea2a646f7c70d1b4d37b605880ad0eea2a646f5c8811bc937a62f085249bcf19d43104de58e1a23aa6e5c4ed0cb1251e6e589470d022a426f1c20f1bc3200c3d74ddf885223b26d0cda10f61251e54a871d128d37763bd879a9bb70ddc3e04dd9925a022a6ebc4f70c9d251e6e58a950c02198c51880a113da1acc34d869d11d623bc325864d05de16e40ca84a3017a022c49589e1128e247c4d38dd7151a1bc455688d111aa2aa40b08bf89baf357c310815f0afe05242af83c7103a22ea6eac0ef0261374e3c488ba9b972a54035806f15321bfc33e8a910e161a2454486b31b953746300864c9b9f222c4754dcd887223ba6e5cda715513726300870b0c99371e6338aa49b8b152c5444dc381de0dea6e0c1f514e936fe0f4879a9b5f36bc53a4db3815a02ac33180e9076a04ea6d7cc2515411d666d98daf14fa1d6455687090d6602bc05688ef19ee10945428cd5092536ce048808d1b6536f62128dbb87ae12326dcc0ad01560e441ca8a790cfa36de074813a9b5f36bc5544db38eba36ca6dac84911a136be3ac8aad0e121acc6da875d1b6e36e454283a714f223546d783e5150136e64778daf08522a026dbc0af015a23bc6d78425150212542148a849b6b02440468db38d4a1cf26d8c445150136be6a68dad918e2a923acc7590122023437386f10e7936ae43c8da98f021eea6d3c5e10cee1d3a6d2c32d06a936760678d9c9b47038c1b44da1841e20326cfc1071a01117e22f8750877703a41dd4d9d896a18da6cdc1f517f5366625a854a8eb301bc03587590d4a1bfa6cbc1f50f39365641a87989827304c0454d93910223aa6c4c2230f79360e3388d818bc21d3a471c1f506a91d666c0872b152a2a342fd87590e121acc4718a791b122a146c88a7d065a1a6c45d8d83154a20744754d83917e360a6c8c0ad0156363e0838d8d875e04e26c5c0ad01560e446c24d899b061c2447784291b0f230c54048e38eba360c38488e311862a046018ce71509300e05780ad011e02346018459092536160838138980702bc0568c029b073604037806b0e0e1cac3824d818122023435287409aff02b40558d7d872204e26bdc1f506b935e61118d77862a09926bac4ed0a9535ce3348d718bf219326b7c13901de19326b6c315115935ae26286209ad317e43104d6789da15326b2c77b106e1e6a6b1c7f317f9358625a86249abf17e4311491d80d215744d2891c9abb0cd46adc5f91175356612187d69aaf090c3e94d558bf6354e35a86229aa317ec3114d4f9552353643d88ea9a972a6446188c115022a546a4c42918c5350e38988ea9a7f17844554d358bc222ca697c4f70f7d257e05780ab047a0a02480c4031501235e1d38496827f2a9409f8a751202235c1eb81f514f21dec69f83b5150a0eac53e83d7072207a44af840911722a04213837904a2119246bc13f14ea235c0fa8a7903d203a41b44d2d89861e624b1c6031781156e2ad86a29207230c556490183d204fc53a81f514f2235c074836691af34d409f8a750fea07d453c81ed03e607a45528663151a31fc46b8a99120234bc4b14901954a04fc53a81f303da07d453c8d350fea2a3463f88d70ef617e40f4890112be2ab2480ca99151a1dec41f8c5d1a59235e3bd8a8d0bf207a433189010c42188c3cb80cf06ce0da44af83d711ae2ab2480c77b0bf2198c51889ed01421b243658aad00d22474481890112be258c1b184bf0812004c5408d37867a22ea4afc12d07560da44af8a7c9a6b04fc53a81f514f207b40f98aa50ef6198c5488d35072219f434083ab076a34dc5468a9914fa2a1441f88410f2e2ab46a18a3113da02843148621017617f400989011206247403481b702d6351e21784669a8b1b244684d418bf635026a1c6b51a83230454a4d3f955a34f641f88d29a77337c4694d378d0619f45448c5d151934d609f8a750fea07d453c81ed03e607a43318aa5146227b405086830cfa1a045448a8d1532131463f8367019e18a431286cb1a5717f42ff8bbe9a33109c1bd4c7f8ef62104263879892c717e431280cf06cd257e2048ba31501))) (q (q (ReplayFast.packedGroup 6 0x3b8e21f88ec9dc3014c09d4ed984fe3b64495827f0fb2232459d8b9119663b7e59c8edd8e3a23aa76ccb27186b1fe45a2414f80fa21cc0a787a9186a1eaa766c71d16753a3e5c8827e97f30ee4247492b9ce22d1248fced1111e022c49589e1123e3b34423884500d12f8e4698b46974f180459c427f87722d147368aeb04fe2c9c5458a0b149e3b645698e71174e0c1c45888ad0bae3a3c1ca832d11da10fc220808b1256278448f8ec317f12e9e5d38b3d17c63b6e0e484949db32e9c59e8be307fa07242484ba7974e2d12494c92901152e9e7368aeb04fe2c9c33b8be31516282c52785e11db22b4c19683951ce222ac45883071d32123c24a840303662d1c3aa87171d923b445d34ed997c60ff424783071ce222c273ac4f71ce93b5e27b8da897c72f8c5a24ed585860d52769c0691246275c4a981b8899b14ac296849b09993b463678ecf87ee2352766c8d311a20fdc1fa86cd00d13b2e17782ed06f13b262208ec78e3223ba5d3cba717f12f8e1dc8be29d8b0cb41ca8ec387ee2354760c16d06ad2f8e5f18e8e924b01a44e189249d7f1c74300864a9d7b22d43cc4be3919a23dc73888c7168620e45f188c7168620e47408ebb8392123275cc1810edd39c643d8e709d6f20d43d84eb596863ace41c88d29d631ae459d4eaf9192231c59d8b431d5b1c346a64eab81de0df213fc3b904fd3aa63bc8b3e9d4f14346794905920a004a5e3c31700d22f1c4ba4e9f80d21324490899993ba266274cc2e105be0de2743c8811a853a161eb8997819e0d5a485c9e1132d1d96029890b1d0909fe3b28b4504fe3a1459e87131a9a39c23eac837168509fe13f80530eca18f450680ef12162e0c3ea8e87110220145a0490b8d16072409d890b09213a5e27686509d2b03240b980ec9d1b078c10b4e8b80a604c2743c7d511023a1c5a0427f84fe3a1474c4e87967a1c4c3ea86511cdf21dc61cc4ed0f992f5e029828a84ff39b4575827f18722b4c40380ef00a62f5a13fce6f06460c942428a510eca18f47368e87022206947458ad300a62cfc13f80ef15d62f5e5eb868b1d313a2e1ea88c718de3372743c02101960f5473ec8c7055139be4618a0d11ee014c34581c902761234485c0c71cf909fe3b2880516822d14485827f11021f5447a8e8b10922d1a485cb45100a2d043b288810faa2d144028b411cda2bac22d8a8b1416014c3458e8c8fab350c59e47659cda2bac59c8e6f16821434402876518721f4c3e68ad3043221dc196839506fa03bc63686608ecb2ce43b28e6f1682201459f850d168a230c5a3890b1d2d1d963b28b3f167239bc5a088c3168a0c1c402850d168e23dc424867f115a22cc43b85d30faa09bc2a84765967e2ce47378b410a1a230c5a28b4711ee212433f88d307ae12343b286589cdf2ce47368aeb151a28347378e95100e30e4569832d072a3a7c751848f09220c1c1928b45110222c42e98e869d4b089c3c287bc9d0f201c341805303863a1c2a94ea3951a28341eb840308020ffc1aa8b4700fa07a426e88d3106a1eb274fcb451186220447b88eb0e123a7a750c5ef0edd3a7e33f865a9d2b2cfc74a8b4511023a5c7474e959d2a2ce274ec70d1b9d3a6e2f28bb99772022a74acb3f168a220465e84ed1d293a6646188f69d1b22043bc851d049e3a2c425884d1cc232f410c822909da0a040f4879d096a126c264854b1332174c4ee88b112ee0c5a737ce6d15d62ce45288a8d141a03bc7468c3915a60cb41ca837d0432201c082868300a6040414482870646080c04f80270a1239ba5ebc395065a0df410c8289050e122c0f48bd702753a5e42488ad11a60c1c1eb848e9d2b230c5a388cd11ee23ac749c67f1d231c2432c4e8d968a2cfc7468e8f91862d1a746c88100a62124745c7790f3622b43de81e9060e08641404e898d7236d2743c4dd00f93a1602981c90d1604e261ac203186939d673a87ba9d0712d42e9854a9d030f5c4694e7f9092234a73ec3fd080203b2739c7310cb139b61d68387047a2d047368b270fd20eb41c38219047a2d0473987bd0f0239c2736c3ad070e08f45c88e6c9cf71ae44684e6d875a0e1c11e8b41141a294411a8e6d16722a3411c8cb7021e027c08680270a1e39ec10c8e730f7939ee3bc8781167e2d0c2698e798ae212ca739c3ad1ce60e1a73bc601167539d645a864e9cdb0eb41c38e6d1ce708f45a0888b1ce3231c5a14e6f89a6153a736c8eb0e3a232459d4e6b89ba1ea2734c391072a2b4c733c3fd091921be41a88b290db21b403d886e9ccb0c5c045892912e526764ef899c9cc71e6c3cf877d099139863bc88810f79397e11e83869cbb1fc46b64e5b866a10e41e64e59976a23b472bc42915cd3956121838e88ab142c3e9445388aa02642294e5389ee1942728c6cf11aa059c3a84e4f8882393639388ee9c9711445f44e4987aa231c17e82a89c8f1bec37c807c9c8b1bd437b807c9c8716ac3254e41890211d41c34e3f835e115a71ec5e110f21f9441c88aa9c7719946b44e398fba1efa71bc44d02060e2271acb0d07be2c825f7cbef1c6700e43d74e31866a109c1bc4e2f898a2caa716c2030f5532b60248cac9c5700d401c86369c530cbc1968ae49c4f1de43bd8b749253277c4944e25895e15da711c035007218e2710c8491551386e2768e1a9c3f022c07b892f13ae) (ReplayFast.packedGroup 6 0x2ea22bec3a115a62b6456b86b50bf6379434e88ef028a10ec2be44a99e2623bc475843d087615f41978c4f09522afc5608ab914e628dc55d8abd0c02192c35a869b0c9a22ec2dc86210c46127405a877f175115f65698ad9147629dc56b8ad50d6a17ec32586230ea21a742dc8165016e2e9449b80d6895323bc21d843d11d60cbc6e88b3f14be2a6c5b18b4d16b2180432586b511761a6c2dc874f095220742be8ba5134e157a6e8cc4f065e23bc21d843d0fea07d41aa83d707c60f84248848f03660c1c12f826704320104051838d01de3c7459d8dd116713c7678d8b57169617ec3264f1b8ea232943638bca9e273c4c78ccf1907460e7c5574f19956a0e845674f1391de10a458a8ab5159e2c6c58e8b17163217e47894f179e2e0e6c1d08aca9e2f2abc1ca8ab09e2b37344778aeb15da2bc45588acb15e62bbc2fc83a11e270cbc0fa86b506aa0f0c34e48e387b2238a788cf0d16ae3c3e38e8b4a9e1b1c343898b489e1717042e585509e13177c2ec8bca9e0f03ac20683649e0b2bdc41f8af29e072ba46e68afe9e030bf418081e69dff09043eb4efd8b96171c2594efb8096011c32e4eef8b96146a685c7811a15395e72b8eee9df310a421c8ae69caf23bc6e68e569def373457c8d4d15ed3bd643c88249de7389c778c83f0f313bbe57e8cf715c93bb64f089cf1dd71dec3cc4eaf9d5e2dec41f8b709c6700dc719473b806e00d41b347398e76026c39c4ee989b6152a5f2cbe516cd015605580549dcb086c1be4eaf907221245b74a5594aa3abc4684ed98c6e06043184eb5821a0e22757c8d307ca2b6435c8ad69d1b27943368a3c94cb00845324e61998e23444248ada997b2b643368ad494e301e40aa4a6d809601243eb4a6983ea2ffa532c0e314c30d9c1b282d30429295652a88d091c70cbc1ce88e294bb109c1cb846494b315d42594a55960e1ae45824a5183e62fea526c32d1d6929263ed8cbc94831f7461840279452009a51eca11148128e65068a3c946b281451c4a3393fa28d24f8ca2d1465279650c89e493c328944f049df9412277a4eec9f913b9275e51089d6939f28744e749cb93ea272a4e4ca011391271e50a89c6813f27c404f49c393e2270a4dcc9ef1371011601980448077279c01d49938052264a522c0371d1927a61788eae80ab00cc02a402b814600aa027c0a3009d00ae01e802a809f00f4027409f93d2027a00fc01f013d007600e809e8037006c04f402794da009a520ca55004d28f65288026947329240134a359482009a519ca71004d279652e802693c329a401349df949a009a4eeca3d004d275e5328026939f298401349cb9472009a4e4ca45004d271e52c8026938728d401349b99466009a04ac095004d024e04980268097012c01340498092009a022c045004d00ee01d8026932727940134097812e009a023c047004d01a64c980688027264c00949679326259a045c9c30115243e4e1890e9357270c4d549559386255248dc9c31235248e4eb89229223275c488490d93ae24324d4c9d7135124c64ee893092132774484495b93ba256a4a0c9dd128124e64ee89389233277448c478b93c21e2a4dbc9e1139d26d64f089b8934f27844d3496b93c225aa4acc9e112b124de4f08936924f277c493498993be26224b4c9df12d124f64ef893c8f17271c3c5493193921e2a497c9cb0f15182e4db860a924f26d4305408b9262022a491c92f011501a64938068924324840344911924601a2009c9110025243e4878012921b243400949099212004a5fbc03917ed394e3378e5297bf00fc5ef4bab80822eaa71cc7791c71300e2078c0299cb21e467247c38f021f0a725c7db1cc138de0258e4a9b370ebc71b4ccb8fc2366a3b3c8f50ecd178e33b8cca81f300fc07c431b814e0c6a18cc0a706310c76053831c837302940dc41bb814a06ea06cc02d01b10c5e053831683f300bc0fc41fd805e07f20fdc02f03f503de01f80f681f700fc07d422d808208b2115c041045508be020822e8463010411844fd808613f2280c0430a0113fe02184fe899700c426544c980621322028c0a90bc500ae0158050809f00ac02745e78152179a2f2c0a90bc9035e01680d69d1b0b247464eaf815e3aba667c04b199d1bb601c86ec8dd700e437545f5816217d228dc04b0a35145e02585168a33012c28c44e78072139a02ac04500a917de05885f68be702c42f945f1816217c2076c03501d90c9e0578326865702bc19542dd85660b725f4c04b17d1092e024824a848f01241234111808e0442271c03909c50ca60578328839702b40e5424d80920932124c049049113a601c84e889cb00e427244eb807213aa10bc037042d085601b8214842700dc1094e95806a3a52712c5931c49107601c841c9d6b22dc19b81f90f353abe16383289d4721843d54e8f80a604e2738c87b11d939b62f4854a9cd314543eb4e4989ee3afa690cd210f9d053e5a2814f084a39c44764c35910209fe21288ec829f053c5938c3504fd1d9675a8b44829f0ee40a78a0d0eca2cf47578b44829f053c13f84851cda2bac2438e6908aa2cfc1fe8ad3065a1f6475144558fda2d120a7ce8f1db209fc3ec8a51151a28345a287ed167e231c46188f707723b941918325114217b42858455046e09bc724854d09ba053a773c67f0cb13b964618ebb11ed)) (q (ReplayFast.packedGroup 6 0x2cac3bd81f5124622ec3ce8359017612e4305469f884a36741d0832f0ef607d43cd8355106a20541eb83c311ce1acc34f4d9d95e63e1c58e4d8b8f3a36741ac4ca98952362c3848ca916d622fc5b38b6910f62ed45788f958cfa382a654cd8b0e1212a438687190e2e2af456b8b61117e2d747ca8e0d0cf62d6c3f5888b0f0232a27cac8bf16ba2a4c52b8a130f1a18345958b5f0cee178443d8f949f3f13b47cec67d0cb13e6e3c38f998c0e22ea7cbc1b90ead3e563ff832f074222c44558311061620ec494899519c613341f1825906a93e4e1978781117618243038f910f7a22346ec8909052207ac0ef4f91844208745d44f8f8cfa18c26c5cd8b1f022daa6c5c4a91b16373457d88ef084a10a47c38b249ef724a478f4d8b9b1622fc7bd4f278d6e3dc26c5cf271b153dc62ed874e9e4f1ecc7934f33917e2c826c5cce71b163ccc79388eb10ee19dc6598f711a9a2cd27c4ce0d183a32cc2e781ad0e793cce6c588ef11d621dc7938cb30f9a38cc3e784ed0a263e247b68f711e661fe42f082430a4a12d47c5c7af0f520b541094f8991d621dc4778425102221ec77b8b23048629b41d78eb49b17339c6c54f69862a11926c5c67d1f123dac4008f6d1c560cbc4778f331f1618c47b484e10f42362c78c8c0d11cd3e2e3598da71ee13da67b486349f1319f47c58f889f1b18c447384e118193e2e40888ef1a9a3bdc2128b23020e0ebc32e87c907193e2658f88ef1b9a109457a8f87875e3e1608383889f070f847bec1f106a93dbe1338265039e08c27b4c631019e1e841ab8f5d87ae239a793c8eb1ede35344458b7689533c442548f5d1ed22d1c5b08b6b14de2aac5aa85f90d6a19947934f6997063c447b48b39151e294c5a48b4b0bf61ad4793c69d11de05147934f699e2222fc7b48f7b95be35345704f699e222e0c7b488bf065e3df43008f7b16ce303c7c18b649efb0cbc59d8b5d0bf2303c7c18b5a9cdf39bc4754f7b865e18044778f7d087a10ec21487b3181e3dea7bec6011efa35345bb8f8391d621dc60c4f7d91d621dc5ba8c1998321f327b4cf691ea23df47c0c8bf16ce35345b44f7d865e18044778f7d087a10ec21487b3181e22fc7bdcf7b14ce2a8c78e4f7d865e23bc475843d087610a445f8f7d1efe1ad47c1880110f63e027c1caa714d63c727c0cb331b062dea7bfcb431a9a2d127becf7b153e298c78e4f7b96762d045a18601181d3de621c8bd49eef24e44a44f7588720dea7b9c5cd0a2d3dc645f8b329edf3dac4408f6d917e2dea7b5c8bf16e93d7630684a90f1a3c447ae8b6116d62b8c5aa8ac90c020cbc7a788ba9ebb3d747b4cad915ae22fc56f8de51ecf21ec5704f658ff60c5469a4f6386162f2a7aecf111eba22fc5a88d4d16a53d767888f5d1ebf22fc5628d4d158d3d767888f5f1eb93d8626c84b29ebf1e347a883a1189e23bc21d843d11d622d43068f4f14b62a5c45f8b670f0e1e2440e888f0d4637640a389089e9f0e8462788ef085210ec21e88eb116a19b4325864d1e5a010c25387b50b723ce46ec81eb1e9e24c27aec32f117618047a8c8bf16ba35345af4f438432077a254cf11077a12a47a18b7315b63d445ac4f5b861622c27a8cb4d0c020cbc5b18a9b14be2b0450d860d0cda22ec325864d11de23ac2dc84a7032a10ec2148dd91e7222fc0f58b6f1e9f242440e8f309e870ef4254860d1e223d0c5b08b6b15c628ac5aa8ac90c0219b40fa88e31ea13d0e7888f431576283c5478a5315aa0e843fa81f5065e22fc1aa88ef11d62d441f183e1087a10ec3bd888f1e9b1e6c5d2884117913d0e7888f4d15b227dc51d8a7715ae32f43008f431bca22ec19d833d0c96193447785b9032a10ec1e38dd90d46128c4844f4d9e220cbc7a68f4f1426295c5498abd03ea0e843fa88bf16ba1e6c1aa8f5991de23ac447884110860f8c7abc43d08762f2a7a7c32f0c0222ea7a6cf4d1e221dec7a78f55917e2d727a7c77b1e9e3d4e45f8ac49ea3192c3268f3911dd3d3e33688e303ea1dec45a860d117e23bc511864b1e7219327a6c32f16ae18047a5c8bf16ce3d263bd88ba9e8f0364486893a9e8b03bc1c44f438ef63d0645f8ade9e7f10a46484f3d828e2efa79dc93912413ce60ca8f2d008610ec47585b9124624a449d89531e721a743a8814303713ce619786bb0d6e338c1f0835b1e6f02d406c4f358bc214aa799c439117e2bda798c0bd0d45304e021843b11d616e460984fe9e5b02a40528754895312a42128f2c952b2a5400f801b003a271a797c4cb0026266a794c4a70b56188c31080d30a3e16147944f2d9e2223ba795c32f117515f62be81489e53132c4ca899d17821e1427f4f27887610a478e4f258876387a791c9411bb126a60dc855f1352254a790c6c71e2b131c3104f138ef222ea6e8cb3b0e162ce2254cf11170612a45838b01148629fc5668b0516061ad42fd8de51abe1a7434d864d11de1d3c06a80d31ba112a67888f131e2a0ebc5c184a89e3f25340dc4f1d8bf61ad43a787511946248c4a981b902ba1a72254c4a9160e2c045218a7f160a2c0c35a85fb1bca188c34e869b0c9a23bc3a7875102ca02dc6e8c18f029216a4177857d992a2e92254c4a90afa2afc5608ab9155e2aec55e832f0c0228dc4f98a7311de10f421d86b51176188c34e869b0efa1dfc3a780b70b52) (q (ReplayFast.packedGroup 6 0x24be4978d0284bb28ac5558a6f08b63fc470e8a2b155619cc7c1845b14de3fc42ed843b087a3f447f38717174a3ee44948ce3122a3eb421c8afb075e109419783d71e8622ec24781db060e097431084c100553fc67c18fd103d624bc7f8843d087623a47f34f438bf22d5445a845b1f063f445158aab14de0cbc2ed8425087a10e421d83c11fce2bec38b83af020e3eb47a1838ca01f2304005500d820e2e82805c7131ae1402680382430cc21cd41294ba18d062e82803c2430a2a094a802c9131bb2268c4a080f701a613fc801c4c50c493f9e3398fe703723c6a2edc32f0ce60d640698f831fa2313447688ef0e321c5c8018fad12522e9448a894d12e6338c64a8fb90372052c3ab83d30bb6177c0eb802b06360972801c2e305d20bb412e83d304be052c3ff8949200324640154fff807a01041314ffd8146029c1334ffb898a1fdc31088b517f93fde17182ed04bd3fbe1748bca9f5b19cc7f7492f8ce623bc38b871911da3f440f5802f065e3fdc0f881eb03ea00bc19786c71f723eb44928ba51176224444a82e9125e12841e583530c493fde5e88ff70bfa18847fcc4a111753fde4868909129637640a58ff585d20f4a7f9c929174a338c7dc84c70c513fc63398fd111d623b438c871708763fbe4948dd9174a338c7dc84bb17a224227f6c6731f063f445018a47150623b472c843b12522e944a68ce31f7206e408387570cb6176c3418b1297a317fc5e844bb8bfa12ec3104feb86f63b2c791cf2301f13fa625a87b09fcf25344a789291f723f96651874e9fc713143cf4fe191022c7a7efcb7110f62dba7eecb2110f62c8a7edc77b16a13f6610c8d0a9fa30cbc1f18fcd81aa0d5a0efc00b1182077a129c01f003601220efcac9168e3f44384871316aa3f3456487130e2e1c6438483a11f6a0cbc7ec88e903be0f8c1ab815f0799077e5aa8ac907422aac5378b4704a60d647ed8afb06f63b2c05a81de9fb72d547ca8b4684a721dc56483a114562aac5378f9515f60dec1bc8ecb01de08641118253174a2de45e48e0d0fae196c59b84ed0cc6176c2954fd996aa2d1c5da8f9515f53f5e413858310593f5664a896b052a0f4405b814a9fa7218c3d84fd19f9e35345bf4fcf918a2df27e6c7eb0ffe2de47068b369f7b212c2ef88aa9e9b1dec4488f4c9a9f353c5524c9783ea387236cc1f50f3d12a65158aab0ea21d542c38069137a1b621e3c2e9192d077e06c89391bb1002e0ef800b15c62b4c56c8ad70d6a17ec386869d0d3623bc47583c7117622fc40e8ade8017077c254800b1f7a2daa7e0c87718d93ef659e8abf16ae3eec5b183a10bf62a5c50b8a5b065e3ef47e087210e463f341ac81e9117e2d9c3118675165a3f147c9862716ca12d440087ae9f9b2d5c59e85fb152e285c52d832f01a63f2e45d8fc71f853f263c28ba89f8f1c8c3908f9b1f7d3f1655f87fb16d13f0e45f8b669f7f1e244828fbf17493f064778dcd084a10a45788f8716353ef655f8fb5152e285c52d86bd0d822f247de87210e4622fc5d28b671f7f10ec44888ec9f7b2a5c52d88ef11d622fc21e843b16ce223c5d24fbb874217ec54b8a1714b60cbc0fa87f511763ed41ac877d0efe03540698bc119c6131c3cf884b16d13ebe43d8bb499532d944408b6893530c1c458400b865e077c654800b0e1a1c6438b8b3b1426295c5498b610ce63ebc5d28dd9125225344d488bb1f6a3ee43108623094203540698bc9121216140ea87571a0606e27dcc6cb0d8e2f227dac3a11f070cbc7c149a9967619cc5498a5714260e8419785fd0bfe24240f58d0306b2387406a861507c206e45e487570bbe2d7a005cfb50ce6002c7a88b608c2f0d64042c8b50c2e1e72005c8ef085210ec21e8f2d11d60cbc2fd86b51e3a22ec34d86210c461d440058085103a15fc06a89a89f6b3ed45a34fb78d6e2f227dac8bf1efd3ece45f8b429f6322045da4faf887623b44488f549f5b07ac0f88d2a9f5717f42ff8bc099532b2455e870d1ebd08be083813483bf12a465481df16d62afc5b18ad903ea0cbc1d087f5117e2d9c3bd867d1b15077e654822f15b62b8c56b81df1e81156e6738ace83bf1c345578ce7159e1dec53b8a3b13ee23bc6e688eb084a10f421d8acb111e37642ad833b03da0a440ef82191f530ebc1c3455b9f4622e419e83c70ab624227d1cf9b11761a7e3048908845f32a4254822f0d3e3e8c5b98fa5917e2dba7d1cfa30e1a3d545b04fa383ea0e8419787f506aa23bc1e18fa316c219f47d24fa78b6a2f2a7d2c359019e18d46c586b3116a1a727d1c1f507421fd433e8359019e18d46c586b3116a1a747aa4fa190b201a44ea4f598936140234fc22f1ea62b22117cca90d3e2b0455e870d146e27cc5398e9d1f420db46f28f591122309c117877b065e22ec7cd8609121207bc14881de9f4337345584f598e1a3794448888f1bb2249e21e88ee8d3f32a4254869f16c22dcc38687f514562aac53781f50ef60e843cd8f591c39210654f8a6317951a7e197860d0c7a0e8434f870d16b2284c549877b03ea1fd445d879b0f3a0d541ac80bb1082210c24f83e3124e338a34fc69f1f421f643fa87eb1f122db27d0c67b07420cbc6a68b710ef607d46c5469f8d3e1fd46cec7ff165d1a7e1d0832f0c1a18f44778dcd11d610f421d8429111e1a7c5ac8a571526) (ReplayFast.packedGroup 6 0xcbc81983d9073a119423383cb079a0c24187874d0d1e2f440a5894b12de248c70e8043001200f40208a5304b60a542958d0b1496403453150338e261a3c8198a0f14a6176a819c7090d1e041c32d86610d0613b47f8c3a1189e176c01e8a4b0ffe3cd453545db87423fc42ed4fed9fda40a61d08fd09fdb3ed4214843b0e261c5c38c8fed1702283c529892920522d4a7f6ca5507220ebc7f650299e1225347cb4fed91d210a438b87190e123fb252ac4251f09002e005902920662b6456b870d11de10a421d843d084a373456586b9077a295446a82c507d22b3c53b8a3b13ee421456c509587ce234c15c83ca9eb722247ad5093887a10ec5d250918baa13cc295508f994616e42954a5190aa29427bac3351ee940ce81490330015422e477843b087a2354468874f09760f9c2c48bcaa1070f2c1e7833d029541f6344903ea067420c5698a77147627dc56c908b0d9a1b3c8478dcd11de2b2c212843d087610a456783af1f0a32f48198bc907ce234c423907ca11f1c243898ad50cfa3e545658f17066a423621c8df8a117420c5698a77147627dc56c88d511a231d41f383e9159e422c6e688ef1596109421e843b210b0ebc8428f851979422e53b8a3b13ee2abc38487190e262b547ca8acb1e2e0cd421c8bb5211619dc5688e0d17aa2b72845cecb2109420e56c908315ae1c344778429087610f43398a7714763c72844ca790036007c00e89dca10f16e4792508395b21b244688673097623541f383e918ea420c477871911da29dc51d89f7210a224483e5085897624a4825894d0b123e5a841ca77147627dc21e843b174a2f24422907d918a2b7a814d0290016420c1d0907c9d631b24758507da052002c83e9083957e42068388abca0fb40a4005907d017702ec5ab83e5065e331c81ec3cd0d2623ba05dc3e51c3a07ac19783571f06325c5ab843b087a2a5c50b8a5b077a2954663858f0d8a2f244928ba512e2274c39080bb207a3e6c6438856a0ff1afc663507da052002c83d907120bb284c549905c9e3f3cb425d87511252059478f507ba0e240da83cc17d02753c0e33190770c6e137c5948f031f0e2c4a83bcaf3169a2cbc8068b6ca06f2a4c52b8a13206d41d65a08881168941ce7f28b3b20e31ae4663418f831e02f40a5506d8ef21f843ce504f832240e205dc0b701760f4445d82e7103540a6814868f0016413c8368abea0df32540a5506d8742419a835c6d5122226ea833c3e5152e285c1978cc711a63b04830c58f0daa26f47c18068a09f40a4005904f20c22ae4833905311dd41a600e89caa0a7414c78b506791de1c5c38c8ed1146e27cc5398fef87ca331c46986cd065e38741e588ed05863fba830c3a120c1419605b80d8a0c3417c822d0610d1e331c359904520ba418e69989faa0c31a3c66386b3208a23bc384871320ba3e545074f3b9e76036282fca8b14161a3c1d0905d865e0f946638ed1079a23bc36687192071413e814800b209e41727b8c6cd1ee1417621c843b087a2ae482dcab120a623ac51b89f314e6247c82cc8c51589415e2dc90558ca2192c06080f6a0a71c243898f95157540ae21c8ab1085210ec21e8425156a28dc4f98a73075e414c336902aa0a70f946638ed111a6387436682c32095414605a86050c99412e5e4904b1749413e0059029074229a2826c94f174a06e42ea8754a0971c5c25d8ca30d9a3b4c3aa481b90360a52824c4df0f59411e083813694d3331c3598a69208b0cbc1f28a8b192e2a6c82186630cee40fc5435043814602a41ab80cf0c7212d426f8a870ffe14b281bccc70d9a3b4421d843d065e0f9470e8f83207207ac5e4892507a22e944b88717052a247c4754a69a06e29a281ac429087610f481a5037865e1c4c8208c4d206d4106021803f0cda194281bccc70d9a3b443369036a07f137c318503d9c3a3e0c0f58bbea06f1c4c214843b087a40da5c7c605017a1932534ccc70d9a1acc7688429087610f41f28a69141e294c64b8b4d171e40d67c18bc9174a1c5c8194a69885210e4212903514d2291c81dcf87147d40d65018f8713f529a666386cd07ca234c768843b087a1a3c19790350e8a23ac48f903b07a20ae45e48925174a274c4438a6910ad40ee21e83e520730cbc7c18357122202dc4a5814aa06b10f421d84291da2331c3669035206f40cc7c18bc88c170034008860aa067253c8198ba4a06b10ec21e8717174a3ed45e45033994606e43aa5029801640a47f29031865e0f9446983cb11da205c4628b66903f207c14a5029a052002a610c725184140be2dc864aa05b1c946625029a0523f9455f502b9f0a2aea814c43b087a1a3c7f28a5b142e2a5c813c3a1065e0f9466388d31f6a38747e883570b1e07ac069861519c6248448488bb128a25a43c3814b203b0a541e84fe58d92331a25dc7171fc9077e49484bb1749002e00581df203940963bd8adea0472b844408adc9ecf3d9c56f502189da149280fc4c50a5140764608ae28977338c25d8904a03714343eb4bd3a03222ec3ce833b17a540663bf877d1209077e00581df202f23045b5501591162d9a807cd5f0b16189212ecb6910f62d9a0efc00b03be403c12e50138bfa17fc4825011860e12527a1c1e5054d097656483a104b93c9621e8f2484bb2b24347825c98c303bc630425d955629bc12e8b250852))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2480b8f111f2a19f4578892f1bf1313e2ee883b115523f60a1869c8f1710f421d8dd91822250484990550c9a13b42538f250f9a13fc006851d0f161e3440748fb89fe194a254c55f0d4503ee7a68dcd000e183400580fb14de2aac5158ac911f62bec1d788fd1f2a2d543369033095123f66e68afb159223bc21288fd1b9a2bec47784250c1a1a3c2548f8516a912a61d08aab14de23bc214843b087a23ac6e6866d1f6a3c7c25481b9129a24f482b89288bb7223c2ed40fb9e9a03ec7af48fd9f0a1ce207dc0071e9a23bc21288eb1b9a002c1d080fb206a221c44088fd189e3ed446087390c7a40ec7dd86771e060f8c7f88f8714f53fc6214843b087a1094849892312a63fc47c38aee9e070e844778429084a373419783bd192e0d5c0678f029f773cb47dd50359e9a03ec47588ef085210946e68af914d6230439c8b5f1f0a0ebc5418a03206619dc59a900d163e222c7995033874223bc214843b087a3c7c81a86b70ea212ec7bd4fe79246254a7a7c7550b0e1d4279cc2450fad03ee1d08f4d11de10a4003860d065e23047f380fb16be19b430088bb1e9e313c325864d03ea3ce27f3cdcd07423f9c6278fb520823eec8198677171a3e54574504194f63cb47ca866d151d40ce62788eb110235346e68fbb0cc619b47fa8e0d1c162bd27fac8bf16a13fc67848bc903721adc3a94fe7947e3e548208a529f7723ac44388ef085210ec21e8fba9e3f23bc214843b087a0cbc1f18ec11e3e0d5a7ddcfe712463b044a98ff09eb314ac7ac852c9e6b010c01e8f3514953d363898709000e3d3433b8fbb15922d5459b83a11f2a383457d8b7908723fb61118c9a9f7719dc3868fbb1f97230455e4fbb87421c2419788c11e222cac7ca8e0d15de3de45ad4f4d800e002c47b8f4d0d661c4c38b87190e1a1c2419788c11e22295c5498abd1f2a19f41d08aef0c6a10e45da80cf1fd60dec1bc83591d96003400780c1044607d45d28b5f117621ec3c54fb781b20d6207dc43901f53b061978ec09e9b1c4c38b87190e1a1c24197825b1e9a3c4452b8abd1f2a0e845778439176a3fac1bd8c9b1d96003400780b50182088c5d2908516bd3d363898709065e23045648b5507423e5433e908d15f5176e0fa87f51e9903ee57c8f9516a5001e0038b6b1f021c2459e8abf152e285c52d832f11822d5c78887210e461c7407d90291f6a176c35e86931792424c5d28ff511d903ee55f8fbb16c617ec1d08a97142e296c19786630cea2cb445d892f11da21dc78e8b65112a1e143db8783174a37641bc89051282051c06980fb01893c764008cb2925f10e47058af08bb717ec54b8a1714b60cbc5e88fca878f0cbc1ab83cd0796034c0c983c683bf424c49785871791002621d8439087a424c79281df1bb2248c5e480111822270439485f90c9e22ec3108785098213fa003c007001223bc21e843b0852176c5398a37157a2ae43398f1c8bb723bc47585db14162a2c5278b3b07422d1444390931f6a3fb435d8fb69fdb373457588eb11022d045278a8b1416369c5938fe7201a2e0a7f3c8ef087610f447588871246254c214832f1fe23c7c1f183568bb723bc81986b50d961b1c5098a5715260e84339903480131c3438c87171426295c5498abd167619cc7da90290bb610ec214909312463ee44a981b916be3c243ab4007865e00240038fe715721b2c56388eb1b9a2ac453988ef087610f451b88871246254c3398429156a10940dc83af1f0a2aec2fc88eb110223bc21e8fed11753f9e4778429087610f421288eb1b9a0cbc7f38a0b1516293c5758b1507420ebc5a288871246254c7c28b831f6a3fc4760c3e31d813fc60dc8f090ea93f9e3658fe69fdb192c3aa84a70bc2304a7f3c8ef085210ec21e84251b9a0e843398fb5189e3cb47f38a3f2082294c7c38a46800f001c4608ac892df0f4c1e682b705d23ee45d2492f91d2424c45587458b1e2f22003c96f0e8a1d1c38987090d1e0cbc003892f014629ec54783a108720dec64d80ef04462a7c5d08aa70cc22a1c3fd8f9789da14aa497c717065e0e847da8c4f1f7224bc21c8a3f2125001e3a287470e261c2400380a3151e041c32d86610d0613b454387ff0a55001e36386cb0e8a1c4c38b87190e121a3c19783a11f6a313c7dc8ce3128a3e5c2ed8043000e294c0a58107079a196c1ec86831fe13e5e84988c114dd00260048f971b9a2ac45758a7b0ce63fb27cbc32f0e321c5c3898f9714e628dc55c8ab10ce63c5c21c8bb517a23faa84bc29507a53e5e38987170e320cbc7cb8a8b149e2bac1d08439176a3fac1bd8c9b1d96003400780b50182088c5d28b45210b0d6445d887b03ea1e2a7cbcf970152029433987569f2f1a3c197867320523e5c497c5db007e01041c08a3e8bb70e84627892f0bb53e5e1d08c4f0e2e1c6421c843b085228fc494903515f225342ef8f969eff07ac1ac400980122ae47bf8ac71a9a41627bfca3714e61c2438c87170e262aec083865b0cc21a0c2768ab71efe23b456386730bc21fe44448929122a013c2954f7f8e262aec21284291f0e2ad2004c009206623147bf50338ce63cb47f6c8ef085210ec21e83a11f6a40a46278fe70ea21d3c0dc894f14d6177c5e44009801225be4608b46801319cc4b7825b001125be3398fed04b702a40528756801340a438987170e32) (ReplayFast.packedGroup 6 0x7d41ac80cf21a622fc6b28b42a1a71a14868c6f10c694316862832f189a1c2459f8a5f15362d3470690d31f4a2db439087231f2543161978c4d0e1243443908723188a2ce445f867f16861964545850d1682293c7c940098a3a1d0c38e80092189403e021803f0c9d002638e90d70012230452b400987423ed41978c4d0ff60024738900ea1af2304549500f8e3a1c9439383a11f6a0cbc62687fb001223b4444900ea1ab245401550c587420cbc86890c521a71a1437888c1219a2d62868cc45218b230459d4c458d0a3112707c70916fe40445a9832f1c1e2d1433f88bf16f6230432c8b5f0a1a17ec6078b769c1f1bc4861904f1c1a2dc425a8e0f16ed404638e90b092cf1474176800b218a259c5378aab07421fec4778dcd11d6109421e843b15f622044438dd91232309c01581c9075e40447b7496792ce002a867c05100d226ca7ffc6a30d36051c0a186bd177d304e1978f831fa20d645e1cbc319c52f4e263884b0db1259e28e832f07421fec62688ef1b9a23ac6a688771102221c8678fb312ce3dac83b81f51ffa0d6404280d31ffe2f4c849496791de10ec21e8dcd0bf219a445d864b094e13fc60989a30146029c4b38f6e9ed73fd478e8f6aa19f0cbc34286f1207e3e94866c1f506b2033c31a50c596fe23bc5148aa9084a10e457c81c90d160ebc2488411181a39142f78776a17f1804858c8c116bd0bb600590b105da23e4174c3a121660ba485f90c511da21ec79950cb92462e944e087290bf62f24864c4c1218f1af431050bf8e1210a477c90bf162e42f63408e0a85d30e841978a6b144e2a9c591842907b23e0c6818357079a0f2c64c88ed03d6064c05b815f05d2022c4918ba5120a25c44a582951f36052a859c3a1212e42e485950bb8cde415285cc4292189425e6738b2285db015419788f514de2aac5bf83a11f06250c0e48fcf16aa1a046c78afb08720dec64d8bb5043632640cb82ed10f6022c7f58971017a425a7e7c3a11f062dfc3fd871d16c242e4476887b1f9d42e638e8b6103921c245158aab14de0cbc3a18425087223a40048afb168e0ebc34386dd02761dbc06785d321720d5a516cca30b6e14aa4a1cb7f00aa0cbc4778dcd11d6353457d88771102221c0e483af12862d543408d8492872bec5bc8aab087629bc21e892312862df459b80550cde415427687d70f9a0914121880f145a2d1c2fc878b8f1622ea516caad145a1a1c09d813901be040c4f8825309b239e2858c00b216242ec47c83a11e4b42f48638709219223b443b8881218a2c7c58b868b0a1a1f5c32f8219020e3c92864d0c711da1c7485e887b2181403e6ec9001201d431e38484291df21a2c85f8e0b162d43161ec8f68a18719fc62250c191823d5285fc4290e3a230458c50bd865e1d0c5358aa716460e8421483d906ae0f341e58c9911da119c0b2819305d2206a85dc70911ea2dfc85ac3a1216a23b443b887b11022de434590bb16aa14343eb865f0432041c64d8afaa1772df438e88c516c1403e5d2896b192a3ed41d0832f0bf23f4433483c711762f24807832f06a6034c131814b03b6425a85ac70908722bec34590b51c162d5285ac43915f60ebc34581c911d210947da87fb074228ac5558a6f0e121d0c38e8b6100122d1c36e90b50ede2dcc2e98c97217322c41eb83070919002638e8725065e3f4433481df17a2002285bc685216b1b7481f4baf8cfe2eba858c8ef085242c45928b232167353479950b191d621dc21d8439087a109428e832f11ea29bc5558b7f15f60e843fd8881110e2de46ec8919184e00ac0e4868b075e3dbc183848d07ae325c1ab8b73019e200409a87cf0f9a03fc121850713e119ae33584f7215f1eec45a864aa15b427c8548ce321571b3442788d0a1531b3c853c3e911a9429642890a3862222ca850ce511ee2338a84fc3e71e832144469400b9e82233447b800aa13b0b0c469509b887610f44898f5713b60f9c44b884711a5426607b864c92df19cc19a837b1fd617fc05a80bd12de188a846c4ed19d942163418e0a9e83001c7a08ae2a1031e1410e87bca0e712bc2c984e49e83001c5708ad920e635347a0507b92162f240f98e62a0e723043868ad6a0e3200465f50678e9e06343ab4fe983d23fa282fc7871175417627790169e8f41447a3505b97b20d6282bc4df209d414e0678638a09f19ec3185045816a03e2820c67d0c6940ee1708264a06f1b9c31a50358dce40fa40dcfe7037507760ee881a9f0324944b883e5065e3e02819c7831f2140c642788aaa0570c5c4594f8197fe413c7c050178c06192a7f8c31110a222b27f7c02d005e0d6a7ddc889052a25c449288c515453c260548f089f030f440f582949e9b17e43254f2599362b9a78fc4a709fd3c0e2df85f29b0313b42594a69816e0f4a05dc5c50aed001e0038a6914b6285c54b8abf074202ec3478d81167a40c421e843b204d360630683a10d1e419a534c00714d20e846c08fe51571360653483a1000e42041d09053072a23bc21d843d20b529a60038a69146e27cc539902b11de326438c8ed11fdd29a60038fe51b0229a4838905f167529a68398fe514d136060038d810e1a3c0c81b905c9e07183453490449b0318344778a6920f524be4b4829491fb1aec47e40fb8cd617846c081690ea9001e197800701f62dac55f83a11f02)) (q (ReplayFast.packedGroup 6 0x3e0e24882f3073b0b3c19341eb8012002c1ce81eb1f053eee1f2832f198e1a4c1e64f81909222aa0f5c3e5065e0e843fd8cc711a6427c7f7835521663b04427883903d63e041e583cd11da40f40c990391f762a4a7c0cec1065e0f947f788e921b2338c7c089690d2640727c1c3e5065e1d0c5358a27154e0e8464b8fb5198e234c760858f124a274c42b8f83102f0f2c40b88ec9f07331c1f288d30b1e0e84760843d08763d5c390902720c10e76004839d210e425c33183e5065e0e8464b8cc711de37344758d4d21661acc21e88811f062a6c7ea904320fd425e1f28a6b144e2a9c1d08c971f6a331c46988ef11d63b042c78f57124a223c4e98856873b0e8484b839d150623bc7c188ea845f072411750878012002c84388ef07420cbc1f28357019e10ec21c843d11d635344408f831faa426c83f4f83910e22047c1832f189a10ec21c83e50ff6331c4698ec1109e22944908f57184e432a84cc5f901a6186c84c50df998e427c36986d11ead437636186c51ead41fe83f8a8aa1b719a47a64fd597fe07ac7c190db0462258419783e506ae331c7608fd4a1b7028c05390d38ff60992865c03d1edd421e8438b5307420f941978357019e072411790bf9b9a2be2117c3af045d426e85c8634a10f0e845538a6b07ca0cbc84d8b450cd217e41ab8d7120a2192c4778dcd210e23aa84dc8ef07420f9464b8b71154e289c535832f06ae033c7c98b5f21362cd426f863b21731acc663509b8c0219bc663864b11d605b436184f709e6426a7e7c5f915713f2e2de85f09f6714cc25684e49f4b3dac5d24f938dba18d2499c9330e513d7e3b887770b8217c21cec39d21713d4e3c48908982707d46b2494391d635344408b74801300245648ac712862ad421488ed10f63d4a4a1c009158e2b240058c1300aa3d7c4a18abb117e2b1443d8bb51c1e2ac2609c0091592002c5638f5f0e12250c6098aba9b5326bc0284c138cfe22fc562865909da143456189678fc6311a4a1cac90e3a3f2a3c5c7330e62094a176c4b505d3033c31241df9a9a2b12004c00b00120e841748da88013002402a82ed065e002c4b381df12860e843848fcf03922d543408e0f0ee21dd457d859b08720dec2f880ef0b7e197a0efc00b03be1e2a3b3c1c90ee1077e02a8f9303be1d9c43d88ed176a42fc1d08c9707822fb23b3c3a10ff6077c862902921661d9c6098fa511da2ed421e8fb31f6a0e841978c4d0e8619d47e890cb194616dc29284c5217f2d347078af29f671d9c7d94fa587421d9c3fd90c5205242cc7da832f189a1d0c2dd90c10e4642fc7d250c5807a010452f90b583ea098a7d2c3a10ff640a47da832f189a2cfc5278c97174a0f8c5e4884b09861b62609c32f189a292c5978b2703ea2f4c1ac8085182622ea3b3c3a1065e1bc47d281f506b2033c45f86350cf22d420efc3a121663ed43fd90b510f623b45da843d0ece436486281df1182434a86cc0a9014e22c20efc721074242cc7da832f189a1fec3a190d90cea3f442fd90cb03be383c51f50d99672383c57550d3a1a6383c57750c59652383c57447678c1a1d9c50886791e491d9e378887b0e1243141978c4d11821d9c5478a5316522d2462787211eae0f8c1ab80cf21af1a1c31a50c5815a02c46fe8772a16b1c2485a832f189a1d0c45f90c11666299c5518b430e421c8c85fc6751fa2432a85ac6f1216a02b40588772a16b22fc5a88a250ecd42ce21d8f8d911223b23b3c6791f1a1d9c638c86918e140ce2628906942b1c7450a50299ffa07d454d501183920ebc2484f9391820e8438e8709218221ec47690d70e4a3ed41978c4d0ff62cac52b8c4f1eae40a459d81c90d0e1bc43b8478b8f16002a7c6c6f11f191e2e02a878b117e3e4a7e3c4c10a493efe42f803700721ec27c9cd4d16a2383c77b4f6ba03222ea3acc75921b13c9601a8039141a1bc431d4759815a02c43ac87768f1723ac443888110ee23bc6a68dcd065e22fc4608b3316ba299c5518b750cde18043c5496796fe2cd44b3901116a63c945b8868107420cbc0fa8359019e1ffc5538a2714d623045af90d1168a19d47fd8bfd0d7a304e3be877f18253c968088b53166a1ffc5538a2714d622fc4608b7b16be1c843918f9316ee1a044608b5f117e2dec3848aa7144e29ac197865b0cb203bc28a8f25168a17ec86d8fc711753c9637886310eda13842f8496780aa0cbc6e68af912ce2d4c707c1c90d02363a4b3c8eb11de10f459a8aa7144e29ac33790bf0c9a192c45d84ef0b7222fc5bd881d1f7e02f446086a316bd002600580090742259c6d4cb7f21722c924b3c3a11e4a42ca004c00b12ce383c384800b216a0e847da832f189a1fec28e800b001243147e88da91ed607d45e98ffd06b22f240428917117600ac3be877f04c601046094f6ba18a0cbc28e88c116b217ec45d88bf16de21ec3c08bb520ed36a60058709065e1fec1d08c4d1f6a43147e88da90bf6077c33f88bb0e461c8445f865b0cb203bc276850d0a12227486d8f6b0f022a7c5318fc69ed73dac5338aa3110240cc3e050db8bf60cbc06981470189077e45d8721151e294c45f8b5110f63f1c476814703be3d5c2ab86a09b53434c33f8da8a1b302b40588774942b230450a4da9917e23045ae887b0cb213b42868da916b5434e4608b48a18b0e843fd832f218a) (ReplayFast.packedGroup 6 0x351e6a387092311351e1728a0513fa10bc00a8019002e351c51e8681065a0e4c6fc519783b64656613822ca3231afc6f8513d87de11927f3c32d072610b407a837a9d330fb47e64d479a8e1a2c5049191141a19a42fc89fd0e860cb41728a05072627bc4f3842f06f6454c07a84f3227a119c23281bb1d323f9a89ec9fd0cd20b945028393002a005c00c842f22a60cb41bd80f5227a46368c689f089e71c94279864aa27b0b9450289fd085e0cb41c989ef13ce00a41f788ed176237c41aa8c991d961b4489e4d47806a00cc6a39197232a04ca8cbc2e5140a27f400c8017002a06cc8c28d098726109c6844d4785ca28144fe8393006a00cc00c8017002a27c41f79195026606cc6a3519593fa0cb41728a05072603bc217837aa3271c242e9876ca3230b945028019002e005430686871d8227c431d918f8d6637c28c6c3d92309462e4778c99126546264fe82e519ee28128c3cdf113e1461646189c8a307212446c518190f62fb2776ca1d0032005c00a8a25107e3bb28bfc6b311a945f64478928a2f7328c0285179807200dc3ec87aea2ef23ac2da86a2a2eb11041bd819711dd45ce42986d92273162c4684f25816e0522172d1390d66388c792913905ca006400b8015141a1afc46489c6a2e30fd47a051598772426a89ccf250072006400b8015006e009c6da8a1d1d6e2342792c2e50032005c00a8a15918627c24c2c039006a44e24b7c3fb12222612172c9fd14020b944b740098032005c00a800913b925be00c8017002a27c48b089dd072a3c944b78a190392005c00a801922c227741ca8439066a27bc4f38035006600a41bd837901de04c48ac81330772282433186811396284410d821f0bf203d40798a1511e6192c2dc84ef1751457e38e903d9182271a4b7c43913de279c0148c911d8e23b464c896e9e4b005c00a801922c227741ca8439066a00d40198a391d82286400383b906f603bc09b867d19222842760c0150032005c51c86871e490b9650082e513fa3b044fc915f08720cd44f789e711da373464c837b06f23b2c0cb808b12e240f28b4c6d111a140f619a8439212a00d400c8017002a00dc1b3836907660f5c4e588d30796086c40b82949d831d0c1ca83e508720cd44f789e70052234c663909511da373464c903d1d82163c1e3906aa13700d4019909a85cb280400c8017002a28648b48a0113fa10e419a89ef13ce00d4014803706ce0da41c883d711aa42a484a83cb1d9232641bc86cd19c60b94494446f86ce11bc1b4516f893a15728b6c035006611cc2378130a2d345a44ee516b81ea19328b4c019002e00547f28cc714721acc7115167922226141fc463f8fb200e401b87ed0c7d459627b8a08a2c71fc46095161806a00dc2078368a2bf0e441ca915d8e7627e28adc335181d3b1e21e8ec69987221c6615159806a00cc0e4868b0265455e235816708c945562c285871ad1454e8a8846702d205946af515182de05ac6af514f8d06196a8a6c0d50c45452e45884610ead45261868ecb1159451e3928c86a28b0c1c2e988b2a2870f9446951418472112c1c6513f83ee0fac1aa513d85862f2a89dc43f1d9623b2897c4bb11d623bc4f789e7005223a41778e51225e1d4289cc6e70c7144de21783788f1f1e3c46851358db207d4899c61f06b11e3e45d878f0c4144c646889f0a25f062c5e5512d8a1a2882895c7f503ea1e6a894c1b30261447e0fa89ef13ce00a45e9911f17f9449e3be877f178144960398033006e0a1c14582f30651448e44088aca24300d40199046a23b4474013511f8efa1dfc5df4a5d862a297288ed0ef13ad446e09d8137033e072a781c54f1e06154a88cc849004d445e06a9115898e12fc5df51138346072a888c41511ce0b541b1510f8cf218d26eec1f71bb94436431886100f9442e27c84fb1751105e20a841700f94426256851aa20f0b940eb8292a20b083c3d55103862a1fec458507b80a241ec4d850cf91a623441f983f10b0e433a880c79b21ff22dc1aa50fd8afe132287dc20f10c621841b1836702fe01f287cca99003a006c4f24bbd83de2ef287bc3f521eb215446950f38efe0cc445d50ef8ef21f6c44090ef0f7543c602190f2a1df220447585b721e2010c47690ef03321f6c3bc884921b222ac4948913135e268c3cc85b70936161427e871300a143ce5e490eaa1e322043ed8779109222ac28f8798a1df0bac72550ed876a3372875c5b721d306645d250e786f60bac1be50e58c0613bc3274c798c6a18dc0c18c7897eb3c1c5fa50e3900e014c2a74bc58f022f12870c7a30f4a169286fc4db209d432e00e801f008d426e0e4813aa12f1c84662508783921dda64bc3a1192d18ee01a80390c7541fe25a8630a0c302a4051852d150d416639088eaa08707d43fa8ddc9fdf17ec34e4fbb801600240f58ac71fde3eec4778a3713e629cc1f2832f198e427c36886d317920f348598c9903262e9280ec1d1056a0a527ddc9f314e61d0c7dd88ee9fdf2b1c7f7901d0d0e2ae451b89f314e6437c392868115754076384843915620f947058abb0e3a407455e503989fe193a80ed01d11a5409e3f68ac0a03b2b1c41c905883ab07540fd4fef958e0f9466388d3213e20e456288eb146e27cc539888721ba231455e4fbb87ca0cbc66388d3213e3eec1e6884f02c641aa7eac8491165))) (q (q (ReplayFast.packedGroup 6 0xdc8a24cfb81de33ea8acc433179533ee212838880e3002450e8017002a006439d89dd140a00d401991590d0e19f450c8a1100e204c40778dc9138e26144f883ef1a7a23144f0407185ca01c408f8cfb0395456600b801500321cec4ee860d140a01c401a8033027604dc31d819f0d66072c76091869d77006400b801507221cec4ee8ebb073e281275dc019002e005475d91b713ad3aee1c88019002e005475d8a390e7627741d089f522b20b948b68e5ea36f006400b80151d7628e41c8873b13ba0e844fa91b7002a006400b8ebb14720e4439d89dd074227d48ac8a1905ca00d4019813b224218ec0d98a110d661c4c3a851b7801228743bc87dd0f6600cc01b86890cfa28244048a1109ee385c14351598d0e45628b6c2e5088a280450c8017002a00644ee916d000d4596172838901de041c50885f91bad44c63648d689d770e4401a803722623aec50c91650722005c00a8019006e00d41b089dd074227d40048a1d05ca27bc4f3802922da397c8dc89d7116e22e4199833106860d143ee8bfb0f3a188c2c784bf0d962424490884d004d45b61728019002e005421288ef192223b43868a3d138e041c462838b144a08f444589d6a2cb0e4400c8017002a46dc4ee83a113ea45944f8840314020cbc8dc82e5006600dc238916d070a0a028dcc009143a0b9400c8017002a397c1c489d7020e1de46ad8a10a36f0f5c00c8017002a458489489f0a2cb0f5c894c6c911a93aee75d8a289f7f0b9401a8033084a0e1489484689d77002450e839105ca00d400c8017002a00dc7df8a2122ca46dc72f89cb07423aea8dbd16507220b9401a8019002e005401b84250896113404f88ed10ee46c41c2823d13960e844fc916d06c146c6172838b0fae03bc2768515142245e62fc864ea2cb0e441728073006600dc50283a313ea451611e8e5f06520a027dfc391006a00dc7df9131940a0e7c808c36713f13efe30683911ba93aee4fc916106c227c475bc3d71cfd375617280331c1e426c3458dd49bc31a2c84d4c9f83160634477432985ea0ca2470c3af0c7f041c65b45b1820e1a0464f407585fe0922004c039006e1ec42d8803500ea280431f88cd11c20da4004463f8032005c00a89f10c7e00e401b8cc10f6101d60398075118e230c439463f8c7e288401b80390f5e20045048019002e00543d885b1139645e401a83d706d227746f089e11f7e27c41f28e33918e2722711c3af1d75378600b8015003220d4013807300ea20444398de1146a21ec45585e1143223d413f83d720220b926f0c31510f622b231fc039006e3adc00c8017002a16c44e591790c7e281401383151bc222b443c89e11f7e46c26f0c63f140a006400b80150b62272c013831522f200d401b83d706d227741f789f11f7e46e231fca290032005c00a85b1139637844ee845b22f200e401b888103d6388c31f8eb71155388e00c8017002a16c44e59179007200dc1858eb7115937861728035006e0e9c1b3463f85ca0db44f789e711da328c4758199131d16c631f85b0986b1acc468463f8032005400b8039006e388c35987b1106a237c89845b185ca005c00c80150b6228d41d680271bc2275c8db8e33100e283431f8dd5020e30d41c44dd5941a282401a803314221a342fc84f703923754327463f802e005400c8de113ae16c451a91b7004e18fc17283ad006a00cc8908137142203bc8a285f922ca193a8dec1c10edd46ee1839122a373289443c88aca28b00e40198037100e1eb41458553106a45128dbc2e5075a198c89091078cc6006400b801522b23a3243ec3a906cd16c600c8015002e37844eb8035006e21f41eb836913ba0fbc1f583ed07b227c47df8a250f02009c31f88790f7a006400a801713ae28943c089ef00521eec6159107002207640eb8fd7105a22ec67185b1134a009c2ae86971285441e12782e506da441c4b0822aa20f27bc014896b1792441c7eb487d807200dc75b887ca3670bac8d951b583b2073c1aa51b385be119243ec019002a005c6f089d705ca00cc01b80270c7e234c4f88fbf144a21e43c088ad0f7a0c1c10c887c9bc300e401b8de085cb0b9451451b191a627c28d7c3390bfe22ea4bbcc2712ed46ae2d585e6a3530edc1b34d478eae16b42f249fd898a317445a862485cb0b9450291ab13fa46a46a389f9006a00cc01b91af07ae11942338307062a06cc4fa83b702620a04077821906fd46be6a389f9006a00dc1b451ad81ae189a8d5c9fd05ca10bc50251a985ca28141cc89fca34f1afc46a4dc38bf61afc3114d479b8628446a38a1905ca281467c89fca34b0c548d1c5e111613df61f58f7ca33b0fac1aa9113857611926e1cdc3233646745064dc385ca351c6e1810500e200d401981332226196a8d0c70d19ed467e33e86369b87006400b80151b86466c51c519d85ca28144fe842f1a8e286431e83931d9223b464c919d05ca28144fe8393065a3b2c2178d47143227bc4f380291fd62e940698fb907d60d5a6e1c2e5140a27f42178d4714320cb41c989ef13ce00a46e1919d1d9223bc4768c990e923b2c2338ba507d63ee26e1c2e5140a27f42178d4700e2072c6e1519d8c7a0cb44f789e70cc62f4476488ed19323faa68cc32d072634628cdc67d1c5546664ad81faa31316dc3dd4df98d9237c26e1c32d072600d40198dc30265) (ReplayFast.packedGroup 6 0xc9c72285351c8e01f413b820f13ca271c51c86eb0b36273c2fd854d13be13143388620930b00244fa840f012a239c45f9111064e0d8c107898493eb0024024804713f20e2c00489f5012602544f749f9801227d40498095074e27ba4fac40f076a123a4c2c985139d27be461845893cf1c346e649dd872a36924e5c5ad21d1261601389e110f620d401d89b913261dec3f68d4d11da06644558ca30f361e644128bed115a07442c2849d05ce244c0458ba51bb226b44b889050aba0b7419e8fa28c7729b431d476390ee220453689d68e77075c116461d8e4e10cc47845db8e261d3a172c4c7097e2ef204fc561095500e632785b70c9900de44a87bc806b21dc3eb403383e607b45df4029875a111472f401983de0cc41ac4017875a0e3200ac32f1e910026172800913f20eac8ae8009805200241c8866305ca00d40198019002e00541cf83a1146a27d48239106801300a433182e5007200d40198019002e005401b86750ce619a44ef8a19147a041c09980091442143432f87630a9500260048a1d0032005c00a8029006e0b943318669147a44841d889cb03ea00cc3398a191c1e2814506861d20d900de00a8019002e28e401486631c5500a60048a1d05ca27bc4f38019002e00a400a8ebb006e0eac1d883af13ba272c50281f50fea4084512877b225620fc42189f1013e28e47608985233628644e38f11142237946e488ef0c0220540ca86a30d36058c2ed409f801228743ce809f010a035439d88baa043005400c8017001228741728037075627741d889cb03ea0ebc5028d031c65404642a83f111a53bb638e8d4c9bc31fdc808409f801228744f7802906b20d7445c83ed0c4a131c04f4dd587d607dc1ae4ccb861e07cc12f4c13820e382c33086830a3128360048a1d03ea332c836835d06b20b141f6873a94130fcc500c6c511a91cee0048a1d13de00a42c6809f897e027c67140738e4623ba038c10f071d00de0048a1d00e201cc00c8017002a00dc39d880522390d868778026806f006400b80151396002450e80270fe201c442480730a3a3aec4f78035005200dc6da88d307ae05bc1b089dd21ee45cc89586d900d222dc3be899b226a1322038c019002e005403889f08e77002450e82e50066006400b8015006e304a31dcc3d13ad01c603980711bc2286400b8015003201c48b082e522da0e2407781071422447c80589c7130a28e2039c035006618ec5068a09142201cc50c868d237204da039c63b141a006400b801500e628245088071006a00cc6ea81c9144204c4077873b13e2447c81e473b802e005400c80710012287475d873b13ba17e47768a01065e2ffc8a1879111753bb600482e5088a397c4074a0985ca28248904a29a0421962504c63b00e61f641728f85001228745048a0d098a006400b8015084a23bc51489f1207a1c343408a189453002400c8017002a3bb446289c70bf61afc310463b945218ea7dbc8f7092128a651482e48c771cec03882e51f6e18ec077916d071118ee00c8017002a284439d89dd0c7628227dbc687213518ee872860d1d76002450e89ef13ce006400b8029002a447c4e3898513e243dc892863b0d0e28643898ed10c9a42847b88911117218145e0893b03de3eda892c015002e00644c289f10012287435986dd11a228644298713225d447e30091b0a02307d46fd88b717f901ce0048a1d05ca00cc00c8017002a00dc03989f518270a1c11e821913ae392c013407380e62822514c67d224101ce0048a1d0fe6006400b8015004e1cec4ee8c1300e621245144bc389721df43ce4a29802a006400b8a28813f279c014833306622f02039c019002e00540048a1d0fe6009c75d8bc314721cec4ee8c1313c207d4127807117f61e6c51088b706aa01cc04f4f7d84ce148c459407387ae005c00a80190e7627740138009143a0b9403983e51b6a27243598445196e18ec1c38245064e047c2464bc3801228743f98071006a006400b8015006e13145e186d913f245841b08e8113e12f0e0048a1d098a006400b8015109221344f8916113ba07d45fe88b50c4a034c06a911e80e300d401b807114122f0c8084a2993c2027e45f89f080e3281400c8017002a28a401391251396002450e809f09da01c4524912d1479027e01c80330a9a174c881887711021f34510407180e228342fc8019002e00540138009143a0b942768a490c9e2884077850b0712027c7be4fbf8ba615327beca01140a005c00a80190e7627741ec8a290012287475d8033006e109464b89f505160c1c232409f85ca1144227809e978728a400c8017002a01c45068a051d76002450e82e5006600dc3f984c5178627d4143823d0516275c183877918ba2ff40f781f71efa0d4c7df9164a37303bc80551b789da38e28d8c71d0c99451665185e6945300d401b9011228a28a28c3c915009d3df64f789e70052189431488b91f56163c74c8ce29787002450e81f513de279c01484c517fa3fec36c88b5116e1dfc3be858f0c4a3a647be8bc2a28b3aec00c8017002a1f640048a1d00e2283450282e5228a272c40581f5062a304c471825f13c2272410c838708a2113c04f88992361451600c8017002a0b948a289d7236e0e1c0049187143946de00c8015002e45144eb8009143a01cc019803706520a048c3c2191c95451617280730066)) (q (ReplayFast.packedGroup 6 0x2a746fe91d311de13bc45c864706e233dc542813902660ed41dc80cf13424222323cd7d09de191c6fe91d303da2a2447788eb05de06546c388871551361e51880a11bb2250485d44ef9b8a2a8454e8dfd23a607b45448d7d11de23ac1778877032a28c4050808f011a27b404884f30c962e946ec84ed09de473453e8d870fae422411e90f314ea24241d081f5016a0ccc1ac51cd946227b47b5c0f306ea3daa6c3cdfd23a635f4477842501de345e1d58388983307b45448dc5154235f431e809118322a746fe91d31b0e2a3447588770f9a345c28b4d8781de02b405585f9098a476260cc1ed1b8a2a846c391d311d621dc60c8c490c7a024428b87cc98332a342fc8c189b0f361c55681ed151235f451880a113da1acc46888d5058a473447788eb032a0bbc5548887202e213c5d28a8d22a22f228e6cd87155a35f435988d1106a2374389864915321b7454691cd206f12d43d44d87811e02340488d8710be2a945548d4d0e3a1c4c8e98a950dc22a626c3cd7d01de35fc047808d01221ea43d584b503d2474484491db151a40dc0678359065e361a8edc0ad0156476a8e8c7ab0f5212d407780ad015608248e88a8d23b717e48ecc62523af033c09951d189b2270c07190378c6a40dc46e4d13896a344c46851cf827604e40638110a02f1acc46e86dd15321c4c6d34d7d811e02340488dfd23a623ac88f8a95155221ec6f64d29874237ea0f6cdc5154228c405880ab13da14748e78a9d1bfa474c80b87d9100a29d45548d290ca2193447584ed116a181430188870a9613fc25a899f0f3a07b44824d299b8a473c80b80ad015603bc6be80ef15422aa44028a750fb237f48e98a9d146202c405680ab0142023c04689ed012204cc0678d2914fa03d407991d1096a2fd42a584ed0c9617e44758a8d1112221c0748ba52112006448251d1819e023c046809123a2189454680e923aa4222694c0ab015a04cc0678139100a29d43ec80b1011e02340488d290756152c84484b523ab07d48e24d298f9234a28e8ca31014227b445a860311d61e74444888703da2ea280bcdc5239e37f48e98a9d154218f405880ab00de15442a984ed095a13a48e8864b0ca222e407788eb11de21dc05680ab011e023404881330272033c07480df2112405c1ac8a7d03ea10bc53a83b91509474e05880ad0e121c4c3b78a98a3a302bc05680ab011e02340488391027204ec063811101d2270c121908905120e8453a51cf9b8a2a8405880ab1002306c2a88553151a13b425a91cd8bf202c4056864b0e121c4c54c876f0d6618826e2d1cd0c7a37143d980b1015602443ec87e922122a226e2c7131532023404780910e3a2a54056870901621dbc36e8a8d0bf219a43708aad0d661c943938a31014227b431084b51b8a188c46888d502d616341628bc9174a2254615cc2b0f81473647591cb91022aa28e4c1951bb1470e4608a94a38318f4048808d015a02c43b787410d1e1c24334866f151a2a248e191c114f2471e0748634a3832a14048808d015a02c43b78741015e02ac1cf91c1155a40dc31880cf01be12d426889c3238a07a40fa8a75100a08dc14251c58f3a22dc1ac51c38cd22a343a180af015a0284047808d13da02446d988f521122ab4554884921ee23bc46988d1084a0f5c1fb848d20d60ee48b98a74a21315448848552a3832a1405880ad011a02441f78df11a7a1acc552876f118a1d028dfc08b12ca08aa8dcce4b1551399e05780ad1ccd31be22283a700ee46c40b9817907aa123446382f118de0d8a8d8c3a706c9466e1ef8ae4a2db20dc412516595ca38145865161871601d41c4512d86ce0d8c0bf912ca2bb0d8c89ac405080e01f2897c36706c61eac3d7817f0b4244b616b807ca24b0bbc389900b0bf2065432585b918a1448638988eb0c9616e427f4f8d85c23e3288ec8d111aa213c1f48ce2a22312dc30f835d06ae0b0c0e98333177d443618184590136228234fc5a3030601f2303c6070d3d441e35888c9033a05c40aa50fb867622ea74dc70d0ce6379431084c7098a3fbc47784bb0e9e06441778e9a8afb1a8c34d819102c615f2874c23b0f9d34b64298d2ca1cb0f941fa84431312338a865ca7d003a006c00f8a329ec722ac7f888ad189e175c7b1509b91aa41b63a48466a08f23b464c8c9f05c62e924fec67513f94086018802f0f3d405e3e787cd0a0e090c025500980d2275442b50078f2243fa655c439176a0de443b8caa9fdb0cb41c983789f47177c36385da9df706dc36587509d8321e456f4ebb969e3fb45814e9f8a861bb2723c31317952fd624d9016801300245fa44178012105a3c5c0090f15391600490ca98e300246384e2b8012443263cc00921f530360048c78977b002480342538012094a536c0092011025600480948127002404940478012011a04bc009012d01260048048944b002477d404b8012012a510c00914d928760048e46943300247224a118012303203ec00900f921960048864941b22ec4688ed1093e1b343648e9e940b1a24099417582ea05524c2c84917f514d629a88f5130927e616482a68ec700243b149f5864a0a024c2c9e5004e230445f89c71d5a278231dc6730c4514d60048027012a025c29a83a7146622fc46188a1139210e431d453593ea103c4c280090d66012c04a804513860d8c1b282cd0302) (q (ReplayFast.packedGroup 6 0x47b44d04d998d8a1b0c5e449a1950a237454880ab1c1e29f249eca310142263a46ec309151a1d6634380f088470c2454686dd11b90c2618480b1015a023c04680910bf217ec5488dfd152a1a04395876e861348246cc89a10d022a443ac8aad06122a143458a891842108c3068a310142023c04689ed01223e9c3698aa90ff245148e98a7d23f2338c49e920d150211147339089125222247c688ed11620bac909864f09ee14845508e5f14ea0e841325213815a02ac03580ef01ee04c405980eca41336644d0868115224824908c8ef241f0654326520d93da02845e48a311eae42cc4778727174947e68b8909f14f22a04733c4451ccd474e3fc8c21146202844f68e4f24022e945e4917110a2427c53c88d315020f5c15e82c111663f8c54e8c3b06ca29d406786250a460e6c133514594620284047808d13da02441d783b514fa4224727920122e22f2a7d3c9a10d022a447d387250e4e2aa43408a911b32108c1848a850eb22ab451880af014227b446888d5058a0f5c8a88ce3125248048598a7d150211147114fa78eb22ab46cc89a10d022a442118a31014227b4554914711a2235447588ef0c9a0b148a88889032a2f2a4d0cd9908460c245428759155a02c405680ab011e02340488aa901e22a446fe8e0f0ede474c53e8709152a1afc31180cf134204ea6ccc42306122a143ac8aad016202b4055808f011a02443318aa901e237f433a8a910ede474c5448e0f0e122a5453e86bf0bf636644d0ca310142023c04689ed01220e441da9089065a45d446a91710d3623ac4d083f71f4d366605880ad015604ec09c80cf0cae366431344238eb22ab436888d10eb22ab44278aa886131d6455684230cc61a043458a91151217e488891d1061144461f984698da62352184c4230d022a4433185f90eb22ab4610920d146202844f6830908d22f2449491f911da42664448aa888d30fc4469885115510c2618484230d162a243408a910cc648343ac8aad0e8602844f68915129a26bc67181bb07e22f341d1839914ea013c53e90991542397c2128aa9062611a284cc7e909ee234c295885122892f361f888d3057e11b2184c4230d022a442fc868b1512198c9068759155a1d0c51880a113da0e446109099085e23b48a9911114f20edc53a87ff23a20c245d2892917920c3c2344309814227b41848ff708d611941608bcca3a31b442608620a22328c405089ed1be20cb43688ecb233a2f2a84cc759155a483421186630d022a443458a8921321c2422d80b1015a023c046809114fa0eac8448df10d6623e43b950998bf20e446108a310142023c04689ed012233dc4778a7d08620eac6ec908912820fbc6f88bb121321b4c36891110c49108e3ac845b0c1a02c405680ab011e01b403580f1152237f43b7870923a233dc4778a7d084a10a408383ab150204cc2118e9501da0f540108e7ca3a31c240788a91015a02ac09c810723a14836219920911dd482e05680ab00d604ec09c80c701d94826047808d01221c9c3918a911bfa2a5434091d2a40f0e641bf44698eb22ab43a180a113da253467181bb07e211a2723c30d1c8d481642883131159480e3d487b104f22032900c8891dc53d061f88f40a3ff0af445951fd90a2234c15e88aca3f70eb472f4daf815e02ac3ec87e30ff636ba817c5bb205d47e651880a1086210cc5d251f784120da28fac431196147ce4248c1aa3e3232454a51ef87be234a8f6cdcd23d7231c54051e987e211928f3c8c5152947962d685bb11551d663ac88f515522a1445f88c3154a2a048e6c87b1bbd40164448ba4894f17e4325864d146202843bc84a711d623bc4448887032a2e948e69004a3c7200c5cd51e1862a11b23acc8c10eb1476e3eb87cd04e6203a3acc75923b602c40568773011a02443408740a3bf21ec68651dd929a06ea8e9c0b1015a474c3b751db8dc223728ecc7fb1ad9475e65a8a74a3a71cac0788a90a3a333dc53e4d679ace192a8e0c0dd0261405e15f84649b8b0e3c13983889b631b9c46e4d87819e370a6bfc83f0f35205634d881511d535f63378c6898371afc4684c198d92319a498c32d065e36c453e464789da07b6334917881e3371455080f10cd219b43378a8d15322a243ac81ed153a37f48e084ef8fda2aa20f6c801183503c60f68a89155203c482e91d309de361a078cd7d01de02b405591d701e113be6be80ef015602b48eb40f1955207b45449017183235f40778dc5154213bc4018a751afe191c554878d1462023c04689ed0122353407891d121123dfc48489310c0a02fc45d51d194fa03bc8e84e119912317a078cdc5154230642778aa9190e35f4077880314ea35fc3238a7d01e238447bf8a7923a302b405583ab02713dfe1988f7e81e303bc51880ad015602840788dd9027222241d788f108622a12708cd7d01de35fc51889ed120a24fc6e28aa1183213bc5548647100629d46be8a7d01de02b405580f7027206540c483af1c222a12323cdc5154230642778aa9100629d46be80ef03da2a2451880ad015602844f680f501e604e409980cf0c8e474482e8c8713422ea28e8cd7d01de02ac0568133019e2aa40f68a89202f474c6c3c6b3202e357c54646478736191a4d0c43f111223c2323c08f011a024419b821b226e2a141da8f7f211113be6be80ef015a02ac047808d0122) (ReplayFast.packedGroup 6 0x3e40dc90e7194a2e92498c091011e023409f9089072a11845428db901e2129c5488901015e02b40558dbd03d207d453a828104320de41be842501de1234742813080d7129c548813f06121184542878d015e02b4055806d00d60ebc6c8810702621a0c65b80ed15020084005821712be2024145490192620cb47c38a7c894f2a34048808f011a04fc84483091532118438985f91ae632444758c21094e0dd40ca82ef065e24f2253c5f906122a643898091011e023409f90891462028464888eb11761de43bd84a7224903c66dc8091011e023409f908906122a643c680af015601b4078867d0d122a44544871320ba3d1c53c8391072a0e8453e8a751b6624040e6877f042e257c1408aa1043234ba6d9c60520a22e3c63480c5154203bc68a49018122023c046813f211229e41d0839106122a64078867d15221c4c6dc8689151241742308a85146227b45e08905122a013c8488db3155a324451880af015a02842129093120212326d9c091011e023409f908906122a6405089ed21ee428253cc30915320244047808d027e42246dc80f10cfa2a443898689151241747a3860d1b6629e46dd8a7c9e8f0c2454c8713146202844f688b906660cc464888eb1842193448482ef239136ee1848a990e260244047808d027e42242308a850f1a02bc0568f47209a29d400381f515020d542228dba9e8f0244047808d211228c403689ed03d2085c1aa8359039a05ac7a3504d815e02ac4af8281154208648dc4a799b660244047808d027e42242308a85015e02b4055832d1b7a07a40fa8a75050208641bc837d084a03bc246813107ae29e26dec32d015e02b405589dd06b20f5c067848d1c0e04c26d9c309153203c433e8a910e2636e43448a8920ba1834048808f011a04fc8448461150a28c405089ed07720ebc53a8a7d03ea0cb44ee835902d6414406c8935126e2f0410d8379087e110482640f18122023c046813f2112118454280ad015603c45488dfd1b6536e6048808f011a04fc8448461150a0c2454c80ad0156198c339866d1bfa2a345488db39b1e36e453e832d1b660ee48668a749b6702bc05680ab027204ec0778a791b7a0dea4a3c3e721e904fe046808f0122251c5568309153236cc35c8a95118a13bc4a38aad154a20fc3bd9055151a36cc359879b0f3204fc83f509985822f2a6d9c461150a41545468db3128e2ab41848a9911a2235470c885310aa0f5c55284bb21320e441d38a7d239647e454051cb86122a647648a31014227b48548bb5066a338c7658928a13311845428309153202bc056808f011a024424684251b7e23ba82ac947155a47e41848947155a2a64364867315020c2454c8a310142023c04689ed012238648548aa5211636fe38691e6928f118454280af015a103c4a3848d074e2aa453e88c3117e2a047d78aa4928f11845428c0308c22a14207894711ce22fc23c8aa515520d8c3bd88370fda36fa78dc3b51c11300e46188db180511862308aa12396485277dc2bf058a11b246ec58f0b121d5a230d0551522118446e920d11de1c247054ccb857a0c62230d05515220c2454c88dd242a21dc8eb8a310142023c04689ed0122198c3418a89020e19f45469099243e109447484331df60e241c7839107560ec410c908914ea332c0fa8f1b08c2097a90fc4c506122a6451880a113da487c4fe86290c4a1b2c45a88ef19322ff438c82c31fe5487e26283091532237451880ad01560284047808d13da0244067813107560ec48448a7503ea034c3ce8bc30efe23bc64c89090e32376284cd099242948761d58362a4371c6490cc43311dd41561848a9911ba485443b878d0e262aa4443888920aa2a240788309153219b438988dd242a21dc8eb80a113da1a2454685f91df63e8c32584ed0f9a1f5c402821914ea0e8c18a8ccb04ca2f2490bc917005541565548309153219b41b68a31014214742f08755036a37644a0905509da1f343eb823d101d475e3ec87f523ad4856476920d8852483454052138ef21ef2906c8c323f22ab2805c6652015482641f877b1a7a1e6c1eb81e906c547e61848a99011e023404888c711922a9454a91ed8d7238628e9c3871f2f078410a4e67909a338a710c7790fc2362246eccf3155a388446e8a751cce2a94554887b1cb9399e046808f01220c2454c8a7d2342479a6a5c28b0512078410b48dd91ba2aa2679c3091a95237646e8a7c97b3073c3cd48dd8fda10bc46e8a8d11da0c2454c842f1986093c51880a1111233cc548867d17b22a247648cf70cee17844948709122a19640278f9699e70c2467c8a9891bb0c2454c860d0ce6237454887130bf203c432588f10d1a13b443b888119e62a8246ec24f0c7a237454488ed17b321dc4408ea7154123761848a990ce6330c3f685e1098a14b4292804f122a245c4ce88dd187a140246ec4c506122a6433980a113da1df42528bc318ba18841618fb88eb322244584423906a2f62184c309151a108c3ac8a9088470c245468e671502237421180b1015a19e43b7870919cd45160b4846694f3033c1ab80e914f1414e34888249f4f1a1c6db4e679cce108c1848a8d016202b47d38a910cf231b43b74fa79cce023c046809111d61c748f84e67918e2a9443d8aa89343414c1ab48dd9552108c1848a8d016202b446e8a910cf21dbc3848d4d154a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac54e8309153202c453a880701562a3462a8903125a2a42055c06b153a028454480b114ea201c048808f011a01b48448309153202bc055860d155202b41c88395051229f411e920b15421a0c4408d43152102b654280b114ea0c2454c80f1155a2aa4048808f011a02b453e8c25154222046f291c2815b01ac54e80a11512201c05780ab015a07a41dc828a815b0244047808d00da422419680a1151202bc056835906aa033c1eb83b91d16381c24640f186122a640358a9d01422a244038091011e02340369089015e02b405586c9138603c453e832d07720a2c14481e904320d640678eab1d1503c6048808f011a01b48448cc71502335407849c386122a643648091011e02340369089198e2a0466a8cd692070284544806b197e2a72058c06d049e0c24554800b1502240c037d1f11b5901b60588aa514ea01b41d18a8480db01ac54e806f041234bc036406f80de0284544806b153a270c2698d2f00d62a7460187a880df02c45528a75073629f41c880ad015603fc8e0406d81620e440358a9d00da01bc1b187ab081e27b44394aa581620e440508a8900d62a7405780ab041e201c14540b181622a145528d2f80d62a740508a891002201c53a87d9011a023c048830915322a8455488811bca2a546978d890f7a29f46a7c219074e09fc1c34d2f95421e046f64aa581622a146dd80a1151201ac54e8aa51522353c26f84d3151a34bc2fc89c3076a082490f4d4f86122a645528a910e2601ac54e87a913da353a697ca8d152202c45428309153202b405583b501ba46e40984c559bfa0284544806b20ae2a72552c06b153a02c45428c030f5608240508a890f52134c4e1910514ea023c6978c5514fa091c6ba8aa10446342c55288c7150236be21c8c9a9aeb028460b8a8898ab02c454280a1151201ac54e83a7021a3ad48b084250a1a315478e4d2f81622a146018d2f1ae9300e036806f13da300c4394d7580d62a740508a89011e44143d58a7504121fac1238c17154134be6d78aa899e7033c1b240b1816229766798aac816336ec0358a9d01422a2409f883501621ea425a84df1a5e2a32058c0b114fa01ac54e80a11512201c53a8aa914ba47c46f94d418d9238ea058cdbb00d62a740508a890162137c6a08aad155247c455288c715023d1c63a4d4180d62a740508a8909be36c475e492d93da2aa48eb8aa4816302c45568a8d06122a64364892c9a5f0c2454c86c9011e0234048862118ea17ec697492d955247c45528c7523d502c6546806b153a028454480b10fb2201c4008a7515522a8418a892d1a8248546ba922105db0bb43d8492d906a27b449688ac9aeb2a440358a9d01422a24400880714ea2aa418a808f0f4a082412483ab22c235d41b2838707ae109423252159a820c2454c845b00d62a740508a89011e0234048806f11822a5435a86230c42033c25a92210412485428284b3117e15e2910c3ab06cd4856047808d13860924461810d08ae0e3a058ca8d06122a640358a9d01422a2405880ab011e02340489215152235044608a950d6a188425a87af0f52153410789ed09da143453a8aa9154a2a843fd8daaa42b0eac54685f901422a2405880ad015648543258d7309da03bc2a682ed0261487e0358a9d0f5e0bb41b3521586121c4c54c4da587de0e4c6d2520d819e18a28fcc8771a8534e60da8d38a3e320e409f40a181422aa28f3d0a91ead129e38686b90e9d02861848a990cee023c04680910bc2129c55680a1027d1d667c68758a3af1c4c6a649ed80d62a7441a885f13d9401638986509b7f041c1d5838a946322d431149ed827e2ab2050c839109e21445528dbf06122a646438a31014227b4728875511d62f2464f9004990f1c5c64344a7917e0c2454c808f011a024455284a71a99472e341855283371ff40cd51c99792272a8dcc0ef201530960358a9d015e02ac4018c2494bb0f7c52e4e03865e303a09fc3091532023c0468091027e422473d8a952286380a892c717198943d607491a8827f01ac54e8309153204fc107808f011a024446888d30d720f5c54a836307662a148f78e02a19b083c848c3b306c504fe53a813f0ff62aa27f6c42f1fd941fe16082bd04bd34be8f88a80827f04fc1848a99146202bc05680a113da41fc5408d2f118a2a9400588d311a247bc8548ec707ae0f9c3668a8517920e9c246842511da32644488ba49a5f0c2454c808f011a0244697507f86122a64047808d01222324697413f94ea29f41848a99119a28c405780ad014227b44688ec911a61b3436783d7155223dc09f9201174a2f2418883f111662a143a38c890925415612c852ca09b19b46e44d75816202ac07781191aea193a7a3c30915321acc3648a8d1d7b03a431c4e8581e60df26dece81092d36ee1848a990cc619cc6fe91c7151936e611a83869b6700840764d91876e1a240748ee09acb119c23682e1063134be73d8a9497b31b246da4a799d7a18824afc32d06f924f63bf8bd8926320dc4554901819e0f5c1b245d9a0fe241a277c7ed1ac901ae277806a894f1c348e14461912a23b41759212827f176444388aa81e302bc05683ad088a1232035c461150a0244047808d027e42246dc80f1094e2a444808a8d06122a6451880a113da01ac53e83951d9224c41dc8a7503ea0d6406a80d3010a22ec80c893f129e) (ReplayFast.packedGroup 6 0x3a48cf4f3d90061f3a0a1c1431e793da61d18f68a5930bfc12352c7883a1532962c80102814b0e2f09102a5830e143eb52bf820e4af61d7838ca5770f94759507b8cf641ea95cc9791ac94ade31c81190c614ad61918280a56708f460b52b182060e32957c51300954ab61f78466a5572a843e952a990061f4a953c10f089a0e3a94ac515089a112c94a52a58eee1cc42f852a3875a3452950caa523f54a7e1ec83cca53b090c6ab87d70b9e4a7472a81ad1b623c04104880ea53b173c0d7830300394a6e19282aaa53312d44835297889a023c1d3844b1b620e2a94ac01d25154a4e44d88991b614a464ad8920a51f0f5c617528d8752397a945c5130a2a006c0255289803e006c00e8a3ca50f20e44565285848a2ef433052838ac617442cc84b2a5031fec56151ab8a5246ac2964c258752309293fc07d09c218c293ecc75160549ee1668326a4f31a1c8a08634a4ef08241b350e186ce0d9453090e124c549d6108912d0f6149ce3398d528ed3015409b81310ed21a32938cb1516022bac5a08029157149be1dc81c9026949b61798326a2fb22448be4fc7a2aa3f1a935c3af196d49a6072836488bf19b438986c911aa117c64852678d1636fc0838f851b36334404752658d7e1a82931c40d081601f289ec0e700f91d161f7913d08ce2ec46f882bf208e05a43a25261875244b292fc235009149761228386a4b71fec4554bbf87a60f3c19d833d07d20f9c5df525984061eba146c28d1ead437610083629ee71f3c7b987d29b3342cc6cc90dd24af221c82c50dd887a427c86e892922393666859909f11de32643918929174a366488e492f8d8a2f2a213c427125d4956151801ca4a7027478087d70f9e200428b5251848608d4406524f88020ffc03e524d900202821ddc36307760da2925c445070d492655d83a3162d491e27b871d1655491638e8d7ca4872c345908b5d19d22d42628c8ed1932314280bc2c5202d444e1609112a4830e441b38f16a47f48fc56087eb16d948fe3ee87f515851a7e5b987f5159101ae035869ea25b01ac896515d80d64572897c06b225d00260358008882f01ac20b478b80d61e2a722c06b1c8931c60358c709c5701ac7154c7980d631e2606c06b18192ef60358bbc94db01ac536401d80d6007200dc06b0035007e035801e943b01ac50e4e3780d638da50cc06b143128460358a1097ef01ac5fb4be980d62fa203ec06b00f921960358864a47b0b148b3523b8bfa17fc5d55239990a2d8291bc06b011a006c00f801d00961f4291ac7790fba1e626c2c3b11b091bf63ae86fca46701ac37486e500f9375e3378dd6823b0e1c08e838ea4630eac911c0e9244535fe3bd8d7e842f0b4c10b522f87623e12916c5cb0b9e3562915c06b041e44143d785a1225948a62178b22a44f2bc41118b64925f0e6449752258ee21dd42cd85f0a26b01ac89a522380d638241b38009243f0b4c0c1841ea42b0b5c16a836aa41703948f8c3b506c947ae38985f90cda1b246a188d10c42394447788d50b1a0bbc162904aa3871c4c33686c91a863b443a884bb11de327c17789d6a3831b2470c51b98d061962834c06b003e41a2552c06b07161f4c55287ce8bab13d42ea852aa2db0c04123514180d61bbc379807ca21701ac00e801b003e27220a0c06b09be40fc3d487af1db2168c16a807c81a32f2448280d10282031260bc805182d43f6086838ea1d7080c7804e9b9bca1ad42fd88811d3536ee0d28dbaa1cb20e456f4dff8cea1fcc6ff507b8a1219627ffc3df234d3eee1f8831308c924be1ef833518ea47bc84f8c9b079a0f2c2c781631072338c8d981d7125d3c96350869b03263c927c8c77b18b93dee7758ade9e8f042c0494f4388720cd41c04f2981fa024a779d0ef15c13bc611c8c009d8308dc1434e13884a1252329c72711de06543294e07911638826fec8ef11d61a6c17785b518a137ce3bd8ef09bdb2b3419a8aca9bd31994385874e9bbb2c240fa8ab29b8f2c3c4248b089b77032c0aa467196621fbc26286711bd136c6035801b1c8936b63bc8e129aeb2b847608adc9a5f3ac459e86bf16ad335e08080ed027532b62cd8706995716f42c885f298ab041432d4c2584720e1a601c1cb02f2014c09b4bd380d6007400f801b13e12ab628d8aa98a9e15442cc84e8954b06ac5f44aa18602023254ec10f0cb50236035808c95333ac44684a91866a32aa546c8b51e5129f61f78a7c95130cfc53a4007867e001a4c2c8111de5227e3ed8984913b210c6ee4701913a027444f46fd8dfa01e43804a85815241ea540c5fb1ffd29f61fb90e494eb093c7dd4033805e00ca172c02f05c929763f58d8894a3010c88549f9867e3eea4f6c0411f21275e0528f7a9083287c42049cb8ef645b24e1c7f117a524b63f08a50920719a46af46418152272a184c04321d50ae61d6914084a719e486841eb893a43f20eec2b903b904fe17c8f4281e3078c4fc40b18a9e16fc2a940ad80d6007400d801f13ad02ae035801d0036007c51a40a18c820246035801b003e0074510408f80d632b2046c01d04a501be015826680db2d1c8058b5480d702ac0358a9d01422a240568aa9100e29d4048808f011a01b484481eb150201bc52e40af8d96188a056c0ab14ba04fc41a8903151a0c2454c86c90122023c046806d1b8e4222055c0a11512)) (q (ReplayFast.packedGroup 6 0x2c5808b1115fa37e4583535f88ae027471282ff0606025488384ad09a6135c3eb935f08ae027421288f90be21dcc99b535f88a6041c33052a39642302c58f4a7191922304538935f0ae610949c792a308b231649c452a3a6624a8a9d0cddd15994a8e951868727274d7c9cc8e250b7a11ea951c44b26be109495193372726150c40452a388964d7c21284b527024e8435893990a86203c11e92a31b62032c04b84ad1a094e8625a8e25095e41cc04b8805273e2994005539f874e4e760059380a7334e64358539b872a0d5a9ccc1730c694e5e35881730d0e3e4a9cac3a714c14e4e32d86591b620434287804aa72314cc9c5538fa6be115c9989388a6bf026c9af538994e215cc04e809906060bfc71286b102e618d49c48e250d6205cc31a8543096a202440792f1271a4e04757914325f94e361d9836507ae4dda9c4c543084a114c40493890fae19e49c5c4ad0a2d4e2625a87d91012203c3eb84ad0096032c1c58caf07224bfc757938111de4e24775914315bd4e2658e8b6315b60fbc84d5387907e410a9c2cb7d11162de29c1d2fd27024bfc7579142a7032c345848907161d4de61db8364a673106c16c532f8036009a538c8c911824cbc9b79369083a12d499c81a70d5a4dc42a1854514e2174435681a708ae11643ec87010f8e20149bc838b0196441c9bd5379a6f20e9c9bf800b1d5e2c046a28b0694e3007c00d8a7109d14ce620e9338a6ff2dcc5be877b17c14de623c937882e703240b9537d866a17e4607537b819605cc09d537988ee1dda9bbceaf11a54cbe9b482ff06061f5c17a936f084a12d43ec88091016150c2a29377265e07a4140847908ee1ddc99b8e9111dd4cbe212932ea6ef0bfc18187d71182109462c88f90cb21db499b5375966619d45a1537391c62b229b8c4e709d6008c538536f8a821664275536da20e1dba9b5c07900f6107a9b4c533095a139a2b9c8c90ae544f658e83ef15b515ce2b9935f003a0bec047913d0f4a079a9b3cb7926cb30f45bf535f835e069c9af86b0a27b231489e533b862a2c7289ed13d01324cec2a180210ae6389499886b102e618d299dc5731c4a02640128021267613929b0ceaf26c22dca9b1ceaf0f3e234c58483e515b50a8615081e6a6c32df441b8b7ea5372db46058b6ea27b15cc94d87a5227a4d7e4628e24a66f23bc476932711024ca294dc573253614cc25a841d245a44f4462801d0606109400e8eff03d21f64997529b804a139c27187a50b2644f689e922d835e069c358513d803a023c17d81e68ae723242b993370a86151429984df09b6231404d809d08b2115c04e809b004218d40b9922d0c6a202c11a83ad253607fc89e535da69a03ac102807ca45b356491685c90d6105ce0b98154a66f23242b993370f4a231404d809d08b24cf422b880d24a24d6c1d6838b022a048431a535b901a49441d6929b83ce4a6c140535980162c429a0c00b1616302c586533d813a026c01088c50486079c91682ab00ee055435885c50b92356299bc09b11920094010842509ca01e42c98155266d336e1978cda8ae7232404e809b004a109425a933d0f4a4d042b285c50ae616f42e384e30a862004403845908ae4d3432c88c126af2f9423dc76d08f61dba9aacb450bf22d4a9a9cb430f022d029a8cb7f16fa2b2457d8b79269f21e49a3c78114b9489e9138abea683232499e809b013a11649a084570f4a109425a93470e6a1cb4462933f100e13749a688c117cb2f940059348a69b498c9a5c3a706c54d2658185f916014cfe01284e324a24cfa9a3d3410136009401088c50d621c040aa807909c614cc2a085d0a68b009401086b102aa01e427193438a8614cc32c53418f4a027401288c51002090c271933f83ce01ec155531da63a2cfa99ec8c901361074010802509d24cee03c81552673109499bcc590d614cd65b78b4d16da2cbc999c4f7188d4cc63848c88a65f389c476879d265b2dbc4458b6ca387117c8e1532b96aa1c4c5b5531fa63e2d32994cb650e262d3a993cb530e262da2992cb771a162dea986cb7709ee2cd25f0cb7f16fa2f845b94e279c4e2dbc3c08b6c97cb2f945bf8b5516fa475c5b54be597064c3499288ed19222f92992cb4516d21b24310532396f62b1c5b8904315c14c865bf8b7d09de2dca98fc71316c54c763648b62a6370edc1b153198ef61e7298bcb3f1686241c5a2531596c6241c5b353139a8a2da2988d16315714c3e5a68b53120e2d42986cb4b16722d4c60c8b50a6172dfc5aa8b3716f233945be530995d22be457b8af51c7a2bc2983cad915c62b8456f8c1915a54c163e481e6a6072ec44688b1526031b2458d52ff96fe2df44838b72a5fb2b8456f92fb920e2b6a97cc2bd20d54bde2c3906aa5eb0b145e5436186c2273a979c1a501960442978c8c516fa2dfc43d92f08aef17c43b78577220d4bc64648b1111da2ed46ef842515f647ec59252ef96f21afc5ad442180f201ec21044378fba484a21ac435086e2e92976c20f07660daa446c221111a1ef2975c5990b3e1dda974c8490f354b9e191844b09294b96267854d25c7164425952e180fa498c93452df84023b0296ec59f24c54b6e34292c4a5b308dc95452d78f9a1f5c4018246a5ab19f48e352d38cfa4b2c07486350b3e287420b92d184160daa967c1051b614b3648b804ea597) (ReplayFast.packedGroup 6 0x4dfc1da93d727ee4f7c98e8907264d508677b9380a837202c407853309d212d43ec941d0042506aa0fc7372685507603d821514c20da41da936aa8371f5c9b08a2103c20da4740937ea8332bf42178ae4a82f1cbc9fa541587ca0f42a09c65d018e2892a08c38f281f03fc023540d962e350c58d540b82e60da26f6ce291bd950265a88b6727ce3242a03c389070e011c11f8db0a80b10e457554039b620e22a00c23907620e1a9ffc01b1c8a02341c753fd88722bda9fdcb8d1c4e418447788eb265a1e743cc802f05864e144c28a67161a2d445ba8b67205a39447ab53f995fe19dc58353f791de37cc782cb1108722bea6f9cf05087237ca9fac5430a821db29f9cb1116f22df457d888b176937ce6f98b089e0b3c145794df39be62c32782caf71e0a3baa6cbc77b1b2d4fc6358876f033a4e629f7cb0908522c729f6c6b11b7637129f5cb1108522c929f4c88b1bbd4f9e586842916414f960fa8ae2a7c7006c0aa53e18dba1baa9efce35168644a45b353dda7ba220443d8b74a7bb2ddc4458b7a8247232409153db85f60bd416c53d9964220e459153d7a62e48b498753d595e60e5456d53d396a21c4c5b34fdb9fb62d329e8ce270ae54f0e0d58db0a7832bdc41c8af8824723140915367a45a4e8a74fc62b1d3d34166a18b0297ab0e6c5ea441b8dc601f2091c41b0d4a048a538cb470bf22d52229c72b08de1c1a20dca710246106c25684d309b2114a5f2cb0113f22b4a229c8c10f4a167c25a845317ca341275dccc71aeb2b846338ade9a0b230435984251ae92f9635984b5100611dc33081ab17ca44346c6808f0fad2f9625a86b31a0a11de23b93a313f22b4c5f28ad09a0b109468244538d6611bc3838ebb2672114a9abc6810cb14ce69319231876a0d8a23bcb0115fe11dc3338b029d7716c41d5836319aa2d1c59b8b5517cb199c6b4446f83024d5a20dca710246106c37386dd0c5618bc26f87a50d661094237880d17ca363428c8659266d363604d93c297cb21f46ba446f8dba18bc3d2842510062f94229846f27812f9640186dd0b3e10949e086e724611a9e93192ec883729c43d281230dda3a7c2a285330a82200440388c1083511de58093490c41106e2cf841b08a61a9c0c087070cb211dc9de8479a4c60d8a23bc47708f21dd2353d3510d66109425a86591d75106e2cf86a703021c1c03e841b269a03b406381c91b19106e47c87750342115c17f82fb05ea0b6420d80dd03ce0252353c6590e02167c21284b517ca1b8c03e9339089611343534d75a6ce23b46ba8cc727591a9e353846f0ba2442c4fc9088a67323e43ba81a108ae488417d82f526712f963838be526af060c1b44ebba48223541eb836927a23aec3349356a7a33c5c75d8d6926af4d5c1f28b00a79f0f7c58a4a71918a29c20d3c1ab034e033404953cd87ca0f7c56753cb961231d458e53c9a4c60d929e3d36111a24bfa538c42518b2048c2cf8fb314e218ac32c84b50dce1b7421288ef0d664c9c987871316d636d45b153c5847a1f5a98ad3150e264c3a9e1c09d08b14ee65b5866d16a915ce9b0857294e3230453853939ad22cfa538c42518b2048c2cf84eb0a864da432c84b50d6629c4951cb4716aa48b62fc86690c4129c609186b3102f4d84468457391a22f82091c8c5024511ee89a836882472324460842518b229c43d292a308f613842b984d9245a205c22c80951b46137c04e8e2505ea0bfc21286b1027a4ecc40181232771205e2128c590f4a1384004842527264d9c4768d75102e2dd44408b7aa7271e94270800908961364916842510064ea404b93c1272618b49d9813d0d6203342e485c525814f060058b0d1ce22c3a6d1d2631b4500261d3800906c54cce5be8b5516f24ccc59b481798162c2c19783e5102e450a9c7d3550bf24e3a9dfcb7d15f62de47028ac88ecb23543648764a77b4ef49ab8ad4a77b38a44fc8b0d26924df66078b0aa6af2b345658adf15a64df456e447b94e24a8c9ab933108f54d0641c819a88f748b422c809d1c4a0bd417f87a5084a1ac409e817308de4edc23d81238f4a4d044038ccf0cc21964091812105014d06406853326814596585916515654d0632c868126814eee3348a38a75322840485357a6624a8c9168a710f4a10949d593a9276e4d5c358813d08f711ec40393b9a75e4c2a23dc425096a20345f285430a8211ea9abc425096a38942de85930a86201c9ab53b79002200c2c986b1027a4eca9dac66f0cd22c9a9d9ca7511da3d9c66d93b1961a21ec58753a994e21e9491692a30ae64eac225842527524d0c9d8813d0d62164e2c984af09c54ec69b393af91da35d466d93ad9616220458753aba69a0e9c2c9836702e61ac29d4d22d084a4a2c682c661070a341253acb11159229d45714ebb95da3aec55d53a7a4c60da29d2c0e301c2106c16c807ca7472c0c4fc8ad4a71f20e45a852a3a66248b422b809d1c4a15cc17a82fb05fe114c53887a50d62230495184d909c202540658151071601f416c83ab08354e265868839161d4d7e5a18b39164e2d046728b44a45b026c712922ca547114c5388573084a115c04e830305fe3894358813d02e64d7c01180cb07164e249c887d707220eac47692a31aea4a7c4ff8a4314fe1d14588529f865e4a7a9c4c7a50cc214cc271851926d6200c1b485b1260e))) (q (q (ReplayFast.packedGroup 6 0x4f7499b942908723412139c09b0a321cbc0e091bd0d62198c09e8153034a024c0f3866104e609c413a8131091a033c1eb9429289e396c9a4544fa852189472d8b00a76323e4a0b9453260b1cdc3308769834a1ac2125d33f0136389404c87a5096a092c40684e300f616641558327260a1da447b944f03464ec2a27c8f7013201ec19386b1033a4ec62498495076a10823b4c80d030a1f6439781c1237a505c3588663027a054c0d2809303ce1f24330876911724d249aa89f927620f5c24683b5287b3d9ca2753b19cb650f47598af68ed341843b48ded17ca29d478b93a3284e4ffc80794591ece27e49d85459a89e2c3457f8ab3161e20e47b14769876a1da41b180cf07ae18945808e5b15d54c1604c807b055623e4a0b94530e6e1ac40a981a501264c1433054539cae4c9ca1cd40910f6515aa0bc72f28a61ac2125d33f0136389404c87a50a86150440084dd0496505c8de88f728725164a2ec70927374e6c47554598d6205340a9819d00fa024c249941f858e079aa0bc4b511f2505ca0f9436a67f366c99f543598322c3a99fc09b1c4a02643d284b528b24cfc04981530d621c243978737170650d4a048ce728b73534587545991f212d42a185331002505ca1b87370cb1515ea068ddf1a0b3414583544f93f2513aa2acf1900162c1c5668ae515fa395c1f7842f2135514e0ce877284fb3edc13e8492a8a30f94a27cbb5159551360739278a8970cd41cd8f78a893011c0248016a88f2c1c3898b029fc33f845915445873e1d12a21c0ab19ce442aa20c6350eee049c06f8113071a4944024543f87520d8aa1ecb111e0a0f32a1dc7b511d550e61eb84df100e13749318be5001629d48948b06a37b1cbc8de543797064cdca1a842916222c1c580845f160550d658a8b25163644c458b543395fe2c2c5818ce5161d50c61e5819102950afe45882bf1155478658f91e1158550be1e883cd05ce0a52a16c4f70f8150ae1f78afca8532ba457c8af515ee33945765427989a27daa12c271091938f65858e3d161d508e0aa807902e2138ca0ec5430a821dbaa0dcb67178a2d92a09cb4b0d922ce208ec8c10239500694881f8a7ff18940b68620a6774cec56053fd81223bfc51053f1818e011a9f0caf315ee241c57c411d918a04729efc6c916c94ebe1d98366a73b2c245da8af2a7374e344408af91b9a2c3a9c6cb0b1b9a2bd29bfc1ff05010d8600d8bd3015a00741b0536d8466079a9b1caf927362b822b9c8492469139e0ff81e688ff281409b83b903950e0e5878cc715c10a5e9b0847e84f350049ff411d824612d43ec83830ae6139c14b82790a86201431a811d2626201471385410a864d849f8855527ba20944769315a7fa2c32722c20b06c5349e3958658823b15042a18dc524be031c47c80470eee08d408e42798e86183425a868f09ca166469386630c5a15ec9b087d920c24bfc13c88d111a64d8c0b7802f058241aa693c80920e64fc4384872f0e5a1cac9d49391047613a669387d6852f139c25a84e90a8614cc40284db0c6a4c5432c8c070e6e1cd4a0980c71c8a08cc073807d03fe0a5c0f35315a66e4e0421c8429262a497c57a8f05262f2bcc8778af8a4bf371460080c724bd4c5658f93ef164a4bc68778b2289d312d4274870925fe20249b093811dee47ec94686a9a79a234a274c4e500f212d4404907309ce1ac46dd84e90c5a1aa26f9d14315b11aa640492f1270609e69c6936b06ca09e41b444e98d6218d49cc865b0192026c04c93910126228411b87d689cf139c402854309d201e49b4841d096a1aa46f993138e1247ae9ee88ea9be720143808e270a864da420e936f26c212d43ec93f50ede1744358936d11f20704244848727c604f46dd80c905720d946f9879916e537ce6f993ae8d531aa4355c709262e4bfc9b0894326251aa63ec86590d624cdc9bf93811b7610e421e84291b8a27ec53d8a3f15da2bac8f58af08ae71acc2cf84e5100a4f4223fc57317c21e6498e4383824611fc40785410a66150c40584b507064f847c986a90fae1aac9f887092842045e1c78117070d1aa6405880f096a1f64a12942687074f7c407847f09b615042a1880b07064f847c980eb01c601f435487c70d564fc439688a105fa025410281e68d57172471246a98a8214cc2a18a212836081435593f50ede23e4244848706c50e0e23f880f0a860e0c35291c6870711fc40785330a86202c25a87d92686471c31786a9070621dc98a88ea94cb08140f382cb06d10e0e3eb941d14ca03341c1939ca83b15149ced3f7262b4c5499345459ab2288223fc6eb096a11fc43b8545273a31b4a14454588fe21dc20e86eb101e151463685410a864fd4358876f26da23e42448021019243822a2c80b08fe1f1c43b84e90dd631b403c841d101e1ac46dd838f0a8a0084064941c88ff1bac4078533101612d43ec87d708fe4f7ca1487090e5e1cb4a118090a853203ca13c5410a864fd43b781c911f14f7e25a939c88ff13a403d880b101e14cc3eb8f97083a1bac2a08543096a1f649ef847f2836032435894258e121cbc39693a9284709149fb541b94423bfc9b6872f0e5a007223fc36706d24dac240847f0eed4f7e407880b2836037429987d709d201e437584b50fb2288412185450e124fda2a2c41d0a8a150c25a87d90d62441c9a18dbb0272) (ReplayFast.packedGroup 6 0x438453a445388a64d0a898d2a32262497c63a93392481497e580922d1605490658a922d162d44c69b38be4a1c323549e68acd1be22bf27e5d3cd28562b327b1c1031b613bde46a88d11c6a20e471ecb0f18ea2c8a004c8c10011368e6738fe111d534ce6ef8ace8aef2c34562944b15ed15163848f948a872d9458393e9163514661d58f8489172bfc2148b1284e71a1c8e3417182d211b20a6cb8d11d604bc4458b79169e2d048988b64825f2df45a88b6722622d0a038c8eb11de4f9c445824a801301c4462811d024600240b8812f029a09cc96a847d88fa200c15644898b961462156d3dd27e623b49848439161a2bfc71e8b0684e71cac33c93991c4a171432c414d825e05c43d284b50fb2164c27180790af616640a6845b04e6200c2a188f727ba0ab421093070772123c1918c6d09164f74380863d0d1e1ac409e8dbb27c6196c2d385d10cc613b447684890eca3b44984906128a20fd47648d33087e290c82545438c7a1a3c3a1872b0d6204f40b98dbb0cb64ebc330866309da14642d38489a0c24f749f986ad11da066439489c509122c3c57c94511cb512262448c4710722c2c8a18adc8913299c58690b3122509ce13982ad08fb29d400586af24a62bfc5599341160d0ab66e282ac85fb3acc57c42ad8b263bda139c80d09c601ec03c85930fb21cac35881731b76508c33080210f921f1494582ad060a0c1c1398a750d5e494c43d928684e70d9c23e8368829b16643d2936b029a0bf440193dd27e63964476827326110bf62c982fd28aa29d217ece570e12502c358414d91f21cac340876c825f05c40a68543025e05c417e84e10a890bf60b8812f0f4a1f643a1860d0d1e12246e282fc891337b453a8f170d5e494c43d942721b23ea217ec4e11b462fdc931939905fa15dc2de876f09120d8a0a6c1710a8605c42c9812f0f4a12d40a693910d5a1c2477bc6b102e60ed41b3414d829a371638486ad9dee516c586414d8fb212d43d28171101a138c2cc8593025e1ac40b99423248200843568ded17ca29d423b86af24a605349db942710721b4c43d90d911d6290c57f8ab303323d8a356c3b521c104be0b887a5025e150e4018d0489172dfc5bc8f0518790bf63b68fcb273104be09784e128a6048417e85f10b7a4e5a17ec8f90d0e1db2097c4e30b32514c47c8121025e29d43579253282220e457e8bb1159904be3b68773025204bc1b3417190024f740b88c6d268505c6400880709be13743d2817126724ef20b8c80109be12d447c943726264fd2090c7091cad002603888c5023a048c004812102e220340838dc482e31e940918171021a011c99e8e2527523c049fe86570caa4e649a24171891629b41c7412190024c4c9a1400980e2231408e87a5024605c4004880305fa150c1d686ad24be18d434388f7023e03fc09092e726b65122356c1231b8a00222a1d3dd11f209e4a2b872d272e16f494e42fd8b26138c03c93dd11d60abe38493ec801305c403888c5023a1e9409182fd09c20abc00493a30d5e494c43d85430016350c5834543918a047409187a500e205c417e84e1055e00243579253101a29d430684b50fb21a3c3a185430d5a4cf49f886350cc641847d489ff13e62a244fb5253961e27e45704fa990723acc633887b115a22ac0b7858725f11abe58689f915bd1ab640693a9048a3ea22a1c3af07110abe08e81230f4a2314038817105fa138440685430bee0abca0b8e250e7e4ea4358824524a60cae0658046855f3954245832b27520abc04b838f274a1f243e380cd0d5e1ab42e84543823a048c3d288c500e205c417e84e1101a150c9d59417a67a03fc04b5411a79a27e446990e5a1ca2b829d5c8f905fa17c494ec6872881150e08e81230f4a2314038817105fa13844068e5509160cac9d482af012e4e9486b42fd901a12d417e854327220e9c62f93ab06ce1cfc2e5929d27e14e465f28a7508ee002c3648b068a87138c03c8593101a150c6dd86b10e121cb49c893a927630914274454380f6122c62f83270842388a17ec4b511f20bf45c6943916fe2d4c5a2913116d10bf6271859900f2164c40685431b761ac43969391275209143eb82fd03ce50422a1c48b27521cb43b68773025e0e22245c245071d05c603888c5023a1e9425a85430a82137c400880709ba1c049d8934d17ca29d49d1922d0d924f74475870902e2002c58341718a8214cc2a18123282e4fd4358876f0ba2508c0b88489090e122c00d80cb00fa0e3417c82d8a82f15042a18e250b8e4ece0e4876ea76323e4a1b93130ed94cfe994938ca60b2c346858b0aa37b2c4458386c91601092e5858429163d01c6462809b1c4a054c08e81230496137c03888030a32316e6e28c5b1a0b4f74a148bb50ed350cc5864153835a1da2038c8c502460474125807109be13840a985458a8a2c3457f8ab316222c1c9a08b0e8a8b002c9318f1a85572bc43898aec82a7026c26f84e10be21a1c8de414d93f250f2038c11d0246231412584df101a026c71284e10be2026445087a511f20caca0b807128a61cdc358814d027a054c0d2807d0126198432d87c90c5a29940059419276509ce2178afc80e3026c13985170f9201c2139c0991ab21514157815302124e94066424b8136389404c87a5096a4cfc1258803100e1464271807b0b320aac9d88273260a)) (q (ReplayFast.packedGroup 6 0x15de9ee8a4314fe2c4457f8b0b161e2c345728ce5107222ac47588ed0bc2175c220843f12650efe9ee87d9101a494c53a86af0aee0db49b889f900162b7485b83bf0cfe1cac32c84ed12cd0efe5f28a75274617e44768c0f077e3aca9b8c6af24a620e49ee89ff14fe2c2c5598acd0f0222ac47588ed03323acc633888d0b0e29f251ac093146a02541d394028bcf244c4d985e6a6cf03bc0f6535b87ca0cbc1e5503b844240ea2f3c5290a5616142f353438e4e23ca99cc6dd04e53f5e1f383e907823f5c7ab533595660e6c57251658f420a5a2bbd1650aee2b7c56e8acb1c0a2aba2bbc57715122b0a2bbc57711162ed45448ab0a667234c5bc8ac9164a2dfc18a9122a5c3109495ed3dd11d94a8e59386c916594a7659b84f716a915562aa882ca4bf23bc9948c0b27a5490628284b2a3b72df46d58b7e890f1db4243876ea1af0ed49704fd9803a007c00d92890cde277a20dc6df08353dee22292bc8e0f1b743184477842211ea13ec92912e60c6a091d3e50ce64e62090cc211081002646082970242048c35984b5118a232400493c70b3e1acc25a87a51002200c26c827d08ee4ce47bd427d895a196426c88030f4a167c359827d08de1a04383427d94ea09f49294fb390a6234214bc8c1052d3aee5a0922d169d0a5e14b81230d6612d43ec88c527a10a5e46082969a1f2c345858afd1a1e2b9214bc8c90012134c25687a5052e0484091859f0d6612d44628fb32546497c63a92411a0a4d3475d4fb38cc21964340810705593dee951925f18ea4902740cb3d0bc22c9a62dcc6716a118ae55c822315d511f663d87c109ee2cca14bc1230c5604842cf847d052e3ecc32c46aba7564d9a257c04b008e197a23ec1230dba1b9c35984b50fb20a5c46288c90012134499988d1266a214c41f93d327f50a5e26c929c83372b04597819b16c509f663386ae84f32cc433a8b4082eb173c450415595e21b24575414d852e2d9a097cf7b1dd61b645624123a53a048c25a87d9024223144608155029a134c2689343025d053625788c102aa1ac446288c90046441c25684b5029a05d4330865902a619f49b841758fb22024407936111ee4ec4993943904fa3a0497f414d82aa12bc46088c511921ac40119107095a12d43d284d909ae0534330810702a609e423e414d91ee4e94a1c93392722200c13e83d70299055601184af220e507425786b11182231446484ad096a05540ba809b0132228440788090fae09b48ed936125fe234c1eb8363270505d60b990d726e1055625788c1004a231446486b10046441c25684d909ae05d40aa809b013217c4450877325ae366c47c41558f4a055413c815b26ae23044018a75096a1f6423b93a3276e2f942fc86d10cd2403c63b93bd24a61abc83088e910723acc45688ab1f1a0af48e441758d62441c406817502a6316a0bac17526ae20343ec93dd0d56341447683b127ce092c7ec83868d57203468283ad284a300213cc1752815048646088c9253a048c25a87d9118a048413c93cd09a24d6c0978737003e1aac402870927c64fdc9cf925c8d57231435553cd896a1c243ec8809101e4ec697f9361279a47ec9fb42798242231438484b50e5a1cbc00f93b104f220149de9417284109e625a88c5101609e4a1053b18e5e1cb400f8121096a231497f93610fb24f7c40784b50e123bc4a104121918a1c2425684b50f4a136426b812123d6200ca0894230e6a1cdc00f93b12751508ea1c93a4a8231c24a08412189ae1e9446287090e5a1cbc00f93ed100650449de8121282f09141d58386a8234ef49a686aca7db23148f553e987362baa9f2cb270cee2cf29f1d2ff26c24f329efc709279b234c4778e351dd64fba9ded2531a9a1aba9d7cad303ea2ae29d5c8eb11de222c98553a991de4d9c6a69228a74b2d14983922d16a54e6633a8b2c97272e4c1cc839b15694e5e3378b16a6cf2c8467b8af6a6b71cd4396812ea68b2bdc2178b20a683172c2e787d6a67b0a84120801c85370a6c0f35043a7ca2b2274fcb7315922b8c8218b7c825f04bc74f531390f62dfa914d22915f14c2e58f842f15e94c267598c67107205bc456882710520af43c3891ca60f04745a2529d9192002294dc3fd1e3504b61b4812d06c50a5e3648b42825f2e0c14b877b025d43865b38d4316a13a7e5c18b73169a4c749c94bf988c22f2a150c2a100392996598866f169d05369858b83029a4c9c759812e8337066c5b74a29812a025c0498360944343bc58447c588724a6a376c8810f811a9621c930888a7042c5a042cba8262d5208ecb7f0d922da2085d3df16f10026460811d08a6002440086ed0dba18bc4018e9f0b3e1acc3d28123096a1f6408593a700162bfc5838b0f27f217846d387090e2628a4581410b90061acc94e86dd24661acc5fc8369059e0b2c352865b0cb21f243e28515060a2994510810b01212fe65fc88c51ded39962768c4697f32c445aa8b251e7e2daa229c0090d6604743d281230fb2114c376880d0c5e48cc36e824f056223dc870845b064a2fe41eb88d5162229bc5558b7916fe2dac59b88811b4e178438b8719116242cc732513196fe4fac61e50e1a26243845888b7916fe2c9497cc8811bbd44c643e88c50559114e74f859f0d661e9425a853309be201c89884530cb21c24395800b16164b9e6c98b0ea53b) (q (ReplayFast.packedGroup 6 0x220452484ed08fa23aa5ccc7d921de2a9c5138a6b16462da45cc8ae1073e50a489c8745198a4044768846122b12e663bc8b9898633aec0688c3125732ddc5b68b791682042c6da4c318fb230c450d8a9b14be2dc45b98b63163a4c7444088d1240a23b4475884f08624fea618c7d9290230c44649130986343bc5538a2714d62c8c5b49429198a30c275dc8f901a220244058ebb260a1c2499c948925724fd66c98b70a57318343a1824f0d1e4ae49efcd9316fd4ae68778aa7144e29ac5918ae1073e23ac449889522721d1480892b8a60b1b749fa8d949d771d0c06888090a3a1f64a4287090e563aec9ef94169d772ddc5b68b79163e3aec982541796e22dcc58e8b4d1102520a9efc779290251fc9ef9433186330c43bc88eb11de3f844408895154e2dfca2d9416a9132ddc5b68b7915ba2ecc58f54858e8623e406888090a3a1f64a448b7716da2de45a08b1f1b6a1acc3689485260b21245a08a1f14c62a7c5a785f90cd2308480888d3219e22ac459888908ba4c14477548991f2034440487d9119252245b88b73163a2c244408c7529061acca428b4ca913232447c80d1101252043bc87d918624f7c89890ef227211845538b0f1646368c4a38ddf18ea224c3599305290a51faa43c17902f60d92a42c67f0eda14e432c5483967e17e43348c21240a23ac4768431272552065a290ef168d51fe5a990ef16a951f62ff80d6a8f70a5c6ca54798d12471a69bcfab1a6e2f02a3bc4ed197151d62fc8aeaa8e707a45fe50f9803e43e2a38d24f088e124a30bc617117551be1d9820b050151b62629060a8d7245ca29546987b20e7c232546796060cbc56a5465960e0cbc56c546396521c4c59654618c0a22eaa2fc1691ac9516e42a879b0582234a2adc55b1599516605480a3151e13dc29552b987de4ae2a2bcd2d116a474295ccdf1086641ac0458169257151561a58624a3cf251c8f350a78da6429a695c6290c4203546954405880a39128d5c9171362013c8d5429d83fe0a7416c5453809e14b2a28c3b9289f072424b5441961631d458f4bf99da22fe2a1eca390d922792a1ccc9f0ea550de3a2939188624e42a19c89309f61eea2bac575248150ae4708acc86e70dcc45d5429a272404423093faa84b0294053846a88fb1c2423e932aa0d3006c83454238b561eeaa0ec7550bcb26bc2f25417a2724e42a08cff711da0b84175825e9d772d0426386d11d75502e38b87190ce61b24494904b11aa26bc0b385e50ead4fee38b8719174a2f2436783f311a94fde110889524254fce2c78798a7cb20d43cd53e38dbe16928a2c3f3228a235289cc853227248d29efc04300821efa8f4c30f23d14e4e59f8a5f1536286c33493050da24e4c9e9c58d11a111a61fb846897330a5c5cc4fb38d9a3eca9e8c069179226cc5d285e5279b327c3aa4d958d0a1c1a14bc7d9096a365414b53bf91862c329dec6731a8a1b24728908b247a23529c8d11122b14c2627680ef0cbd4c163938669174a2f2495dc6d322a223527ebc4c710a61e6273acddf161134162d9916e930b35fc4c28e191a7a311c2308c0b0582162c0b790f093c7230c53f44a58b6e190c25284fc904b0e9c1c34577865a22ea264c99b099111f633d8658877f03bc62f42af8cf218c2156c5050095034646088c9118a45943ec882501a2201c1df83b3041e480c3d8836706c621cc035883502fe165c15688c9118a4af48f58425055d0ab623e86311a0a19e4156447d8d1e39d47eb93f2877f1f640688807118223244628577104a0eb498488c1118a4f7495e842508fa2de45ba8add25762dda068d1651182232446283bf101a2e6441288c1119223141df87d92722203428e83a727ba4af48f584250332317c1c380ef04324c1421d932501a22de45ba883913c5034686c843b03322f143de87c114ce288c5be8b43116a22dc3c187850612427c4f1884f01a149d694b8388a40701ec93a4d0f95fe19d4580447d870e08644628d0b08fa3e145a8482591822324462916524064f74412820f0f62343c999d26126d650fa412c7d91192230446293dd277a209457e8b25163e2c8441c878127ba4ccc41383c12579209646088c9118a1a3c9ee93bd12864af46ef93eb104a2aca9decb0f1bbe2c8a901c8c1119223143ec93bd100e15dc9849203106a4f746ef8acf22862c92901c80722ca1ec4901826d25c20e1a9dec8c1119223141df53b79602377c58a4d339a662b329d8caf915623da457353ab961e2ed457c4d0f9cb2343a9d2cac515ee36245ba517b8da61b44671512d841e31e43d849e3a13e436446988d1115647941f485870e8e45ec4d789b11252278c5e448259616220453f9305161a08843c08839188e319c412830923ca128c2c089a70ab91e8e3d1886122594e7e072836aa7331e0c3dd5391a7ba4efc7eb9346a7074f041cd8ac710722b127ebd3dd23d64af45da8af7147e27ec53d8af915ea4f043c08eb323ca3f5a9a3cb0b15662c349a38ae49ceb290c53f8b1115fe2c2c5878ae5160222046a288ab11da23ac90085d70882376c4994423a286108c5ff4ddb8cde13dc6ed8e74a6134f7434789ff148629fc5888aff16162c3c5868ce5107223ac45588ed0bc217742eb819926120b9c49945778d1e15dc9ee93f328a20bf65da82fd15ed4dc6568839515d1259e569839515d5) (ReplayFast.packedGroup 6 0xa1c179824ca9b30d8c10890d6a9af063c72d5301a3de4c0446849df8036007c00e89dea9ab0c941068bd6a9a71a2c0df8770a9a3137403e54cf8b7616b445740af81aa02baa66c84d03ee2fea068c02f01a1247e448891ea23b427c88e4ddb8fd2376a23fc05308fd4b4e3a18006a41710349055265876e4b4a890c5fb24c931be2038c6ea1173cb484543c78b760f1a542d0211509433e3369120a08f02a4867447f8d1211fa7e3c0a7208d2a360218a8c9cc7408473141d9808a0762333c6671f8d29368108a4ca80f0e9ca0351598fb64562a44c9ff291109f6053827ca6af144c9ab537b834a4dea1b0c01f06c1532e3ee84609f4719947d142258f0a089288cc01f22314fde3f093f6946b025c51a538f8c1a4e3a446c7811119499e1d59266a5d31fb49744de98d6a37a2536c24514d928363438a0ca8df0c94a375415865e5052a64c6791a4d08be340822e9eff0e847bf4bbd848a2ef2778c44b1de134162bf8d04a98f0e9c3b5516f8afe45ba035c2d700d52f5e1dc8bd68d9703543658902a98b0294053846ca987217c3d54225910a08943de51b3910a46cc3de54c191062e92a5fc7131b9d52f605b942e9f7f13b47df54bb8b2e21c2a5cc4c515fd52dea59820f05160a1c191824ca96b083ca1f49638c0a258aa59c209225d52c69ee8ddea95f07a41b54d9596d62d8c6ca8b64a903520459f54ad91722f6e5ed8364a957002c58554a99d2a04c2a53cadb106e2b7aa52c88116fd528e4408b70a943168c43a41d98096025c0ec532f803a4cbaa4fc5bd0b2217c296ec01b25b928865108b0ea8e751cc1b1549d83c201227e7cfcf1575526e68f8abaa80f4a5ca035405a80a2c02a4cc88b1685525e3348b4485b3083416c42e581aa0b92a4ac2110f61524e107887ca9232c841cc8af6a91f2c546ad8b16a21742240558d0322154fce2c593f2a91b2c8c1ec8ae0a68f4d1c5858b0f10f22c32a45c3b322593bd63c08ef4a91329fc8b3548594362a6c5b88b09163a109c5795483834206ac09c547ba796234446a8dc710920f7c59151198036007488c89cea8b303d470053c987664f22a14d35517462be2a0bc3250919502e58791ef16454fb65888b4716aa357457d53d18d922d029ded08907ca442a9c9cb470cd22d52982ca9f28b22a1a96ec01d003e273a95ac14d16f9484e58e91ef161148161dc8494992f0f9464b51c98202011a063c8c1018d4566442921305be22b2833c8851146419c5d242e581a60b927d4c8b91d313aee8eb8ad4859f0b4c1678280941b039c7c9447d963e0e7c56e41c58d160edc07281c51dc107662f9854a81a3234c1a38a0c818f034406381d916e22db4440847d130b4c7c475447d81a207645b88b6d1102031c23e8809101623ac4768709084a3aec33d89849d772dcc5b18b3f1a8a0a5e4628eae83b303443ec88090a3a031c0ec82971d7643bc7d493ec9d772de49958d9291e33aec4784bf98d6651e214bcaa7144e29ac5bf8b7716d24c9c5a987790cda44e4728945b286611849e8422986961e720ecc0d11016202423e80c703b20a5c11492b521de4722114c6830a3a1c247058bf914de2aac5bc8b6b15c62bec3bc88810e2e1c641968437045237646088a49094a22ea5fcd0ef16ca2b7457a87170e3236d436686cf21ee4804420429796d22b845bb8b7f0fb24fb45358a27154e1c5c38c913921ee2fe20ecc3b303b20a5c8ac9205256b364c5bc52058cf621246da86b30c6a18c446980eb09b60f5c8ffce4500f9456614b8d9325710a5e5bf8b6908b62ddc3bc8a6b144e2a9c19f9139052e4ef49658b449f532de45b288490e2e1c646da87470d9a1b3c45988ab11a60b8c15e884083b3116c61881d9257136568778b6883b31a0c3848e0b0a3a076444090ef22b107663ec8b7716d211840ec4c31a59651e496e8f1a83b32ddc3bc8b7f14d6289c55387d922720a5c965948128b6502a063c0d103b22dc45b6888111d60764068880b101211f48ff8b6d16e230c45b98881169a1f641dc868b00a6072409d8139018e2a6c50d87430d1e36543068fa9118a2dba6cacadb22e21c9438480ed27261b8c7c6876f0ba622c2618c1d901a2202c404847d23fe2db45b88881240a1a144648c311b2a3e4c9ce935d09a2038c4e7520596e22dcc5a6872511922c24859909f272547fe33f872b16da2dc444088ed084a26164c286590a0a0eb475a8db914512616464939c83b307644c291c996ee23144a151bf80a247fa4c2cb7916ee212450f8a63153e1f6446888d3130a05bc45688ab11da0af47c685872391261646293dc83b326140ec93de9d77109410c80ef06ee005c57d41d981a2202475d81d89d2708cc95a41d9a90226145bf8881155629bc515877901a22024405824f1492392c27685b71d2607624dec069137a1b5a0ecd47f0bf21c9c27c920511da22ec17581d9237d48168d78baaa2b32bec5da88c916213aee3bc947a9863136c6ca4985a7da43bc5138aa70fb226144628b7a854b0a940f3447d81a220243ec8ebb186211f45b88b6d163a2204475888116c62dcc52f8a9b14364814476843121564fea5ccc6cd11a111f63ec847d16ee2de458f8b651732212480888d111d6321c47786cd0d9e2224219884097332d945bc8a1f14c62a7c424901111a21d1c36688ab11124fea23ecb9916fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcad6836b07ae103cad755b1a926201ca5b55afa9023654894806cab5b0ee4077868b02321a24341820f0ed656a2ad5c3b90ed556a6a3f948120163652ad3cd2f0d6a2d82ad2d5a3051212341c2824cab47027404c83230512023c24655a18772014c77085510a9e070c2cc959fa4c64b4403e559b849a027404c959aab3b011c0888201046a0a1aacdc51b00460442accc0fd037a3a2aacbc50725c9565672f823d15490d1e6bf81ef113a1dec70c8d3d27e60d1c1fb88bb1242181c8354fbf90021ea271dc6691c7637bc3a784b51f7d564e32d81051ab925de0e782df057608b44bb8316ab234c7c6a6558f8ef615daac6c3b32455562e33b8b34ab0b2dec57c8b71168a2d4cac28ae0ab1345441ab545988825162ac3c8032a6d560658b8669162954fe7ef939caa1b0b4416b8492a65f007c99754299006441240dc971052505760c3815d1035278600f801b003a2782721d1e51c8622aa8b4c84f22d14f5e8238e14a7972d0c3348b50843f0c5410f881b08d54e0e19881fb06b948160de92049eef3ddc06b51a5968e2d146da8b3ea2f72c7c59891a5158545ae40787cc8ce32ddc3388b6ca23b4c749e54d75961e2c2458891bd1b69357600d950c9a27427c8bd911c8e2b079412345a997ae078412644fb970616a4a1a85f91aea13ec57c9429023a2a9c5b48b7b14d6289c38a958711a2188441a9581270513ee5c18d751aba13ec60c8d1316e935766ae8b669aeb45ac5bc47159aea2dea27dc6c90bf24d849eb8903183254fc46c84fb15ee2dbc0b5871522b2227c26382c129ed561e19a8d5b0f0e1e2446a88d121521c541f38845007145e6576839515a93d4e57c839515c135d636485f90c4600b460c8d7511a245e412d8af9065a2f4406a8845108e356c49087871ea556163bd957e807324846718909007203cc873558382960f42ac0c4b5041e1eb22d4cb3d0b522d1aa14ce2728510b2624d862485530b241544711841e4c6a27dc4fb0e2135765b287811ab931de86c8c77115a22ac8aa8e46aaff0cb46ad51a383d2468aabec23d1e79345e0818d16a2f3010c01f917914a555ee41e8311115900e64948bc101e600e2388c7111e9935765a58b071aba2bc2abcc043007e07b45295573aae62c3255bc7f90ff62adaaadd0272ab62dc2813c7fb204d55dea988b710fe62cd25d6cb3d175a2d8aabacb010ce62c1aa1acb01160e2c44a1a8b0caa631fb4a98557395fe40cc58453ed8a0a46e2689c5f91a262c1c5b3915b15e145ae5be878127d925661cc8b1c923b2d943f18b688e2b1c548b545a996862d045458a0b168a2e4441c887918ce1d9477a88ad11564e6436686cf057a16a448e41f992b207e2963ccab258d55c6a128e4717920f6c232556f87b62f22037c31500dd403e01f8e1e8b571b242fc8e511e9a35cc807874f0ea216acab75429a8522c3aab7c18913ad55b6a9d8b312ad71fcc5b6556996862cfc69e8b46aacf2d9c5b18ad922c62afaab2cb3518ba2dc2740ce811689558eaa08b310ff22ddaab0cb2920662d32aafc493024e123aaaec053140940a653b902914e5556e3fa8ac6aab32b244248ac6aaaf2dcc65d8b78a4b3201c92c5555841a0a0a747c3b91d1d554e10487b097e307ac5f8916eaaa312c4777554f8b1616143a7554d96fa1dec5b9554b8a0e12caaa4cae10fda2b6aaa3cadf15c23acc5715545849e0eeaaa1c92921591d9e3438766aa831f8c3f48b34aa7f2dd470c8b6caa7b081c3d5553b8fba1fa4597553981d20daaa9bc3b7245554d65b98ae322562b22a99c5c51c4a1ea4a7294feaa631fe4597521396fe1fb45b94beb96fe2b246b68b2480131e8400449cba6c2272c9bb8e3517d6484a4e5cb7f16fa272c5b94df39be62c1a2b7c56f003d54be1ff8321091937060de8dc0aa5b1fcc3fa8ab6aa570fbc1ab552984763cf2a93c17d0c6943a644d90e88a2f145c2e455258b8a12c42e45523906a1ea49b04c9b961e326c57c55218b3617caa8fcb25085e2beaa8ecaed28ea192aa8dc5cb0b9e1f32a8cc8d5109244f217bc2f705e61f3aa84d5091689545e59a887b1665545628884b2aa2717240478be90f9d544643d89caaa1f012402587d28adf14442b7550d803e0074a78550b95b60cb457943018fa61f3418088a0aa1321ec5a14aa1967e2d3498f8f4c8b931f4c55087cc8b8b17242e287ccaa0f1f3c2e687d2aa0b1e04413550382261dbaa80cb0916162c3c8778b10a8e30c84a3854ffa9f61ea42cb807ca8eb51d4576547fa8fe2d3a978d2f1163d53f664f8466a9f71ebc16a87a8a9f34c5c57a43839cc20e0a779cadd15c63bcc56d54f79446299c5518bcaa9eb286c52f8a9b179553ce2d18872a9e3012c0238660a9df08e414447df96f22dcc3bc87dea9db043c6d847df8fbe2ff2a75c5510a9e16642f946118c220d5aa53d4a715c1357e5798af7106e2be261fc20d0f5519960838c3e89d716842754453a902365433284531abd53a6a518d42a9cf0ce44845481a9022d02a72c07900ee21ca8aed13522ba0d9410880e500f9468e3d880090f551f963f291a297eb2fd427f430d88560c34235539989f24e62a71c91519c600ac0f88266a9c303cc4af54df89da15221c9c42f07261d12a6ec49705ea1242a3fd47f16994c5e98b8afaa5e34bc458e4d138d92344c6a054db8516) (ReplayFast.packedGroup 6 0x4442de81bd083a12bc025850709622ab400f82b90366033ca5b82ac955b031c8838cad221112be32f8505095d16f608880cb19422ab408880530772032c09b80dd1d1e39b42de80c717c20c9403e85e90aca154c2cf910697c32ab40658053077204dc06380dd1cda0a245eb81e10092082c28192e500f92ab67368053100a142c2a885e900fa1746105832517ad16f607e80cb1d1e06cc02983b9026e03a4067805f08f254dc156cb83055911e65c18807055b2ab4ad684592b4e2ce459d86491bdd044607e80cb00a60ee409b80e9019e017c0888f0b0b9617044038805018e152c25a82ac88b3569c3a88d2f168d0ab6a408d950ce618942fd8b6116b62d648778b5e8223032c74781bd00a60ee409b80dd00be1cfc20e82ad00a6032c74781bd00be044220ec2011d260072088c65d0e7d03f607e88c10221054e223959a8223032c7478053077204dc06e95a10a6a06f4281801f0572141402f959c81fb014c1dc80cb026e037473695a10a6a103c02f80fd00fa082c98d40fd899e152c65584b28197054c080841d2b42011c28291b9019603f408880c702a639b420e81012b42011c282840f020a041c02984591b621cf419188f528a1116604e85c1049a152ca3784cf00f910766a0841d02a6041408080cb1cda041c1dc805308b20c8c17f828128de080403e8047099e15ac9204459918e116220ecd410196044407e8153100e30c40828101018e1f641dc805310da16f40238479040212d49b79369083a3a4c6d88e270e02174439893c71a5e2f822dec0cb1cda054c0838c3101fa0444063880700a6009428285bd0a96133c931807d041651bc9ed824c9cdb0ee40728d9183863b822ded36f096616442de85789a83054c082810101960ee40298d4108f214142a592e301960ee46c88ee10386567a6c8c3b901ca044c08c4479808e08047498db10a12152c2f484789a83054c0828107020203f41dc80531a82044c0e18d911b62567c267804704023a4a6c8c09d1b220094267824d28de01f26c8c04704020d9a6a0c153186204444039369096a03f408280c701960ee40298ee1019e039408c84cf27e207341008e931b6252046a088f71b2a124433983fd0c4a35d445a85fb0bfa2d8452b8a9314262d7c69b90ac9a831cc4ad2415381fa0444063880701960ee40298153020635046c880cf01ca044c73695a92b7e56cc25a948128fe19a4add55bf8bda17bc6d8844b023156ce02983b9019604440a98d411b2203940898e6d100e03f4077854b09da56f2736c40f2b4248749f8820b04ee01f424684cf252e140c73655a99b22033c6a080fd0222031c40380ef2b893a0e281854a9b23054c6a080fd0222031c40380cb01de0ee40298ee1298e06cc0e48aad955a2d1c59f95a9168935060658d4082a7032c0a98d4181d218dca3c859f2791054e07e8111018e201c06580ef0772014c0a991cf036607240898b830ed656b4adf8aad970656b4ad995b5155a2d544248a98955b07b46e484ed16c234bc6a08e830ead054e088880701fa032c07783b900a6026c0d581bd1dc2033c072811900f62ab427685390a3612c40a98d91143256f6a4081ed28fd36466c88b830d66031cad786229b232e0c59c8b3d018e56f20a9c1ab035a03bc3b781531b22103c246827726352ab60d58119019e2ab49f884cf25c6152aae2cb832b892ab60d58119035a201c07780252b4256945c18aad0a9632ac2cd81532b8b56b4ad395bf967256f66e48b3aab4f56bcad38622955b56845c1802501de10743758153155a080498d55bb8c4a56be2fd85f9169156b65b48b6b16c656a66978db4ab4b17bc2a586eb0edd568610094db881e4c6a6c8cb8311ee1244556c3d72b5d044607e80cb0772014c088809b020a040c0de94b71b22536c0128aaca9b7044406583b9037a3b849f8805301fa0394ad2854f0962026c08291090206536c105807d0b36054c2f78d91296e03bcad4959d9186566e788831f917e1ab2088c0fd019603bc1dc805302223b84ad095b10392070c18f8db10a12140c2df959d0aa6008407f876b29b6082c03e84db2b510c7e06595a101fa0ee4029832317ae0a2410082392b360404282865729e1044607e80cb0772014c07480dd01ca044c18f93f12b4a153c28185051b620444a77c32329dd0c7e012820129660c7c00e959d0a122aa2ad2d3f1099e498c03e83252b4903f606583b900a62014ae080fd1b62142cad0855101ba170c65a8cb3022103f640283b900a64b7c06580fd035606f40498ee10a0e03942a8854f0b320466931941700f9032e1dc80532b5a201496f80cb013656f4adf92628197014c1dc95ad100a570408c811f0d1636c428580cb24c65714add836aab8b498c3b595c391ee125a065d5ad100a014c06595b8ab8308ec1918288ab7f03f4acb8092ab7b0464ad688050772014c96f811f06d6568c6d880fd0356024c24685072b7709a43e955b98a1656de2f4854c81970464ad686a7100a0ee402992df023e1a0c344868b099e167c023959901fe032c3b58365083a201433183d707fa56dc144823b08b223dc24a55b781de0c8cad78db12a361ac2353c6a709ba378aadacb5f16d237245a955b396b22d8c6e48b4c9c771ad43858e3aab5f56bc5aa8b6b1b922d82ad7cd2f11a956b602983b9023256c434186890d16)) (q (ReplayFast.packedGroup 6 0x39b63f6932e9cd7180c82f4e67803e007400d88ef19221c24a78928893b31fcc00e801f003639b473589b9132600ec7648e670d9a1b3c5d2808b1792276442a88d305820af45fd8d351afe225a736c889265d39ae643932e9ccf36d49974e55918a271a0e7c7f30e86006c00e801f1372264c01d8a39287a1314a2b8d4511aa188431482c507ae22e42fe85ff019e05ac0428ce303d20d4c5e09089039e0dac1c883a90766432c89b80aa9bd70e3c5194dd19ee239448254d418cfe143432f4d2f81e62f7c3e087bf110a3f22692c687189127a652289e9050133d63778ea09973195c0d685c8995b546c2e481ad0cb932861eb91a6989749ec2464be196c20d846da4819a2da1f4a156d1e30a2608f440195072afa43f4a878e5521d653b2136c5fb234e234431082c502d61634671891100d224ec4cd89d510322f8406b834904da0ab445d4be1801e02e43c784ca903317ec310858d098a12dc42b826d01ae02e405b88bb10324482136c6210b1a2f441368bc097af003c05b91211fde16cc2af4b979bd62bd2556c71d1b252aa603b8702851f0a3c1e54aa187ba55ba0aac15515f528f65a585f9167917465a68abb16523f6c2e849e595ce466c57d453f8a7e56bc59c48f19df2506246bcdc30fef1894353cb37098a2dca2e8c4c50fee1e622decaef085e2c6229fd5af1ced14ee59286bf162913d611184f511061f02298c17b033a072a281c8d111aa160c0b0923c89f72c3c5848a49161512be72c941911d911e64258e6688e7084403e445989e213d45d4445396d2364c5b243619a5e2d845b586b5168d0c7e1968bf2855b449c3c3885684db43cc1988dd310ad054e48989a30bf235c43258e1f001e13fa096d4d529a1044665a91e3089a2fa207ec50709a61532065c07d18e239aa036c0fd0d12054c2de812d00fa032c036805307722014ae0868b04da0374acc801b0d4e3a2c088850b2b724b1c0f485a1055a0a2418f83d707fa04fc229883306c1114e18f83d700a601b440283b92b8209b406e9599003604440f486a702a622641b0d37726410c7e1dc826d01ba0d92156c48306c909b62de812d00fa01b41dc8053100a4b7cae080fd0d061a2c1368805099e025c156426d8b7a04b403e806d0772014c40292df2b8203f4341868b2b7209b4156c9e5012628f48fc923684db16f4096807d00a601b4402959682a716f4096807d00da0ee4029880525be03f41b095ab01ba14d428384cf0a9904b603688050ba101b607e86830d16032c03682ad07721dac063840f077204a409683230572054c246412d8252103c1dc826d025a0d8c0638f1104ee1234224831e825b04a420783b9025a09dc4f7848c84db48741368c4a855b01b420785bd01fa1a0c34580cb0772014c2298325064601f4ad580dd2b4214d4156812d04d21164226838c88b32304ace445380da0ee43b585bd17ae082c03e82010772014c144806d081e03f406e8129293a568c23c82ac86c3103c345853f0a6e32ac1b284b301ba14d2036c06d019e0ee406580fd0cc61a2c344868300a656c474581b306c204440f48b8508a62de45b98b4716d61de43ce932b0c3e1d42229c053077201b406795b101fa1a2c0658e8b03661a243418663290251fc6ca86c911a24ae4a74875110924c9a1b0c0c72b5a0d845a38b5516c21ad469243619a5e3c443a842ad899e007c28195b68223032c1dc8e8b06d6120c5eb406d877216a408880fd0d121a0c3458663290251fc6ca85f908a6188c98386c90e922dcca52806d11e2392a088c0fd0d061a2434586630772014c08884ed055a56c4a40947f1b2a17e43118f4d0d924caa156c0fd022214c429d84ed0d061a243458663077203740948459172e11cc100835f0096140c00f82ad0d1e23dca3f8491089211341b0447984d212bc12644738d061a2434586630772014c1438219170a51fc2298cb9154104460888471900e54da088c0fd08e604a42de84fb0222027434186890d16198c029847108f210745eb835f11ee235a239c5bd09f6044404e80fd0d061a24345866301960ee402995b11d1611c423c841d18be11cc1b245bd81960ee407281c31d1513ee1dc84fb0b53201c91544fb8196014c1dc81bd0262026407e86830d121a2c331847108f22f5c20e835f095f11346e0447988e20c1c5c2948128fe36542fc84530c4a12d4311854d260e1b242e994a5116110761dc80530b520a22088c0fd0d061a24345866301960ee4029811101ba006cad882b9083a11c606382ac883b0ab434788c928fe0d8646284fa8223014c1dc8111083a031c22c808d19ea0d8222cc0cb00a60ee409883232b460d7c5eb441d81fa1a0c344868b0cc6107440382ac883b014c1dc80fd0d061a24345866301960ab410794b717ae0ae490e84712805044602983b9083a03f434186890d16198c09495b12b3e0444156d5ad08b2569c6e841118d161a0c39f868900a6031c9638a29099e441c2cd854c81fb032c1dc8053026e017c74780cf01d203740d981bd01fa04442de841d095e0ab45548479018e53aa554c2ad0b7a032c74781bd00a60ee409b80e9100a561cae0801f155111e623c94ea855b032c02983b9026e03740888e8f037a16f420e84af01fa06cc07480cf1cda017c025850709622ab423c80cb1d1e014c1dc813701ba017c73680e901fa) (ReplayFast.packedGroup 6 0xd641aa816b058a25ba025c01b003e007401d80ad00964ff2048c0ab10ee0242055c7b711d900ee00f801d003636c4046803b14661e5405541cfaa9e1882055c01f0036007460589e101564a246428e54815723bc3848d5c8077011483481cf01560e8c3f5801d003e006c4dc803b044610bc1bf9137116e0ce467b8a9511da1efc3248197112a3c8a0e7c01d003e006c0e789f1230a011483487eb0036007c00e81cf13e214d48448db1011a512c51988bf13c21e046238f2b0f2a222c47986430fa1073e0229069003e007400d81cf13922854a2594071465073e51481cf1b9e417a0e7c1cf003a007c00d8a251472076402290690fd626e44c9803b11d20664840898d17720e6c11189df1b12276454a88b70f06244c1be8909138a02d46e186230d921ca25dcc01f003a006c6d8808d1771263600e801f003636c40468dea839f007400f801b008a41a43f5845b137200ec6d8808d039e28541de8a2917a623ac0cc898d1bd710fc5dc498d931a37642218d2f84462a525e9c01d003e006c0e78a15145226e401d8db1011a224c44a8dd908822ee67bd8a32942b42240229069003e007400d8a14839f116c00e801f003626e401d8bb911da23bc64c88950e12376439381ce9773011483487eb003e007400d89b90076109451a90cb044610fc2208a951bb128a6605905e944b007c00e801b144a28a4196833521124a6c4e44a299452289254accc5112616dc3e04a29808a41a43f58e0513c2007c00d801d17aa10e47194037916e0cc4199890913da00dc6ec4a25803e006c00e8a33008a41a46d8808d280e42247bd8a15951227224efc8b9116a1fac6c488e917a92766111839b0fd61ef445b837d06f206543c187c12102376c0798a511782435481d431f8ef60c7a4e7c6a10b062342022c0450156007c00e801b1b6202343db8762938f180438e857d0c96128c2af4763803a007c00d88ed0ec6009a3e8c709039d1ede212842f1bd50a161638284839f357494440458fa243e400d801f003a1edc29a8bd3144a432c1d9804500da277c0e789c9176a10e450a887713b2318c4f092dd138e0244a459165296d073e3db806d13be006c00f801d0a6a2f4c3e890f903b230ec94d81cf139d28565da88771116024405647b7803e007400d90890f6e0e545128a328f6f42243e890f9144a432c196801b003a007c50a89c7119245d43db8439139128963e890f9003e007400d9449084a399a3dbc37906f6007c00e801b137200ec4768c91193221dc7f58091018202b43db88ba942b1f4487c81d908b6007c00e801b00761c3463188eb084a0bbca2490cb065a45d46e689c9142a1c3435c8ed1140b12ec4eb87508fa31f4494486810fa24a2400f801d0036289238dc71b0fc6180463484f71bae1c7c69747d1803e007400d87d113e22814056802722be364a502c01d003e006c3e889f11d1a40f23e8ce770a3a1d0c00e801f0036012c04688cd140a28a440287d110ee23ac3938725003e007400d89cf137200ec7368027223236d445588ad0b0e01447c68bb8940b39dc54a8807003a007c00d804b011a27845028307004e228443d87d1250e1f8c0564a959d4202b44628a950e3a364c9974ea19cee201c00e801f0036012c04687d29cef1d0c00e801f0036012c04689df1cee3a344e388c117a63a8439387252552116c1278db1003e007400d911911a63ba45198caf00524ef2774d11911a6007c00e801b139e009c6da816f0fe626e401d9201174a24a44da89731dd21b5403385dd20553ba688c88d3003e007400d89cf03b2009c6da816f0bf2474400f801d0036273c3f989b9132600ec01391192402234c84c8fe29d43006c00e801f009623ac43b93fc9d1b1c7430081d9003a007c00d804b1372264c01d808d18423214475911f084a065443b82ef28921f445d290cb10063dac4e74e7793be07640568e771c922a5273bc9df015a13dc3f48c47118a2782502c01f003a006c022808d07720a22385c5ef1dd119ee975863083b3007400d801f0cc62894385801d0036007c013867b0cc6012c0228db125123f64746866914723a8484481d91cee07248348139140a0ebc06780e721963f24196854f0a960d642f781e903ea01f496e88011fa602b49a789e09d43007c00e801b28f203a435986f10c6e2f4c26f8db5139d076675090cb01564a2400e801f003619a451c8e8d1fb21c2c0138663065a07644e790ad21a22ecc5e950ad819e0d5ca95918c9d4302ac944801d003e006c3348a391fb2009c3318ea107620eac834908903b2273c0fa91632216417e46389e083b3007c00e801b03b240fc8c78bd29f9312d426f91d5139d3a86944801d003e006c3348a390e16198c0228db1011a04e409b838d036603a4212908908ce4ab48c6470b8cc6007400f801b009601146d883910e1602ac1cf90890cba04dc94480e9277539de331801f003a006c0228db100be3a32385c3910cc6007400f801b009601146d881390cba0724746467b8cf602b43f1932e8cf7006c046801d003e012c3ec87d28427198c31841d989be012c0498097012a01140ec90b70d0a430c54a854f251220040568aad004d076604b8093012a137c33d928921f2076403c807b10d2032c83887b1100e031c1098a950a6a230c385944283b3137c34481d88cf7413c33d86f903b1))) (q (q (ReplayFast.packedGroup 6 0x3a49105241968a2d7c5bf8b690d722a9c5358a2704da569a47ed295089a1f4c1e8838525091c3e206848c85bb26544cd896912522f0403482dd0e1e182447e523981d2446a80ad01516c948de0db8754a46710bc567456f8ade024a911c5130f9910660bf82d306be106290ecc0f15bd47fe44482bea3ab026c0e087332449466e9788b24a31f2144891518d96c62d9c41b8b68a2332b8488c8adaa30b4a943b8516d83ae34428b2c237182d457e37a8a10a2432af42fd8ab8a04b2c642148b04819b03340494109a04a2b6a023c109008d4466568903315a526ae2d9829312e226ac04587231a0929b66df81071b3629b2885c8c3159144265578f1907223c5c56389f9156644247c28abb1192231c55e8eed15890b1e246910b00ee0b1c1ea88c91b3649ac07f8156a21749b41c35109888a27e4559510786a2189287ec1c90d161dda87ccac715664734562448b966a2ccc2458e70903320643e650eb876e4e7a86ac40f219723d447350c38e262b5283cc0e520f13a0674088aaa16f03941d58364a15b3bb459c509995d62ce4848c42f190942262398362a103124424b82f5064d41a62e581ad0035417e1d49594a07b0ea4552928ca0570ec49584fd9804a3dca7e9c025004252743e387aa834337541ac801906ba0ccc1f69114833f06840cf838e9f931f6c441942311553e663bc877f045912f648284bd179139a644c8e689ef70c543f8825e88af026c04e845684eb09d459e4f3b966a2cdc59790ef16613c062128e5e9df3548488440e181c2024a73bc7192a85399e9ef8b789c5f225421d88ec9b832bc46e68b0689cf1e0c7cc430589be4962142c1ff050a139a120c01b0482495444d83049b63090478087ce9973144c656c6590e622f8e32e8cb90cb12ea68a0927e8b8f067c3b745798b8e15e23fbc7ab0f520844270807c8b9b03ac379863482eb3c040ba88a10b9a19622e4c59d10e1165e656865889d70b5410a43d1aa361722138c803245504067338b5880930124931859d0b2e01ac6c4806d1cda3a8471584eb106a23140804269a042286a080c3fd24c615ec1eb806d067e093c134802d02022f8cabb88d3155629bc5bf8b3716e62d843538b1118ba3f8c2fd93ff116e1df43bf9401056a0aec1e583d1115a22cc0a2814705de175c5d44101819e01b4138866302464ed40e4876f24de2ce40d692930cae040439884b327f909a61eb8be300da09a4138c06d0cea234c59b426984d22f8c2fd88d316c109a646987f680930ecc79d80dd00924374049404980923cec0678d8900da39b47508e2b076620d42898511012a424416a88752942167441781e9118e2314134827b04e2198c5c681c900be1dbc52cc1ad239d09a60f490e90f9e006c13582691b82520c331827084eb3a043a742718a7e3be47bd86251b8638ba024cf3b01ba36240368e6d1d4238ac275827111321f5c11b8e79009109c679d80dd019e36240368e6d1d4238ac27583b3106a20bc3e687d7047608dc1388275009239dc00d948314b2109422481bd0cc6125c47b86810a7e1fdc6d88f7b9516293c5058b45167636645804db18a7e1fdc3128db10d7e38be7178b588fef1fdc5a34f6b9132226c00d4f3b87660d92791c44900353be659b8b73168e484c7f14ee98e3a2d52750c07900ee103407292ed10e939b645f88db1cd939de11d82711b82006a736c3b3081e39b411e8caf251a531ca1f8113154a09de13b84968dff01f437f832528a139b673688030766103c3b5836301ba0b541008277012621c4a5d94510b42230c46084b3255e3c443564e6da9b6103c1d988c31cda39dc247832304d23a363e79507114139de0d08d8d2a2539b624b849104d244343e74e678fda2d7a72ac77b2a7d38ce5ac8b5d09de2d7a6c4c0e91b11025694b928c8127024c04a4e218c02193a04bc3b31e0e498c8ff4095812e025400d4deb94a62a3c5078b5516062d4c6cc8b489b63234491c8b549b130ecc1b293c900d6168431c4d8583921a2c7474d5d8f16198265fc71d16c1300e849934317492fa61118e3897a723d4508849097731fd45d289131792276c4299139112e234451cc5871c29115622a8b3e946b0b1c1934a3396ee2be47108ac6944b2c0c19a8aec925f18c431a84db01d601f22eccb23125e2c4c5128afd118e230c4648b21164a2c6441c8c671cf628cc359853b16362c7434285d894672c9441c8c671cf61acc29d8b1b14531a1481f492f96461fe45738a83148e280c5128afd118e230c4648b211fba4ea45928b191072313c45687210e46480446888d3057a24ba512cef916462a0c5238a031ce22c8445f88c5164a366458c4a158d02196a4f8cdcd0c8a3dd24f0cc611ee9277e0f08246939303a44dcc68721a1264e6428371223d2636919947892df471c965859f24451f560f7800d00320d540b58f3a8593241480982c88347014c70581071b0a068c60147d1aafa0ab411e91e317d206ac1c547b7807e01044af8a3e8f2b23ac17788ee8ec719b43a840ad900e32fa048cedd15d902362d08630808b3c2ca75403b95ee40cc579401f965e20dc599401d8faa2cfa00dc01b011a007400f8db1007602b404880448a6b211c1fa88d283b31b44025c84511a101160258045118e2282022c04520d2007c00e801b13921d8c2128a890872422451a8a328157) (ReplayFast.packedGroup 6 0xec4accc1071a29565e5b1883f16cd4a5e26d8636a4231c9c908444d8896113400d42a9a52e14620f2c3fd18de0e9c2228cb7070e56241ea82f903ca0aa466e5589ab1206940105589865606940ab4d398cf2145432c4b8f8e9e1d442c48d38895318044e38b8f001e12a2ab7cce308f207dc3cf5189998a224c8c45543954a0e1aa9ec805018d51ae033858f0b0e12f436c946aa8a713143f98675116a1e7462e81f503ee07bc7d5891519c61624a29550f9006031aa78c6811739536e3378b02a9a30e541969174985b224c61652198e464862a66c39915fa0db41ca933500da2b32899c7932265445e481862117a2445aa5dc051116552de0ca88eea93b1c2470654738ef651ca693c50d1a4d1ee645b87b906f951c60f7936921e551be0e483af092951669f98f14a89f0354ac454498cd22c0a721d02f1c851fbe2dd87eea887178469f88b323ca1fbe171892883e71fbc42681f31fc550f66df90bd04721e2aa1dc77b1775508e39981051a8150663008f48a80f22b445787f900a14f4e36893d32459500e88881d919c64e448be88ec979744e4a658bcaa7fb21341f581f721fe2eea726c4331c994f7e44493db886223b29e4ce89161d4f1e384865709d14ef638c8c9f0ea14eee401811123f509b61368dc2a75b0ec49cfc68303454dbe19980d306b14da645a88b90c2d4d3e4b2822c897b40643cd879903de12f29a1caf30fda2be2997c4d32a9510d66c49104851f0cd448489051bb210d414753218a1a19fc656531b8422137486b5301a1a21bc40738c4918e24b965d4953d01bd20c610182370f5620c40f352e3875a565296fc6871ce718d462480de8ebf0ec4aca45bf8be216fc739457989da3a42070c6790a2631247b086590dde15e2064c6791e8e1cc4399801b0ebe18c431a84e101c20324927807d05320f523afc6ef22821d743af94709e8f19e432c865b0a2a0cac9f88f470c6a006c37791410532493c1ea439796d617845bf421f872e087a1e3cfd1078d1c6e337871aa55b23349564fc98c1a569a66cc7791f91236636488d892631fb449846f38cea1bca3edc7eb1c09043633b8cd881c71f6ca66409381c6024a076c10d0125036e06d809281bf037c04940dd81ba024a064c0c9012502ce05980928047008c07641578046055a010c02102ad4b7655e91858d7e2ae2864c5090d06197a379c5fb219105e6379910f02f2461296cc5fb0d7a16143104d1d81ce1bcc68e4b9f80a62e7a96bc71f01eb03d46b94da391d6368c9d64f5f838e3d7a919d2331595146e012851aa58f033c0778136a5631c345ad52afa5de2d025efc49717be1242956d1bd23de4c0458a457589a615d2952d0e901414a266c98717216639da75aceb51b72024a8eed32b27bd45ae0778e8ea16322ac85988eb0c8223b20a8c151012539165aa90db168d38462fc86691841374636894371252477477d4cd18d161a0c5b48dd116a527460e4868b0edd028600d889901411d8e33f8cd0804f22dc3b18ae1081e0d8c0f4802713a223d445f90d5216220d416a8af9254a4a245b888710b4218c434295770f3527463b18ae10ed6033c5b489d1168a384431d49d18ec62b8440ac40f1e35009e3b18ae1081e0d8c0f4876b119a22e445b8a6b144e1acc4618b0f066a0cf419d8af922d62da495686f9143a1b9c72280e326ba0ac41088b5f158e009c5b884990fea24243cd879d13a21c342c6881510b145ae47a916aa55b2d143b18ae10ed61acc0678b690c7722e431d4763865e1d8a952c40f10d231c410781c717a6125c225927aa5132d141b182d5116e2dc4438859d21fa2cd4abb9472a2d7103c1b18a19059a513a858c3350ec5184e45a88d10c261e6263ec07718e2083463e50518e864c9a76ad2d925ad03fe07f8af90c7a37443a19327192737343b1c8c3161d03fe33687630d122d1480580ef0c7a4d543a183af01fe01b4570932719263d3400b823d16ee3b5465b8b0e9dab50ec79540ff875e1d8c3448b45201603bc3a1863d264e03fa708c6b5216137463a187630d122dfc31e8b4508b64c9c2d54bdf85ea49ea2d5c66d0f2a16aa3b1c66d0e8618f422d8aa714d6289c59a868d0c1a3b54563800907361d8c5bf93271b9a393c3ca8b0f1ba2414494d8ae1065a07c41ac476388b61d8c94d8d1f161d1d8e4668ac707360db430687430c7a2b84196932700161d8a004cb350e8618f45538a6b144e00245bb930d17bd00260048af88adf03a4a6340098e260ebc33680ff01de23ac328800910ee13b48b540ff996e384492940098cda1c4c1d787430c7a23ac32895b510ee13b43e68f3911de3564004842501fe32dc62f925281ff040c07f856e9dab1d0c31e868d1c3e3b5457c927f992647ea76acd1f1da93dc64018e6d22093b5676a836d0c7a1d0c993860d08b62c3c94d8ae1072a0cb43b1d45915c219b45538a6b0f2a41449b1835905821d8c1fd8981130e24a44aa8f708ec7059c0b78762a0a31e54336905124fe05b40b28762a4ff036449a8939125225447b8c1b919493b5631e8743264e2cd4336845b154e29ac5138e511c9e1e546e68f7120962c3c94d8ae1072a0cb41fa8ed511a5387e59a930d16ee1d0c31e8aa714d6289c5efd3270fd219b43a1863d18d2417432888b50c0a33143df93370f2a2f7c0ca8e1ea4df039c3748634a4b3)) (q (ReplayFast.packedGroup 6 0xe440ee9307168a0724117861516a60a346688ee0851b0f940618cc7077a0cfc9299143106a543c3d48b350b260a342748d7d01de2ddc15c823d118a3a32146c3e511aa1acc8a1858f018629ac056832f0e121c94358813d118a0f34a0a828d16f5077631a86890cfa1a1c0a5d3270011030e05683e5065e450c46a8eb322e2163c0a5860d01861b140ee835b005a2444492893b12e252f20eec0c307ca3acc8b888d52286163c05686c5005e24944b88c970d2a257419788bb151207520a5cbff0187450c424917107ca3acc46a814b1512030c0b19415192e07448cc896c818700bc8a1884907ca23542c791711d6602b41978911124a0a5c4a5895d12e222ec0fd8c9701860744a18414b87ca23548a1858f22e23acc056832f06b600b40b68911124a252c49d8971297a185406988bb029610ec21e81dd2b05052e9ad8cdb029607725ffc3e511aa450c2c791711d6602b419791a70d8a282c5278911124a248449d897115121e44a5e835a8f230f9446a86c52286163c056832f0f222ffa663cb5f234e2d1264bc3e5065e0f34a0a82e720392ffe14b88ba945f1de45a649eb8fd23b5a3c8c6950c0e0744a0a45b1a24e22ea211d0f710a22dc214bc2c3252207520a5c087029502b61f2832f052e033c02d80570102020c02c807f015a53d41ad81ef145e27ac8a188d51a7a3abc3c888bb118a2a4c34a860712da50ba14bc05b00ae0204041805900fe02b4a7a8c9714e616c454580a701520f9414b8a93185e2a5c2118391073e2a0c0e486871dc22a1c3f98a0d9faa2a9a211c3e5052e2a4c6178a9700b6015c040808300b201fc05694f50b622a2c1978bff084622ec3008cc7151d108e3c89142852f02b414b9142815b16c454583e5065e02b4549914311aa20d43598423152e283431a8663014a02a433e8d25951e1c4c3aa4a0d819e468c1ad442387ca02b446a86b3228620d42d88a8b1526108c1d08a732a1e1a1c6928a0d25ca3e4a211c3e511aa1acc8a188350845331e85c910e815b450c2d88a8b106a331c35986b9152e108c1cf80ad1505108e2d88a8b07ca0cbc5ff8357084607a406784b509be1eac8878a870fb22a3c3379060815b2a9c0538083010201fc02d8057015201641d0839514e629ec0568a870ff24eec4209603910222c22d8ccc70d7e2a4c3648a9707ca0cbcb0185f90c2a2a3c1ab85b1072a29eab01ca8914e60cbc1f286bf228620d454986c9152e22ecb0180d306ae0d6c1ca81e90f2229ec54d85b12a1e2a3c3d686691ac1580e19788bb2286020403f80572c0625244b6814b03ba5052b01c32f117629cc51789eb00b20f944ad81d51c3a340c1ca8a8314f6580c484878521e63fe2b01c77d0f063fe654d93bb153d07563c881d4893f127c7fc560180f601dc38255ff9792160c2c695fd9e4a189a03acdbf00ea3e12439c7a929f621caafdc801018d57e6ae68ebc9a571dfc87d4a7994f2212c69555cb83ea1fec1d0806f2b960af489394e280df24944908987123201bc1fd55f7820e0e3c12295f700353d8e92e8f63071157de3408a9cabeb2af456b8a89160957ce06f8636abe30b4c0bf807ca5df43bc42492ef11a157be5af870d16d157b65ae86bf168557ae2f784dd0aa53b367668b38abd303a460642f385e61232af3c9b300a1579604e80990e81578e2fd8c0e8ffb1ff418888511a6957865af887b16b9577e06f8132abbb2c6435c8b24abb752945bc5541aa022ed4a7c527f976a13ea84ecaf915ee36ac57a508f95e209745da4e97897e1e7270fc3f5213a43fa004c3af00122d4c6b7cd9f1f2a172c2268f84801300246b78b6924fe387a6b7c009166a19bc5538a6b075e1d0c34384e901de017c0268d6f11d61e54477908f084a06541c685e7047a4c326b7d5411a2a2dda274cb350cde394c5bb8e97047a13a2004cd6f16be2cd433783af06da2b1c02a800916d207243439339027204ec9298ae101de033c22282c7074219341eb88b906ad35be59a866f075e0db430095db00aa00245b481c90d0e35baaedcb350c0235f45bb8c8b23f50b3e226801b282e08e41674c23900a308aaecc107153a3e5415c87310035575e20795d597be0d8aae9d219125245f482c55d19dae2d4a606c367042230341b254bd81b20034a5e55cf900a32d2ae6ca1d082a28741088369143a084437d8c710c5e1ec2ae5c84d177557261b088d4a5572e8434192aaab8f2e84341850d25573c7440081050cb2173c95555c591862b32adfd23311d956ee5bf918116f950f6332943cab6f1b1449054c1910a5302a64caef0d7e2baa9e1c303278542c642491ee9cc330142f847f195c256dc56d884911a60fa473089471de62abc53b8a3b13ee002c85887f11a4e366456b47f1955e2b4430687430fe2212453b8a3b13ee366456b906b2992162c2ee84ed0f3e22cc12c8526a1632b8456d884911a60fa473089470fe229dc51d89f715a61b4460d8bc915ae42c44628f66ab6f1a04005426d8d7e09b2adac5090aa148e61db9238ab671acc3b7507b8e6241ea54ec733153953f621994fcab630eac70455ad81be04da767c6c51d9d56ae8a08766ab531fcc29655a7884a0efc88f55a58e621ccc00d4f7f81b23dfaab5d53b2ad5568604b8ef1075a317c6dc810f01da006c28784d51919567639b87350035374e19b8dd2ab37) (q (ReplayFast.packedGroup 6 0x91453b839514f6191c38586630cda19dc3398a8f150e2a2c0838665173a014c28295ac848b04fc5398aa700922a5c645825b1536083c1c8836324c609143ec912e848b096c54d813f14e6029c054824511662a4c41c950f1d462a8a12dc7ed1dad091635c825a8093091453d8395073229dc0248a82a6ff31643b9535b814e02a48d14049827e29cc0368a87154e1fe4041808100fe016c02b8059269621ec4408aa3153e22fc0248aab28523b5ca7a534b827e29cc0368a870ff24362972c86921a909161228391038a29dc1cf8a8325232a9c741c6470e17436443b813f14e6028c0548881153e08f43eb8cb509da20142958a868c8f04fc53987ed0fc63fe20e2c13f14e650f429381c50c8e2a6c915813f14e61f644019304838b04fc5398527038a033ca1e8a8f151617e43858625096a016402d807f0102020c02b813f14e61a2c0298e8329ea029c0548aa7234722cc76b88371556466645f8aa29d07201caf5820f24c21eb2385c13f14e61f6455387e32b2a2a7a0e2ca8b027e29cca1e8a8f0106020403f805b00ae0164a4994f50c8e0714910464795162a1c3f9946c838b082c100868b00a6071409b807d01de503c2f784cf0c8e152a293c0e90e1509161c8813f14e609145418399073e29ec53b943d151e19a42938a8b0e1743d41059278848b198c1c8813f14e61c2c5478e83150e19d454595d914f60e5453b8245238e1734377959e9d0704fc5398e8314f60e540368a769d071c2c547813f14e6014c707470b8cc60e4409f8a730c7a19a43378a8b150e01b402981c91b0a29dc09d839501ce29ec08191990e163bbc8a082cf0bda3a0a777c13f14e6014c6c281c90276039c8cc92b68e1746649f88235234601f467a85ef0e16154c4028eeea3470c949bf519989b6134403e93f121a70c9411a937e9fd33fa4ad850b9918e29fa09fc07f01020164041805700b604fc42087eb154e220486c5061881e4d2a7fec70d23d53e4e1f794c490df1364afc426189a218c209fc0590106016c040805700fe04fca7b886f03d20984a7a877b154e20dc5dd426184c22a1c3ff80590106016c040805700fe04fca7b8aa710f64362130c86f1f2607a455388010ff6029c05187d3043209827c9c86f03d2142c55387fb014e028c7fe826107220e6c1d1821914f62a0c22683869c3b2a5c6a3c7131e59283638e8a9290df0164041805b0102015c03f813f29ee21bc5558a0d154d336e4648a92941b029c05487fb19b521be4378a7711862a2453f486f80b2016c03f80810106015c43794f5027e283455594f71a7a0f5c1b183911a8d21be5068aab00b2020c02d808100ae01fc09f94f71c3a44bc1c8886e9c3b029c05487d9154e336e41c88b2941b336c50683631a8f0ed41d58a8314f610bca124cdb87220e8c1b1840f1505091633a8244941b0f5c20794c515051e8e75788d0827f22fc555824f027e351c5068cdb014602a43d18f931c3a13b42958a870a1a2a3c75f89b89c3b1f3470e8aa69f27198c7c98a8700aa19d45459029876a07246db4f938cc63e4c9908a8f0a4e0ed47048fe9a4c61bbc26d86329f27198c5458669151e1434659942307a24a4c32f4ed7814e02a47ea47a3952e322c3d14cdb8ff62a9a506c13f15060e8c5068a9b10df2a9c05380a90ff6336c0f4886f0f55283645f8aab014e02a43fa8a0c9a8f2a9c53b813f0ff6351c10c87cf1c3b21dc86c4d47814e028c1d090d299b71fec7fe413f917e04fa645c6770ce619b45438a8b18622a3a3d1ca9704b61ae44dc413f95561e8c02c805b00fe02040418057027e53d41cd83a114f629dc6458849154d322e46988d107ae56c454586bf13711e8e02c805b00fe02040418057027e53d43ec824f20523ff40f48aa719161e8a668c10f2525322e1eb80a701525314541840f1faa2aaa4dcc8c515251f1e05380a911662a9a3d1c3630f461f6405483b51506385455347a3954e212445f8aaa8a4f19a4122c0e9151504fe2938801150e1f6409f8a770742091454380a70146198c3378677151e2a5c32c865d0e664a4c3eb821904c904fe4008a870fb204fc12286630cea19dc5458a97118e03a48e389b914fe30343598aab076a31d45414245954e029c05180a91ffa14b40f484b510de1ec209fc52707220e8c1cd8a8314f61e8c6cd85710f8e090c122813f00360d9c1b2821107fa498c3e4c2a70ace20ca2b8c7d725260e2a09fc7c70486091406e801b0ae220cc463813f01e201ec9a645278f9213b44008a870fb223142938a9307220e6c1d08a7b14ee36fc1c38c8b151d331e05180a90a55149e55380a7014602a44598ffd0a4e20d47f44c9d91da23ac0cc8bff192e2e945498edd151d325e52b8edd14a52ffe3928721169125b67c683168f23351c3a84695864a01f22d8c07d22823272274c67f1a4d108e25a863286b74a2c32e428d977a1f3a0eec0c3151229ac1468b5f077a0cfc929914307ca07741ad878d118a4dda1adcb5f106a07a45b8950f0f550a360ee914305860f9446a858f005e02b43c895b6845f04c409a868b00a9011e023801a83bb0cbc1f2835b005a030c0568a6b228623542c7816d03ba3abc5b88423102224444928ce3127625c4a5e861501a616c20eec0c307ca38741ca8af91a062c8c197835b119a23540b686b3077a0cfc92980cf005a) (ReplayFast.packedGroup 6 0xf0c31386a10cea12742af8e19099510d601a8c950bf657fa1e1c035058a17ec31086230b1a05ac5e4916707861c8c3908ba487871a74145c3c311dd096e575866915d9071690e8adc834700d46b980f31c2223bc3ca83751f4905d65aa8b47014a436a09fcb011622469c58240ada76a2ca433a8b388153430c56c40a7837a3ca474740a5997e2d52051cbb501070aac4754081890a01fe144828b046e085a02dc2ab2a390166a8c88d080af1ebc2568bee80931b4478a403580b2016c03f80810106015c01a94f500921fb45534049954e016402d807f0102020c02b803526b653d201ac083010201fc02d805700b22a9c01a8d1d108100d605180350432068c53d8049027e29cc11d8237285229dc19680a5150e0df407780a70cc619dc3378a97151e1e2c32d40a7954e029454387f9027e29cc86c8877100630e466340a5834629ec09f8a73014650a453b832d006a086402495c7151e26e454b837d01de36145418e311f2616a2051caa7006a08640d18a7b009204fc53980a7015220d40518a77065a029454f80ad0ff22a1c457837d10ee03bc78e8a8f13722a5c6c28647150502b641a87c6814b20d455380a701520712051c83501462a0c553813f14e6029c05488b30ff201b454340a3806a08640d18a7b0092028c7188a7e814704fc539820f01462a8c4308e2b226a43aa051c13f14e620d455380a90142561c54f40a18fc62f7201ac13f14e6029c041808100fe016c02b80a900b2322c01a87d910062a9c8d194f4806b00d40508a8f014a2a5c34089e3191604fc5398cb901462a6c79e8a9310ee10d45558a77015a29fc46388ed11d610943848f47040605d2051cc8b0f9e21dc60b8aa68143322c0508a87027e29cc05180a9151619d412d8a9b255213b467e4c8b80fe020402c808300ae016c4208aa70142322c543403581422a1c337863d0146020c040807f00b6015c054805919b653d43f993050a5613b45538035182d336e0508a870cde028c0548cdb19fb14ac3fc8aa699b704fc53984ed09ee4aa454f4a938d0e4c02052c9b901492836ae6863909c2105c1b440a581422a1c33b81a314f604fc53980a301523cb43848a0d15360294276852b0fd22a7c79e8877176a1c3466d8a7e814b028454386771e5a1c2405480a50eae33f454586b50d922a4c4608aaa99fb3e745474a0d951e028454380a301521fcc12d852b1f3e2a2a4dcc66d1a8d028670e80a1013602644508aa71c3a21dc60b8a9b13722a7c05380a919fa283260bc7ed21b1283609f8a73117e50a45558a7703ba42e2050ce1d027e29cc4dc8a9f100a2834551889b014128365538e1d10ee26e454f813f14e6029c054893115364aa460b84ed151e22bc41a883920e22aac54588c1141a436a70ec13f14e626e454f88050f9d278e54181a314f610bc4f149b9814e02a44dc8aa69a4b014c1dc81c91b0a473c0d681ab2b560c949024d1d814e02a44dc4c8b814e02a43f4960293c70124a1249b991021f8c45841c58fc622ca0d1c1c51506068c02489b914fe29dc7c988c3155526e60e28a83034629dc02483d92989191ea628f9307b216a64f18aaa838b26e454785a91c3a16a44dc8a8f038a04fc5398c07150e322c54f91e309da331c3238aa699171fa427b8cc6980f07241d6868b100e36140298ee129aa040caf5807d02fe0604ad1801b0bda3c2c4e845a993722a3c0e2813f14e6198c2d486690cde2a5c5458a871a3a201ca6a8ba8937326e454b85a9252126e64dc8aab180e068c53b844503ba29fa4dcc07f01020164041805700b6071409f8a73075a1f4442081a314ee230445f8a93118653dc53f8781065e26e45f98a8a937304fc539870b8cf257620e2c05900b601fc040808300ae53d409f8a73075a1c2c54b92910cc626e45538c07151e19a43378a8b150e071455586f11ddd301e09f922f14e526e6212805900b601fc040808300ae53d455381c5155639c48cc470b8b520294054870b020e3492385c5a9027e29cc1d68083010201fc02d805700b2345442087dd0e162a9a2d4c13f14e619b433b8673151e2a1c5458107245e301c7ca85cb0899071605380a90c8e3f520d1c13f14e6028c041808100fe016c02b80a900b20ea40d185a9150601b454389b90a5a12d40e294f504b62a2c70480e90c720f5c20786b311aa2aaa0e2c1a3027e29cc1d481c5152e16a4541820f287e496483083d7151644a455549b9827e29cc2d48a8300da2a1c3f487f31ff116a609f8a730752068c0e28a970092029c05280a90eaa11ac21285190e262a3a12dc0a301521314ad44245875216a20d1c13f14e6068c547866d0cd22a5c2938a8a8347198c09f8a73075250f454b8c8b0cee068a024c13f14e60e440248a97048a2a0c1cc8a7b04b6198c3368677151e068e0d18a8684b7012454b80a5015234941228a83073e29dc1cc8a7b00920e4409f8a730106020403f805b00ae01646df823d1082096c3f4939f150d096e03f808100b2020c02b805b027e29cc1228a83073229ec1cf8a771b7e08f442082190a3210940248a971a162a8c63189b8848b2a9c1228aab04b63a0c53d839514ee4d2c43d91989b1f083c830425b80922a5c09f8a730cc619b46458677151e29dc543839500a629ec6c781071c162e740de82b90b96006a122caa700922a5c1c8813f14e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x30142a4812b0a99010e56384d315622ed47d78881158a2b0c4308fbe808300fc020926300da103c56483d709ba2ae446988d5106a1acc36492dd1f7e2afcafd81c90bde1a2c9f1876f0a921cacaa8404180da103c56483d715825564469403f80da0ed434480e91e361dac1eb92631592136c8bf8632807b1f1c523803d00820abc01f8a3f073601b451b403f855e0dfc131803d0f8e291c01f804318624964ad88a5305a626347108a56855f01041c8803d0f8e291c2e18a6314760e841ca8a37147e201411e92a084c701041c8803d0f8e291c2e18a630cc6098c529866d14b607241578a3b07420e5451b8a3f100a3b8411e8aa5022d0abe1318a530cda296c3318041007a1f1c523837f01d201b451b839b1fd228fa131c041007a1f1c523837f055e296c1318c3114750abe1bf8041007a1f1c52385c314c630c4536900d1e2d010601e87c7148e0dfc2e18a630082294c618900d0dd90106543803d06fe170c5318685258a0abc52f804114de212453542af855e28dc54b8a3b007a0104537837f186a51e2157c03d0f8e291c157806d147503262868cac807b29ac525803d14761c1c0648a368e0f010453787c7148e170c53182af072a28fc01480c314850abe0208a6f0f8e291c2e18a9b14c503260208a6f0f8e291c3fc83a103ba290c3db8a4f24d500f65258a7f14b600f43e38a4706fe362402a8687205100f6525837f007a00fc0218a6b14fe1fe452d80c914a619bc294864f096a180452b868714fe296c383837e8193292c535837f008229bc53f8a5b0cf2032451d87330d6636d41578a5e8e670dfc53f827314b50abe1bf85cd0f8e291c5d480e188163c6a064ca7f14b6299c1bf86790b86298c5418a5f019221dc13188eb0e12196c32c87b70a261f2c54e80e101d9098e1d08a8f146d03862e18a63055e0a843d58a43100627e2064ca8314be29fc52d8a670b86298c1bf82630e561ccc00d80c92a5203844fc878a84c729fc52d837f0cf2170c531865b0cb2144c08280c986fe2a0c52f85c314c629fc52d8a670f8e291c00d9529146e27e41318a4303d24cf422380c8950701045378a7f14b61f1c52385c314c62a0c51b8a8f1537077452180290f6d2a3e1bf86790f8e291c1ca95d9147d2a0e0fa826294cf0dfc2e18a630adf1cc469c42af83d2080c1048a3b146e098e1d08262808329ac1578a5b0b86298c020837f0ade41c453f8a4a8b931fe469f456f855e296c0208a6b10be299c4608ead14ad0abe02087c7148e0dfc2e18a63007e23d446086f114ae4b6c2b788e710d231c47af8663055d15be020837f0f8e291c4608a570de200fc5088411082613845d48213055f19e488f8a5280830dfc52f804114b6230445f86f114ae299c4618a430ade28ec19785c914d620dc15745c994be1fb453542af8ef60dfc45d8eeb0c0212d41578a528adf0dfc0208a5b0de21a1c3e38a4711ea07243bb88bf21aa03a41da92150b9101063e38a4706fe01045418a3707420e6c51d856f147d2a0e2e18a63151e29b454d8a3b072a28fcacd8a8295370dfc3e38a470b86298c932929b20be23045298a43147e295c4dcc4391909010652f89b9147601043db4a6d8b86298c3368a6c952f297c3fa90c48083010401e8a97146e1fd485a4a978f8e291c2e18a63151e4b8a541ca8314a526e63e38a47081e3c6c1bf47c793721f1c51f4a6d94a619dc5458a4a937329b452989b9146e0e8c2e18a63008200f48068a9694db29b4543ca5b0cda2a0a536c9b9146e0e8c53683a3008200f45438a9794961ffc54b4a8786fe1a1c2e192c514c5098e020803d0ffe098a536c37f008200f452f87f5218a098c51d81e924b126e62e18a63137255f443b959b1bbe325c4648a429373297c2e18a6313720ec468a49b99372292c3f98a4f86fe00f401f8043020e294c33785290a562a0c3288ebf096a174c52d870914ae1a1c36e876f022618ca4dcc5c314c608f440289b90a160ec45528f629373170c531880517351f461d687d086ff0dfc51b8a4f0b86298c020803f2af229b4acd89b9148d29b652785c314c60dfc51b95791516292c5438a5f07721f445364a878cea00f40218a8694db00fc0208a3f1e86290c1bf8a3714da30ec3764a6d86fe28dc020803f1e860e545218c3b14750dfe1bf87f514be1ffc5258a4f0b86298cae3957886ff293cabc85c314c60dfc1cd83a1074628fc51d8a47020e29b41548dbf0a32295c04e8515048610946ae8c6314b50dfe1278041007a0dfc51f8a9f14762a6c47089f914852a7e1bf8a3f007a010413181e90b86298c54f8a47074e41845378aa314da295a551ca4f19be469a54fc03d00822a5a54dca47152f35dc535437f807a0104131803f1e86257c1bf8a3b085e07a452190ed148d29fe3fc8a7e951f170c53187d9100a29ac53f8a4a9517201428686830b2d2a1e3f9901e950700fc021900494ff147433b8f3494f71cc485e46658762199253bc73329a529ce40381408b87170c53549e3875250f23e3c041007e1f1a4dcca3f0f8f10bc90347af841e43d23c5c8c714851bb63db8a3a8c8f41241068a1c8b87010402187e30dd916a6400850d196615242e18be2890b0cdca734435893a242c4d384cb107e157a1e1c0350e421c8c60d91a7058a1afc2fd8dd9174a26644d3843500ca0fcc234816b02c2) (ReplayFast.packedGroup 6 0xaba399c68b24c63c6c1bb81c90e860a2c01f806d0a3a0ed41e5915d0aea2ce45a48b5316aa1c1e8f98b4c8aeb00f401a853f1c9e15d433488ff1c221c1c55e8b6116be2d6408093d3257648044248929135e338c02890a28e0f00f447f86691c9e1c7488f81a301de2dcc6c381348aeb2d1c5a28b3b167e3bb46da88c72bd90f2e6f583cb01de04d40678575280a321459d45758cd223fc7088575160a370c5884575807a00d472783351b9a44ec38e80a51252344c5af43cb9eea2c145808669223d0dde34581c906ee1edc46093390e860a2c01f806d0a3a23241e58e4f144a45d21e5c03d006a0f2c5888b0313fe2acc5808b0f2402384433493d30ff6244c5d289b300a24aec2ba43cb806a00f434783b5066a3dd489d84391b5e2ed40778c99231604d4491808b13e203944a58971117601f40ed82b1103e063e1e583d302c2063a20dc42511d226a42464377876a1cbc34581c9239e01343849339051600fc0368dcd11de0ddc1fe88c50d590dde21288c9091a2c0c5598b01161e0c1c6b987fb06ee0992157c03519fe4f4c3e5428b806a00f401f806d076a116c558873315f6106c157870711aa0f5c78d828b0f8e1c2439588eb11de1e54576947504b61e2c8179211131d1f1e01a828b055e1ccc57d83b5083600fc38388d507ae3c6c57588d100da2ac44fd833f08b62be43e3884f15da096c3c587cba2a248f23c5c035007a23541f48aeb11a20b141eb89fb15da51d412d89031c224f4c90880cf1eae2f241b588ed174a07a47fb428b95de1e2c01a873315f61c1c46a83d71e362bac2fd89fb067e116c384869b0d3a0a2c281478b807a00d457782af0e662bec38388d507ae3c6c57588d113f60cfc22d8af91b6a213c6cc8af3247a16540b5825b1b851c1e157873315f61c1c57786bf04c62baa383c2af0d661ccc57d841b00da2ac499c8aeb0da61b44383872b0f8d1c1e01e803515f227ec28e8aed0e0e1c94393870913a2174c7ad8ba50aeb42945e442af8e660abc359947902a90abe3998afb11aa0f5c157441b80da106c55842af95e20ed43998afb00da3c6c57581550ce62be460c878b15ee2bbc15781b31a8a1d4442482ab15e657ec2ba4733881e0ed44608aef0ed63c6c0678aeb0ad6010c578456b8bf649ca157c3b5118223dcaea403f876a00fc1cd873315f61dac06782af15e215ac78d8aeb0ce61f2c6aa8aee8f9700fc1cd873311822bea399c03f07360abc578856b1e362bac33983b515f21e2c3998aee8f1733cc6e14733807e0e6c78d82af15e22bac60c88c515ed15d6a5985748ad700fc1cd82af15e20f5c207840b15f615ac4c68c2f15dd15ae01f839b081e2bec15783d702aa235220dc7fb15f10abe0e4868b0e660abc78d8cf524c50abe01e80350e6600fc1cd8af90ff61a2c0218afb076a07244fd806d15d615ac3c58aef0f6e498c3e38aed0e4a1c9c15789d10ba63d6c4948d1311924cd2157c6b3083636d41578af28f8f072434587b724c6010c693859529f11ede2f786df0edd1e2e2b5803f07362bac57c804315f61afc38e8aed0f1636d4579478b8e6600fc1cd804315f633542cac68b03920ed41b183650422082406e90d7099e14142f784b30b2a1dba2b5c03f07362bac57c868b00862bec28e87070f1615ac577478b807e0e6c57c868b1a4e364c57a457586ca15d406e456b8ad62be2399c03f07362be4345804315f61474384826315d61c1c3958aef0ad71afc8f98af30ad6498c47584dd110216a457a456b876a0d8c1b282110412435c06e84dd0a0a12cc2b593c111a11c1e01a803d15d62bb4a3a825b1b2638443ca921102a5170e644849084c703a478d840b24f1077e0d7874080835804840403f80da0ed401f8ab90082198c334867315762afc0e480431592098c56381df1a4e1cac561876f21de17bc560926329b1077e03680410cc600fc55c8673157e0724131804315920ed496e81df0ede17bc93185c329b22b022e1cac92ab223420efc06d158e1c240ef8ab1118e373455944e983920ed43b88a7721fa1cc42f7801b24c65372131c06d076a0104331803f157219a455d8673157e2b1c0218ac904c6349c36f841b1586498c8778ac1055f08441b1426380da00fc55c80410ce62afc0218ac9076a19a455d8ac7157a32840e48263117a0abc99a806d00862b241da8ac7039213a44768425091a0c1c943837e89d301b4563887b06ff231c56242af95622ed44408baf1585098e5648ab90e561d7455e960119424202021c1c900da0ed447a95d6808301b401f83b500820dfc0218ac90ed60d8c90580cf040a01f4460806d055e098c2ce85a3157e23d487e4043808600fc383806d158213a46da8ac689d300f401a8ac10b86233455c8ab113e6147436986d10d922afc2748abb1f9e2b1caac902711a63844908920112262e944d991bf17911c1e03686ed95822b0c8778ac68b8700d401e8ab913e6170a1bfc041076a0dfc1b245c3957a4b746da826c86ff033c03680431582010401f83b506c607a427582af118a2b142778ac6855f448455e8ab904c6370c3118abf15921acc86a426395722af48908d52808701b4020803f15720ed41b183650412084406780e501ba435c5638043266a098c56187e3055e031c55e8dc322150abe26987a929fe38ac5628d811b55098e26988010a0e)) (q (ReplayFast.packedGroup 6 0xff4693850d152204fa060c0a5008a0104a1180c10e121cc400d8041014a14341da806d008a072447588770fae3bfc96482f2818314348dc4041814a01140e4868300821cac254865880830294022804300da03041fe8041024a1acc3ae8595118e0c9a092c045014a03040e48683035217bc092876e8353011402180a5076a03041fe83bd039230c4036915d290204944e885d3022a06a447695db05e230f49778b6c85e300f45138ac716be2ddc5b893f7078506a691f841b11d228cc5b841258e12045646391ea8183029402280430d0618f4145803f00da0454931812503521654a8080c126123dd2020c04303921a0c618806d076a010427441a98d061d6c3b084e8824b029461880450086045493183b527361c244e8960109f5045602280a503921a0c2f7811528ba1dba08ac03f051602946188045008607242f7811500f61a0c31e806d076a1acc2cf88d507ae420437e85951016537c060411596fe2c447d88b78808b02943418c31051600fc036851d05e2011408a83d724c60ff42bd81a90f1a13742d4812483c71fac5bb4125807a0d8446a8b6114562d1c5b58b1116f215ac2fd8673066a139c45d8621024a1e1405a8f2e83530f5c31e813f07ae0d8446a8b61168e2dcc2fd8d2b0179049646a837d1592088c5bc4115876a0d8c08a807b014a1a0c03683b5024a085426e82c90a0a12cc2c8854b07960d92092c0a505e2011431e828b007e01b41da820903c607841ba91f10a660494276850901821cf422481a907a9049638486830cba044c09245338d06143432e9341020a1cf227fc1bd020a04d21bac1e30412045403c8045014a1a0c31e828b007e01b432d8c550cb25624276850d0a12030400d844707a90c9e40b9350822b0dd405286830cba13fc0528045064e1a0c082873d1e1604548f844ff86ea46e40524375814a011419382f10d060a2c01f806d076a13b428685050a120dd427f81c300fa196c08991c9040a0daa27fc63d076a1284a5980c10cb6041400d84471f6d0dd61da873d037a06bc7db432789fe070c03e81bd008a0bc4052868300da0ed447b83270e121cf44778509084a0dd4166848e864f0c9c28685332406202a1bac37506d513fe17880a50d060ed427f85090a7a04e409d810501ca006c03e83212b8513fe17880a50d0619641da8709024b23dc2e14045808a029434184a9024a196227dd26900f912a605286830c7a0a2c01f806d076a13b42868505018e1284a5988c90181128606e91c902690f2e08a865c818300d401e80c1066a2ed46e68439017a45d42dd800d1fd503065858b0917d22aca05ec035007a0cd45da8dcd08723dd489d91750b763fac04580c1017a25c445d8e5b07a60adc40f437582261972193c6830cbe044c1b24045814a0bc414583b5008a049434188c9118a196c1b3865927da4724104850d27ba5502092c2f1014a30c4145870911924e6c286939b255637346ba40458d060ed409281131742031c8a78709008a13b428280dd2966373446484fa85e32304193840f014a1a0c03683b50ed60d8c092811306ea027428490c913be3c2c2e085cf0a961e941784375864e0ed43b58113037a0294341873d0cb50c9e03680a5081e1a0c14583b5118622fc1b28363064e0dd404c8c5524f606bc24643758d061cf49f6865901ba13b4286820927ba49fa193c09d1b1a312a178c7d710150b2606e8364827b0bc451a40e1a92e2d4a052c13d014a03844c640a5806a00f409e80a5051600fc03683b508b614745c183cb118a128416592b51c9e0b2489d8e6b064e2cf45a391d70e26350c36786cd111e45f44eb941c864f00d401e913b1c9e356c70885f911fe1e243c089131bb2268c399890885934ad41658b83117230841938b3d05922daa193c8b90e2632441ba864c859300d401e8339066e22e47278b83067e23fc3698327087e0dd44948ba50c9e24d406b82c889432e0c22d84a909420cd427f83d707fa2354588473381e640e227fd4ad094300f401a9175227612845a58b6b142e38449e988d511a24aec97a44a1806a00f489d9175097624a46ec8ba5132a25042508a0f15762d546a284ff0bfe404c07c8ee489ff18843c7849f0b1a132a250c035007a44ec8ba84bb125226546ad85db0bf223fc6b48713094245540d184ca89532ce459e8b471c9e1c4c15743cb918204f21bbc9a309fd0c9e738932711dd0abe01e87951ca22812131c68902eb03a478d929724c504f6052828b027a102c78d83b5055e098c1668cdc827b0294788828b00da05d429f8b83055e098c1fe8327088e0bc41ea88c3027a0d8492088c70d3a35345ae42639e220ed413188c3055f3c4401e80351706373447788eb0f2a37045878b0516062c04220888710f6244c7d189ad0951098e47b8dcd11de109424783d707fa04fa0bac68901d24a5c86b40a5851600fc03681c90d160ddc021873300f617bc05289d10e1257941938263076a0f2c1fe8c890919029602187330bde15ec1bb868b03921d0c145803f00da0ed419f845b0d661bbc2cf83cb077a02942a484ed055e05d23c5cabb0ff62d4a2bac0350cd223fc3e540a5877a116c28e82af014a2d5447585751002576a157c0350a7e235446882af14163b3459d923d02c21a72157c035007a23541578a0f16922d4c91e920102c20f0c7f742af8cd2) (ReplayFast.packedGroup 6 0x2e346778807169a2d2c5a98805169e1f6470c8dd116922e0c5c0866301d232f400c81cb1d122d520e5c053076218c450e81cb21a657ca0e5cb531692283c28e849913d2230ca3388bf16a2303c6d68bfb1dea18240f781eb0026266a00cc0e9019e2d345a58b531692014c507851d162e072c1cf8b9f01c63a2400c8b550c6228740ff940f093227a46d6915919b23fd443c8ef52a0a3ef445682dd03d527a65a988371fe907fe1d8823503fe27a40f34e1d971a386402983b11706198c26d84d100fa387406f823503fe507c1404e1d876204dc88d90d3281d33be70c8b83171a198c6778dd89c332e345c1866301ce549c6d44dd980a60ec42f4801b047237ac03e84db0aa6166c3184cef971a014c1d88b830cc6520c0818cef205604dc5a78141043208d45a680df09a246dc2a74dd1971a014c1d88b830cc649bca9e8dd90bd2374400d8dfd82062e7a2f4c053076217a403e80b109a237ac11a940f2b5937ae14382cd051117a626d85e90aa5376611c828905ea0e1a6e8cb8d2a7a198c5c1926f00a60ec46e8801b29de072a6e8c663171a014c5c1926f141e23240de8b03162e48e44608429197a298c5aa4da987623b826cec70d0e123c3459d8d999f2a2bba6c6c1d91b0f231c5ae4a839c9a44442fc8669184237c45318bb108622a0a6c0c8870a6535de027891909f52ffe5ff84e89aab13ec613822a9aa7522c27080969a8f1fbc1934d399422432a69bc90b0a65349e60884fa9a3b03b48b04d1399be157a4e9c9a5064d216e1e589d310b533f641b8b1c85bf0b7c5254647900e1bec6388646955301ec554487d840221f2679c3b725a1338e04986348a2f027404c851699c3103c73688e70df2025a66fc9a70a6533762898f60870303bc1c04cdb90ee55f218cc08b12f20c62663c2371fb1303607483ab0cfa303265fc3a9245511ce239934c996701ac31c4cad918e2c42650c0eb292a01f264bc4e91b51106631c84190f61322e6a48ab2947f06d451f4c778d1218ca634cf69158131562d087a7269931464618b0498972d5433c8b6a800b1f8c002888123ca23aa002cd4d0fc6312c61e8199095226b429988811dea541446988d102de0adc2c0869106ea00142ae4c4b910222b416f8d0a987322047c688ac986b196428a9224986321dcabe93dc983302741d6844d19c1305e0f883f513b9300e2c58be897df0b045f4c16f0ec12f7656f839515ed2f2e4238845064d2f268e4865a978f08248764bc18b2213ea5dfcb5b18d22caa2d4c5a912952ee67548b40945f28bc5a745038d3a1a6c6e68502975714f41934ba5898a2ff43cc82c314b512162748326852f0c1c927848e807b00f424241a3807a068a01ac035052d2e8601a9008973700d47694a79806a00f453c4b8f806a00f4ae5406f806a01ba555c03d006a514a553c03d006a51aa551c03525ed09b601e803504d92a8601a956e953f00f401a918a953700f401a8b8e952f00f401a95d2951f00d401e9116950f00f401a94c085bb00f401a82dc950700d401e8dd0950300f401a944294ff00f401a9288851f00f401a828e897b00d401e84bc8fdf00d401e87ee931f00f401a898e94fb00d401e8bca94ef00f401a9402935700f401a89aa94df00d45504479806a11e23eac0350fa929b601a803d180529ae01e80351ced116601e803508b1068601a803d0341299e01e80351771276601e803513b11c6e01a803d0e3500de01a803d006d298e01a803d2889271e01a803d138d054e01e803502a5297e01e80352229140e01a8502868f00d401e8346815700d4055415d807a00d40ae4a5b806a500201cc03d006a00e252bc03d2ae1087e01a803d043d294e01e8c7694a300d46894a4f806a403a4b1c03d12c5292e01a8bc6948f00d47d04a43806a538a1c9c035007a0e4a51fc03d006a391a51dc03d1a6d28de01a803d23cd0b9601a803d05c928d601e803520cd26f601a89bc946700d48b340d1806a034213ec03d04f9289601e8035286d24ce01a803d1265281601e8035272127b601a803d27f5179e01a803d0bcd277e01a803d18a1275e01a803d177d050e01e803502851d1601a803d0e89265601e9126931b00f401a917c884f00d4213492f806a00f46cc4929806a48f2492c0352475248e01e80351bf9248601e91c2923f00d401e8e9a8afb00f401a857c8c0f00f43034913806a29f2488c03d1f8d00ce01e80350065190601e8640861300d4184490f806a4282486c03d006a2a02484c03514a1241601a90f0917b00f4809481f807a3eaa40bc0351f71202e01e9018878f00d401e83c68f9700f401a8fac8f8f00d401e8ff28f6f00f401a90928ed700d401e8f568ec300d4835475d807a00d4825475b807a275a399c03d1e111bf601e908a8b8700f401a8fea8b7700f44874013807a004a2d4c03d1219165601e89048b2300f4484453d807a2f02299c03d006a2e9227dc03d006a3762274c035007a24a2254c03d006a244a224c03d006a248a045c03d006a022a20dc03512210f2e01a892480d300d403443c3806a24821bac03517910c9e01a8ce285e700d44f642f1806a00f448f428b806a2eaa0d4cb1b0e262c5a09fd2ad11a10496a968d9d158103068a08685125d02968a0910e80871acc6d34041900a4a9201fc0a5008a1a0c020804318620a2c01f80c107ae))) (q (q (ReplayFast.packedGroup 6 0x784124439d873a12422bbd287189e319c75982bd17d113264b585328933034c06a8baa884716ec9a743d196460e6457c42dd876a54e2109cca9042657ba168c195131d084e44092b083bf143c73c412781ce05d2037ce0d0a1a1cdc1e84045808a0064378812700de22fc0ef84b50425077e987866f16662cbc4838b34824f006437886631182239c45f88c311ea18c425a9381024e2d4c5918ce916bd049e0938b4d16de3bb45ac4127920e490a037c8db106a011400c86f10cc6230445f88c30c6212d42d0887105a2049c03785410bda14bc1808b851c4e1e649f792bc824f006433187770eda1c24af290fd024e044c71f8389284101be87e87672abe17040ef404580321bc445f8663188a18c42708a930f4234e4461848b0cde2d445a98b03239a2c5a00cc663171a2e0c00c866d16d201145b184df00de18dc81a8b5701ce31c48388aad16c901be5c18b8d003219b40228b6316d2198c9dc903f0d66319c9628b67118a0b72022c0190cda2da4037824f1f8a011465e8b830cc607d424c84c9277221246da8d290f3e1acc067842289930064336804500de1e345b4824f117e559a24cc0190cda2da4037824f008a1e34ab388c728c9114e45b833106661e7400984c886d33abc5d842dd9e22114a0bac3b91b2101be00c866d0cc62e0c55f806f02ea18c20c1c3b1281e0e2a0bacb8302ea2e3426d807d01ce00643368663157e01bc31a41758cc62e345c180190cda2afc037903f00a6011465e8b8102ea4ee431a8631096a134406f8183118e0a160ee8b0683072d8c55f8eaf05ba060c14242dd846e072e91a8b6483072d9c50b87d9068d05d6460817482fb339c5834175803219b45ab8b69117e3bb45b3406f803219b45c1806f07720ec457881750dce2d5c3008b8d0c8e2d8c0228cbd065a3d2a0bac0190cda2c6c359804502ea32f2037c6b3171a014c00c866d1706198c037817d143a01f49dc84db0b36154c4038b631b6a2da20bec17d0cc62e345c1806f008a32f400c866d064a060c5b281cb2a7a00643368b57155a2da20ffc7790aed072e0298ef9013a17a420e4183864a01ec0298805184637ac7818af1043218bc19683951d5604da0becb8d00a6198c5c1806f223618bc0be807b008a00643368f03100e2014a9e8b6316ca2d5c55487790c0222ec461946482fb011465e80190cda2c6c3598b83143a05d66f893b880df039c0be8ee0808b00643368b83171a198c0228abf00a60edc03681ff28f101165c18b8d049e060c5c18b8d28f22e0c07486630c6e1acc00c866d171a011458d8b8301d212d426f84db16c61fd403793b9082e0da40f4879d0ef63f0a037c8d118ea565c4638b0680332e0c5c68663003201bc65e91c7008a03a431b86b3162e12d426f84db02ea2d5414d8abb039607a423d927c8537014c1db81ffa0f248e20e5cb4d162e1fd43ce8c7503963f6a0bacb4d01d218dc25a841706d24de40f48abb0fea0a6c3ce406f95da0cb41ca806f169a05d455d87f503ea07fc5aa8d8b053722fc7ed41ff95da0cb41ca806f02ea2aec5a681dd270e07fa0d2c3cb12f105d60ba8aed065a0e540378b4d0df62d4c3f684b500a6069431a829b169e28bc91a879d093221240f4821916aa287416e83b913e91bee06781a489330e543ee832d0f7e10dc1bc895f1d9616e40ca904508ff250427d429b8d66136c14d807d143a126214dc80500a62bb4196839500de2d3403b829b1bd60ee45a982dd962e12d4576890716a20b74aae80ef1a32072a16ecb17036634240e5429b89a20cb41ca847e834b134426d84b516962bb4196839500de2d3416e81a5169e2d4c3f689070df60d5c5a8807d238a07a414d862f0f1611fe10c823712be03bc23f80a7226e2c5a3c5c053050e0ee458b83d903950a6e31a88bf01be2d5411b83e505362c0a37dc0e70c6a1acc37d849982fa2d5477088d507de0ee458b41a5865a0e540378b4d096a2d4c4838b51246a21240d242dd896a2d34a9e8b531692241c5a88e89034b22fc5aa417595da0cb41ca806f169a18dc06781a500a618c40ba8553016254820d2cdfb157505d631b80cf16962bb4196839500de2d345a9835903ea2aeca9e8b491d122d54a9e880502e906760ce81a5027105d645f8f1123d501be26f903f0c6e3b6435980cf16a6126482d401996a6006455d8175162e2e345c18183197a1e2c507866311c618dc76c863100de1acc5a6849905ba27a2471c019157605d458b8b8d1706060c65e84b509be4c3c5a688e30395060e33191c7075657a40748e092442298431b8183040a136c03e417597062e343318b9f02ea32f25cfcb9f169a2d4c00c878b1706198c55d83a122c62d440fa833f08b6283c62d84b50f3a1e7c45b884b1092002c0554c5b867e18dc0678359118e519a5cfc3af16a6006455d8b83171a198c26f903f2bd218dc76c86b3197a033c1d0849913d21ec446181e928ce0d624f4c6b316aa030c63381fe8c13231c5a8449998e238ac62d8b5485bb1ec40f48d0311862c0a0ffcb510397231c581406f87462e3428e8b83019e03a465e8bb303ea238c9fe835906ba22dc1f6806f109644aa00ccb8d0a3a2e0c33183b100a633bc402880716a62d3c5a68019030a520c081902b026e086411a80df093210dc71c8883110a349c27e40199c3a2e0c33186371c3a) (ReplayFast.packedGroup 6 0x20d49768aa90f613356068808516b227044668361070b083c66a943e810b03441c880850fb21fcc3ee8b2b16b63adc577928d070a32ba75bc39900da2c62042cb5713822cec466836123822d740428c751505021658c8b5713822cec33988cd06c203441c888d507ae0214262806d165539760b38756810b188431480cf295e02126fec0e911a60f5c9bc49c196be03441c887af1c123adc5ac4339a2fe18e2168c779231229f214dc06d0d120a6ca3c40d187222b5c1cf83a1072a2af419c8e5d16ae2bbc58c8ad705a214743448b5f1bb220144038b5b16b22704424923525d207dc0684dd98d12049c6ec8a67837a37f2168caef1632299c5ab8b2b15de2c640ee8b050c7e2d247888c91224a394c3ca82d09cbb0ce41ca8aef07422af41cf8b1907221c2c5a481dd160a111472f8b5b16be1f8c72e8b2b09ee3c368a388811b2623b443387c10e4e1e14751c2eb1aa939761cf8b19072a2bbc1c883a1157a0ce40ee8b05088a397c5ad8b5f0fc61a1c60389c116b221243cd8e23869a234a64ec6870392014c402812719ea37ac03e4c2b8e1223ac477842516be22048fd8b5a86730e54577839f16320e4419c863f08590eeead290bc86732cec19c83ba94cf2d6c014842c86730e441cf8b1907422af41ca8aef16922d7c3348a1303ba4aec8b8916906722c141ba84451cbe2d6c3f18a6711a621245ac8d9311023274603924718552a6617587c094cf1f8c1eb88cf2376388a216c1dd16090eee59d88cd06c22d2419cc8d5069e240a0e9d0ef03a50cde216853283a71fb44248339066e3e046da858703a50cde1cc893d066e44da19cc8870775074e50987ed10922ec456b88d307e20f5c1cc8db502de074c8a4836d06ea258419c8bfb14ce08b41bc845d085a22b475188b294cf1fb44248e5d1c2a16bc1dd433988b60ce20e9c7ed06da116c4248a13116e0cb46da88d30f364fcc56b816f07ae0fc40f481d314b6551454c43bb8fda284c213839906da116c4248e7f07e60fc41dd93df0b7a33dc468887f14ce22dc3cd93f313da074a533c39906f245d4533919509f521fe49e833706f10eee4248c671afe3bac3bd887f0b160c9c4b489a522de20ac0e882928673296c0f4824f07763aa20e9c2c110921fb450988b703a60ce46da879914be4fcc5f44f09a4ce00fa77fc7e31426220446888ab0b0e2fa277cc16b14653bd63398f1b167527063bc8a7316b10f1e1ec832f077a0e7c22d90251bbe339c64c846708ca327c3f782e3126a11244e08ef50e520d5c1e3929f036e419277acef5073e2c1419783d906ae116c812872708ca119c94f8165122202dc8374ef599ce2c12777c7e316bd3b961c883a307322af4a1e8aee9b1b1b4463a8d8d16093b665d78b2a807b12fc3c9803d11750d4e42487ed0c2607a43068a130cea474446984c513fa31741eb82c10c424ffc06783530efe2b5c52d836b1d520ed458c4ed7969219a476b95af0092284c808832727be393470884e89daf1b4c8a8918294730f7c50987fb062a0e8c46a8ea90c1a427c51c81710ec13b4e31293ff01ad3b3661093d309093b065a38df1162932ce40081418d120502552ccb306c90e161c28aa489672004286810f01da134ca9284b29d63080c4018ec082f301e433c81789b4b321456a45c7835a171a543d3bd0976263a4e7d3bd055d245e15f83748dfb1b0c4e7461f9ca21d3c46888d50dfa1624494461b89c257e230ac50f250507f67548abd16761b4c3688a13119a0d8441a88cf1072214442481fd0c2a57b41ba83c316b24abc4b0895b0c362a1c30f8ad7041e1ec425a891715de109c541c8c71609245e1d49493019e1894a1e853e8c3f1f8c4ee835521fe0cc48d9822b0f7918560fe8b3b0da6284c36888510786256c1ba891710922d6441a8ea9157a3ac4401910515ae2a0c4ee94c923c6185430d835d09da2cac027861f0a512a0e4248b59106a200c8828ad70ff22cac30a8da515dd185650992b315062d220fecb3b0da6284c36888510786256c4248ea903fa00d40fd83312a56185445d4a87914a3aac543461b96b22af433a861b1656201c8828ad727060d5a755c465031611b2754c3a31d621fec18a8c15147205c47548fbb08d60dd44a78c9f03753aa61d1831502e21fec51c8c151d623aa47f88d6d06ea233c4a7846d031606ea0b8c3f302e13aa63fd83a314720c5460a84331d5128e64278a389d530bbc44384e91e820c9a751c8a30b5e234c27483f1064d3a6e0dd846c9d07214483f88d29cf307241d583fd088a0b1a73bc0c3125e2b5a723cb0b03ba2b72718c32d21cd388604589789c3b231c5ba4e199db231c26fdc685228240fa2abc5570d7a1a6a6e8cdaf043602f26c8c7dd202e444c5fd420d841a4122025c6cd0095362e87b83269a33486484b84e89a1310bc5754d038626463a677c0b506f532f667d911e837f06fc081813898b7008c8e44c37a2322b7a5d5c031005a189a5cfcae91662456c5994b81836604d2554c4b52419052605b815f0291293e61b8de309ba498a517d0b3153d27d61f4876a93d348644d9c7950a6508d611a82a48f171e2c0dd48e3901614ca2f2cca30bc9236e4ca879c8bcb13a42f2478b8892254a38ac05100d226ca37dcc6d1c15191e2e5838b035f06bc0474637816a293a2ddc72311e50be617c87148493)) (q (ReplayFast.packedGroup 6 0xee445888ed060e384a170c8350b022d845af81c110ee046456b845b0dee071c4328c7116ba2d6408091631a9a39c444e88ad23ca06641708e2112d91bde41a858116c223d45af81c110ee1bdc3b985d311561f8c08089a116b51bde47a8b5f0dee2864432950d16ba274e2128e709343070443b811911862c14afa8bb527762bba2c0cb5f038221dc08c8ad708b61d0c468917111a60fdc2c04829918e3aba413c32d22751bfe3f5888d0f0246247028c0b1b9e06644c743e383ba2a0a172cd87160907065af882716c2230c172882716c223d40e0811915ae0e541d08aef157a1bfc61542e5960a046456b89f90772046456b8b05065e20a45ae882716c223d47978a130d2a15ec37a95e113a62bbc4d08b5905ca24c447583d707c20f8c2d6876b1e6926864148b5d1e5e55f46008b5b04321f8c68542e596ba2d643bd8837120e0d5c5dd84b505ca268459d49d39e962c12414cf2d104f39dc4134581942623ac476882906ea16044d880891f1a501a414c6d10b0e2cec77f88ab16b61fe45ff8100904f046456b845b14262d7441c95e122e23acc6338e711a9a0fdc2ae82e70b021b442c38b3b11561fe459586b30d0a3d1a2c0c199064e0dd427489750c82533c92d896c8abb209c41487870b0216cc4e9855c9e8f2d740e08d4d0e124eca5ffccb3165507060e08b610ba6046456b845b22e23d1c5ad8f5716ba578441c8e711a9a22ac457925b0e1206643fc82e112da2cac5d78bff12e53d5e0e08b611cef04645098e7715053d1e0e08b610232284c73b8b050ba622043f188ab1072361a0e0c1c11e8e2bbc47a8f2f03920ee42488403160a22fc7a5cfaf16b93d1e08c8bd2838304640e08bd3918657d20e0cf2f075a1a5477881c08d2b23d45088bd3091e071c34a41c191ea174c79785eb0bde006c59581c10ff222fc24a95e113511bfe47a86f10dee286437a84110dfd30ae0e48c2b0ee53cbe5af8f2f16c2109408c8a131cee3bd677a8b049e6b01e437a88e710ca39c45ae4f2f884a3ca2791c4471e453cb645f8b609e532d7c78ace711ea93bf65b08e7121813bd647688c72bc134ee4618b60823304645af4c3ba5763b3260fc7ff0fd61fd45958b5b19662d622bbc85306e904662bb811915de3bd40428a1308720cd47ba8c9922ea03bc1da81c9183e3adc59d45779dea15dc5ad8a4f067e116c58288c70897284c5ae95e110723acc6339287115605bc15e85871465046608c81e583ca2c1208ccef50aee2d6c61d88ed11de21dcaf081190e4e2d2428c844b089a4a547348d592582357208ccef50aee2d6c61d8c9914263adc59d85270231293e527810098770e9c5098425087a4a3492e8c5f03c22cec75b85a7228e006c0878b488aef3bd43a18a1321de30f444087e316b223ac0cc8c3b15de0e9c0f28b05087634ec75b8b3b023209146a98b2b0aee2d7269dc7251a7530ee77a8c3d0fc62204475819921de2d643a18a1324023ec45828c3b157a27641118a951265293e3fd87f9157a2cac1d98a4e9deb2d8445f8b5d1dca2d645af88370ef621ec49889072a22209c7388d4d1946161424e855d05ce269c3204ee59dca0844750807921ad3b9620792309d4301f450c92e49c83080455e4d3b987a22043f18425087a23ac1c38c739266086454a41e5918e0792554ce1124223ada2b9c67315522d5a0f0c3a708b63c1c08c81e11e3611cc19cc3d7067104661d38c7281a305a43b0408587220344042811916760bb458c8573157a0e6c5778c73839203a434395e924b236dc8d882d31f2e015493191411c8217bc87e457381a215cc042811916760bb458c809718e61bbc29f8391040234ea639c08502321a1c59d457396be0344042811916760bb458c884910722d646a98b5c8a7f31cc67142ed8746149c55e411996be0bb457780d107322c6401f8b2b0ff204641a98b5882330bb45778399163202140e480d1007e0e6c55e85730c1a0e44466820f0a7e2d6c6f188032852015c7508e2b0b421f3488681188a7f15cc1768aef1f622c12176c2ed010a03441c88ee50a7e50f476bc0551c1d14fe306853f16920bb404280d1155215cc5828a131dad3b96068808505da2aa42b98b050c1a284c9338b490a7e3b5e708921116be3ade85984e914a12aa6334867516923c2459542ed919a15cc306808501a22c641d18abd1dca2d2429f866905da3b5c5ac42ed841e524c99982ec8ae7183404280d107222aa42b98b59041e30ec1b38b19019e0e64577943d048a2d2429f80ad165648ac401862516be2d6c25a8ce5225a2d722b9c0d1010a2aa42b98aef1d6e2cac3f98b5f06a721241a98fe28ae703440428aa9072250f42b98b191daf3b5c5af4cd586ea46aa2b9c0d1010a2aa4036802916562d6c262857316bd2aa655e83a307362c6473c8aee810b2aa45ac80d1010a2af41d1839b15de07845f0c8cd17c22d7a0f0cb5916322d5c509929b01d23c6c92c9395160a498c0f0857b1b7e3c4400c8e51128e3b1c3ca875c9553021455e83a316322d5c0688aa907ae498c8948b3b067303a42708338955303440428abd07362bbc1d18b1916ae0e444668ef506ca0d8c85b95b1019e08242398b3b0592135c7e489c180ea041c1548519252a3bf4330408596ae034446689c116760d84339808516b2083c66a8aef07322c6446a88d107ae) (q (ReplayFast.packedGroup 6 0x449469384a489e30464582821309e22d823e7c2bf062d13c645f8b5d01d62d5c3f48781001630b44458d0b188e302c7178ec7049e1edc5da8d5503ae13c44d38d108427046456b821308591e46175898e8def1b343ad87568427084c5af45738f2a2a1a29ec3f510a2236210ec8831469084e109824f118e087216fc5df2061087608c8ad701d61f8c22d8b5714262d745e2887900964a1c8b88ed105bd084e08c8ad701d61f8c1de8b5714262af4109821d0442231c5ae8879009620e4abd95051da20f2c40d42138fc62f146c341fd82d6188a0f2c43f196107861628981135e27341fc806502d6059c0f28856823304645ad81e115de084c5ae88c7160a3ec45af41e58c5213143c8411984262d743d9853d16c2078408c8aee83c314f45b081e516be15cc0f0823d251a07f421281d28ae714f45af80eb16ae2d84643821316ba284c59d83610ae64ef475b8a8283cb2d6c5af853d16c203ac5ab8a1314fe079229ec2131ea9112e05a85948427084c0758b571692475c5af421396be112c52782128897112c5af86f70a79112e5af853d067e116c5b088111f5e112a3cbc39b1ba11bde7d78c508a7b2bbc5af89d30a31084e7778b5a83fb0e9c0758825089a10949538e7111da23bc5ae82130a2a15c20e9c0eb16ae32445a4411982322a0a0e0c0eb16ae19dc00c8e0d1655046619a8439010a03ac5ab8a131b9a1c6438b913b14d6277a075c1c102322c645af80eb03a62b5c1cf860d1be207f45d844e38cea0e7c03183ed1d3203541ae88b906620ccc3128623098a12dc0b4853d08da255c18a81fa871b19d42628aab0c4a379c0698aa71379074e07581191632074c55e8b5f0c1a1d0c1c68b6114723aa44328b04871b074c55e88c3160a046458c83a316be0c541c6863d0e8640945178353993e11aa0e9c38d0dee42f45af835316b604640e94353871a03ac30686f7175e2cac3e78b6106a62d646f194290b424d5c271435396be03ac3cb83528f9f0e3437b8baf16561f3c5ac80eb16be40cc7aa47cf8232083c6f188030f56530c2d095e124c2230c2574797871a2d7c37b87e30ff23b645ad476d89f6101619e8590871b0e340e0cb6103823ca21c6cb5f0382021408c8b1901d62d247dd8e4d27be0e320e0c1c10232101447c41c182321db40e0902483434ffc06a879703411db63b68b61080b0464202476d81d6046458c8b5f0c1a284c3e783f107be117458288670d6607f4368876d110e28123b6cb5f0dee22bc45685d30ff21db43458b2a90cf2d7c432cc671b0d1f3e46a8b5f01d6046458c860d03fa234a3b9ceaf23dd179e40f88bb0666297c114c2290c4910164619024841b19a44818dd50c4a162c25f83270b220ccc74c410198163d52075cb3b020203aa0cfcc832269040608c8b19073e1dca075c1190e862c641068b5f01d60c549ef8101204a067c5ac8aef167609842f38ad68203455c4778c9908d606343c540eb82022cac5af87f91676067c5ac820d15de046458c8abd0f9e2b5c65f94930752200c0758b5b187a10c421990250f7e10145a4867917511f3e08c8b19078e2c142f3c5e71a751efe440914709ee219c3e087851aa9179e5af811916320f1c58283ef1d66361a176c4f7054313a48c385e684c31a1c1d595e8833f0984582810116561fcc150878d033d0a861308d3b160909861068aef02322c6459d8743078e2b5c17682610542109e1eb95b085cb26347aa42a1885232646738ddf08ce11940c682e30f1509861068aef02322c641e38ad716760bb4214810107ba119c0d986870756149c02a8db6841b2d7c08c8b19085e284c1068ad714c63bf2106cb5f02322c642178a13041a109c77a420d967627245b0419f918e067a0e9c5bd187904060808b5b0e862d7c3f1820d16b21de4150826103a62d82150cb5916b62d7c45f90ef16c1098608c88c3204a30f2106c10116b62d7c59d820d106a0984435886316c200145ae42619bf62cea106cdfb09be046458c820d157a0e8c3d8868502322c640f4821115ae31146838b61019e3202106c8070419074e3c68a1316ba1e8c6bf8d3d27e62fba0cfcb5902322c643a1901116b2284c5ae8eaf0f4634f46018eea8203074c59d8cb316b21a1437b811916322d7c080819f0de21efc55e83a3062a098415088c3160a40946ef846b10ee06cc3eb85390edd09861d18cb316b208641218f7b04c207d456b42a182322c645af82a11ada377c41b82e48f7f046458c8805047a230c58283c7207a2b5a150c8770f9d067e08c8b1916be32cc0808b590dee38345a486850a3a1d0c5098b6111f221245d98db515ae1acc13087710eda42c48a382430bda2c149eb819f1c820a820e9c11916322bbc59d8cb316b21efc5b081d316bd1efe5af81190b7a3c521c6cb49142656bc33491111d9909861308ce285e72cac337905d14262d6c5df8e530fd213dc66288b50c0a03bc3df821905e60e341d48abc8ee70bb456b46f782322c645af870919ce353417241c182322c641c8808507460e7c5b08abd15ae10241b181e9041e22fc719411983823f0408c4581909e47921f1c3af1ec50b8603d80790d0e2ea208cc11916be0b845b0858110722d741f18ad685c3072408c8bd311ea070443b82e114321044192827f09250b8647a82e116be070443b8d390ee6174c2f78b2b0ff2) (ReplayFast.packedGroup 6 0x569411c89a093672b8c1cf8b249343041c1d8838a8f7b1f8c3de45bda39216f24bbc387074e0eb4005495784024db247cd21b0f2a13a2462cae30d722b62272c63928f21392454d3ad02451d26588937316e51cf68f78e7b160d16162c292d48e732df45b98b7f168e1a9c48345bd81b603322d1c4a913b51616965859f0e7243d49329135243d145e7f088ec89931c3435a8d8284a309444bb439d873a125223dc8c50109118e38b8a6a803f007c59a43db836e28fa1e3d15708d6326490c878a84ef09dc5ef429389920a4a123c517048d0d865708b7b16a62dc4300958e85f32c5435a8b1a85c70be496483d4811b168c0464213959e2b449618aae823323c46314101873e44fa075c1f5225634a41aa816b08f10216075808516b903ae0808ad705c62d8408c8b1901d62d5c50983ef073e37c446986cf0d9a211c3a28375243610c41094085810a2a0a19cc90906665182179c22b03ae004468842e591ba2e62080c085160a230c08041d3817233ba080c1191632040457783990b7a03ac5ab8a1316c2074c59d83610ce635146c693bd228a0b9446a83f119ee32641e341d381d62d5c08c8b19020216f45b081d315de0e640428b05142603a496a92cb0d66167c89a847b0e7207a455e8c1f11de23541f8941113da012c6c34101810a2c141d582f322ba0b8c5b08101067256c2080c2e316c20eac0428b0505e645742bd878d02322c640808abd074603ac5ab8a1316760d84339845f1a8a4ef45a48519084a444425d91e911de0f1e53b89ed27be2e82179c085160a230c0808abd16b21fd41d58085160a2d849048d8682030eac1b680eb16ae046458c8101041e2d64171921b05ca183414d8d9d11de109428c8e5f05e62d22172c73d16c10b8e0428c5082030eac87a8363010a2c1407583d7081257245b0408581d6046458c83c715ae02145b0810107320e8c5778abd19ce1c2478881071b7e19846578219117e13b45ad87c316b904060428b6102322c640758b57078e2b5c08086730cee19b459d8b2b053651e455e86f9082e56c46e88aee82030b8c08c8b1901d62d5c1e38ad7010a2d842148a130e922cec9de8ddf19ce3244080800d15de0eac2c281b70fde15ec159846507b60b9419342b3885224442318c9506ea0acc84147ef8756105c85b90888b0b119c235875707ae0f6c1ee87ef06ca0c9c06785850c5104065ac80eb02322c645ab8ce71e221c242148c911bbe0b8c9de83c715ae02145b0800d15de041c6df88a9075604045ad88af8486298463580dc915336fc10c8107195e2d6c6208e38801b326419a80bd001a170a3a4c08516c2046458c80eb16ae0f1c56b84290c1a339c6488f111b3a49946e88abc85c7046458c842911de046458c80eb16ae229c1ed86b3078e2b5c2148a131e221c6438b87491bbe11ac1718533102e4b5459d48a7885241b4673408582322c6421480eb16ae02141ef909b11dd216e3fd82668f2722d43c986248f730a540c7474f8a12006a39ec0eb17c11ce60749378885b0b0c74c832710b61de40f7842c8e671ee4327442d903e22ea1bdc3330b21046608c8b5e84271cf438b8532838307d4a08411986f62d840758b57215603ac0e08f1116ae1c641bd8b6102322b5c8b88c871da207745828a1306ea14cc90088f883830dec5b0811915ae03ac042821316b610b40e0917116ae3b440ee8b05142623ac3ca87331d92327c5778f4f0eaa043401483c3114e22a455e8919184e00ac7b7473381d60dec5b0821316b610b40e0879502322b5c8b88b571da2284c39c873306ea1b343a7473981d62d5c64389b2885b0dec5b0811915ae10b4075837b0e7206143848b6102322b5c5ab8a13118e2d7439ec2f111d51ce638480eb0e721cf42d388af16b203ac1bd8b6102322b5c5ab8a1311de23ac17781dd21ee3ecc7688b0506ea14cc76488f991c22bba457c0eb0e7a173c1098b5b0b4e02741bd870916c202145ab8a13249a4d04a8d8b2b16be08643ec8803021a369c47788eb157a05a40c586cd05de3a0c242473981d61ce243cc42523f50dee1bd8f508f0f1ccc5cd875486f703ac3848f1106f6084c5ad811915ae0e541d08aef157a08f408392bf252a19821bdc0eb0e123c441bd8d9902322b5c10980eb16ae1c5c38c832d11862c1400384391b5e3dd489d824f0a6613ec64a8c270e771cec0c7437b8232084c5ad8709038203ac7888b570e2e1c6445f8b5d10f222bc5ac837b15de0ab40058c5086f72cec08c8ad704262d6c38481c101d62d5c38b871914260cb489d853309f625041bd88b50f121e1c05787cb0b2a2366069936f05820d5a1bdc9a702322b5c1968b3b01d62d5c38b87190e26284c8d788bb0bfa22f407c837b12be23a48b648af9676046456b821316b603ac5ab8a130ef622bc46c8abd15de0cb489d88bb0a6622f40f78d6315162caa46cc11915ae084c5ad80eb16ae284c3bd88af157a00a49598b0516563f445558f2a915f1dec0fa87f526d21e749b79471113a02bc52f4879884a578447641c181d62d5c33981c11675219e11e8e69089a47ea432c925117513c63de87c10f0613f2109c21316c2230c278481b898a19dc3bc87dd0bc2358c0fa81f703de29e42968817259913c61098b6102322b5c582832f01d62d5c27888bf16ba3bbc445878111761eec6e78e2f1d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cee300866d1dba1e5490890cf205e349a0f5c60d0a3a21ec4768d4d0e120664706931f0ef620dc3cc951117da47940f582e71a6d28a636e8a2896570cfc1d0910881872dec0618b0c9633201c0a04b058bf628e2577c6b31aa21b8256bd25d29da0e2251dc7d72582356479c8d5c8e070eac8ae46e3a1f628ea2dec795152d12c636f86e300f9005e11e801688df10fc27440bb896202ea0bbd2cb09b219f496591c70b3e1c0c2378177041216f2244cd9f09123e5255ec3ab296601d2506c23d1d1921be1138f4285270b9c149483d89b21ea241dc803187d091e65987af01d2186c43795f92b9a283482087ef04121e941238f728fc320f441d83268f871c3430f40118a66269c3bd8be71a2200442518c470f861f846aa4ab7931a23b2553c7370e6a006a457c3ab0a320bfc6df81071c7e22ba541c4092b6106d60db81b5090929e65918cfd164125b64b68b529337006413080ac8fff2adc56387ff166925b65a8883916a9227e5a888371699007600e8b44910b21246348b1c90570f7c4678b231b6a2c721e4c8b9116e20ac1e486a087b7178433b810d07b648dc0da888489fb13f44cf89a30b2a0894254488589d211e469a47ad900e1eb21edc5e10eaa3c9c1ed47b581e61652323c3911db516260838b9d0c8e382a27cc2432a85137e2d6915525b224ca265c8ad0b1222c217fcdbf05fe14620dfc1dd11922bf2063c727296e394a009c885163e2e241c580131626031c27684f729e22c5a063cf1917120e2c06389db162d031e567838b17122e1c1d08885163e004c58981bf05b62c8c3f180c71afa375c0cb87be837f2c8c3f183bb1e1a2c5a063c8b51be9004e78c8b89110a0e2c1c88013018e06fc1dd8b16837f1a2c02981bf003618f427c84b50f6a132c26f9581162a07b496386248f6b18f458f8b230fc622d445c948f09be2c747f08cba89f317b42a9880709972c7c58e8a491645004e5c4838b0d163c644428b1f164613b4a788b17002613e426590e312d913e63218d928997004c26f8b1d096a2c8c4428b1f0ef21f8c567879d068622ea009c885163e2e2478c838b159e13b4a788b1709f21a2c0298b230fc6560458a85f900261de43da8785163a201c8718551096a174c310862511560afc2c7849880272c8c5c4838b002613b4a78948e8027221458f8b8907162b3c27694f12b022c5c58a85f909f21474501833306620d0c1a280130c4618944cd858b0996227c2778f33136525b6621919a80c3018453c431d92da0c724e0c02513811f5619887d48b571c4c2d548d7916e44ca163c445058d232e2fd88d6800b20e400247e78a4e0a6a3a0d5290fcd1a3e34787408e071a3c38147058d1e232a0acc68f0e090086347802082af1a3c0ab41518d1e0562042c15101091b9637280848dd31ba404246e78dce02122b4c56901091cde39b80848e5f1cbc042472d8e5a0212395c72b01091b8e37180848dc31b8404246df8dbe021236ec6dd01091cd639a80848acb1594042456d8ada0212464c8c9010929e62c58aa69487305452149c1875627023eac0030fa9209e1ca882689031a2469240818902020225ed02109790b1e1d782c6946f1afc5eb49f59f6628da271c3e713e9017602e84e280df01bc7c445e98d1217a21c1c3bd07050b3e1d682ce94d701e47af45bf8b7e17da52fc39f27f925be33e896e915322a45c14a5b8cea35aa2d8c6850b61155e2fd8556893300b424c44358b1a10d203ac3ab00e9152634585488fcf55f476a412d900e04b227ac7e709e9293e0188a5e947f00bc52d43e3889a0f8a093c689024d28be40292e2806b00bc01a4a13874e49d2418c803106126863428cf4922f201ca6a48c18766567a07ec80101f904464018110888f111ca9742c38df2437a0eac2c303a90bd628e956a8473134c87140c797123c641c589db162e08e4029888507220e1c21282f50512031c6428084910b0e445c48f19159e22147ee8f0111d9221644288c715f922160ee88bf16490e2e78c8b890722284c1cf8b1b07162c7c5918329162619dcacc81a92b322c5c11e91d71642345407781032526348c328432980a60ca2441cda7021a1b3c36691710f2a327c3ae41afa45e06bc4d0438b8716284c1cf8883164a373c79948838716284c1cf8b1b145e2c4c33b88cd03ba2bf44e788c92bb90e2e509839f163628bc58986770fd22e241c8870903523e540838b150cc213b417c8883136623541a78623071622d470b4883945e1c24509839f03522e24083866109da2c4c3f48c471e650be658a8b1b05f21b2404288c116491ac635880848bab17840dc894f12a2246402785d50a5a1d6caa78885122d19ae58d87e9162e06a4729866b01f60434442888303121d6a517ca13073e3c645c493ad035228ba51cc8c1010928be6c98b2294273c645c48391147202a45098ad100a60ca444a847c865320141944a1394722b545098a2e94732b6478c8b89275a3c645c48a3915a248bc78c8b890722041c68a847d0fd2109451f84ed188e2b7c631847a947f3c645c48239020e1984ace8c63010928e65c489a11e3128be56c8b89072218f40548a2f15ba28d678c8b8907223c044774a2f9ca603bc6984a139e322e2411e847d0c7a02a444acd9315c111fe3f484f7215e42ec449889508fd0ca611e8c231bd60ca472f49dba17a) (ReplayFast.packedGroup 6 0x13bc45f8bdc81974f541eb8f530082008c9b887f301962bc42f088b3117e357a065cb8927aa0f5c7a980410806008c9b8839122be016c8bc80b10d0e259c2628a390e3a22fca1040b1827229643b8405bab4a1a0461a40419cfe2bea011cf1717120e44029804101622bd4402802300b6120c03f402380463c5c0588af515160aac8bc8019100a01047a98af115962e2422d89171966259c065815511d61d443658889110e327c3ad40cb8826032a058c0411ea6008c5788f1715962e2444080b127aa201c0a089671bca036c8bc80a312422b942018afa81b73c5c0298b8907221a0c06d80a702fe05d206dc105037a520c0ce8737036102c63d98af10a3a27ec3c6877929f228442018ded01062bac16182ab1b25020e44087e30f7622ec6c985fd0bf217fc2db871909f901067a9802315e23c5c0298b89010606cc0de81c300822a2c3418af50fc6220405393d529f21de405880db096a1eec27680fd0a95036e78b804115163d4c5c48083037a070c57a8881014e036ca7c40fd8d06174c2f982c312ce19cc664865881633c5c0208a8b00462bc47a98b89010606f40e18af51102029ca7c93d50d06014c28480fd0a96170432f8113233e02c207ecf1700822a2c7a98b89010606f40e18af51102029ca7c84b501b722fc9f040b192ce247c51c40a78fc61a0c78b805317120e44403812d21c602c4276801b064633b4144404180460aac8bc8b89010606f47a98af11e2e475c5ee8d930081020e7a9802300b62bd4440808300b6036ca7c80a71e2e014c5c483910d063a3c09d80fd0502413c50e9417084a09da140cdb318b509de1268f5281fb0e4478b80530d0604ec5c48e8f00b6036ca7c80a71ea603f403e9417084a093645f8e7117b903f626d84cf1b66472206dc0a71e2e014c5c48391100e04b4ad180db0d063a3c05892ce81b73c5c403802315e2014c00c917905560504a3a85371acd016e0118f1715160aac8bc80191712036c276805b0ca21a248b540db9e2e2a2c402802300a60e4406d8689239e026ca7540db80463c5c545801915e245e440280530722259ca3a853701fa402a053c02315e23c5c0298b890722049c4b38673014e036c4028a8b22f251d402d8537201613b407ec54d01de12d41748e8a81b7008c5788f5329f22e5c51c40a797123c5c7a980530722201cad180a715ea10743f18881060e22c42e980db22f21a0c7478551020a1d3a06dc02315e22e2478b812712ce2b2ca5f892117ba22fc57d40a797123c5c0938f5300462bc4029839115163ac48bc853701fa036c05391d708f62f72119c7e3224506061c88f171712014c40395a31ea6125c20e88f71516217c8bc91d717b9056646381dd15c9029e0118af11e2e0e447708e8b0d0603bc82691788047008c2f682771e2e014c5c4868b00be07241c880a702b22a2c0828af500360c8c1404159814e3c5c5c4839104ee008c2f786950d16014c0e4813b00be05640c094f9100e08e4143820327e1060640287d282b33c5c029868b07222e240e49179004617bc02f80ef027613b429c8deb00fa039c0f68966814f3c5c5c4839104ee008c2f786950bda014c345805f0392056400d8105014e154c28d824c814f3c5c0298b890d16017c01185ed0722072413b85ef0d2a056400d81050276033c0c08805046e153c05384b509a2259c12d94750c49060678b805317121a2c02f80230bda0e440e482770bde1a540ac801b020a04ec067824d29f20c14871896704b651d46b0415980a6026411d8233239e53e40c091c8804709dc78b805317121a2c02f81c9072205640118099064608ec11991cf092a2bd48e488f5262e060628282388047014c345805f0392008c0d695a5239d008e3458053039204ec01189d10eea060447a8553049a53e41828db28aa71a2c0e48053151608dc28380a7239d05663458053039204ec02f85f515ea201454595c11bd615442a991cf0bb641a42e38c9d0302167c0ac84b08beb1a2c02981c902760a0419285db262e201caf58551050e154c03e8203095a036a2edc8f514321dda140c289092a201c47a931684ef1a2c1c88f1700a62e240e4813b00be06ac8e78a8b15ea176c14085510a96008c40387312b4a4c5c047832311ea4bac13b42819e2e2e241c885ef0bda006c191808f04ef0a2414088072be24c5c47a827680471a2c02989d10aa2152c0c0862f100e008c37545db9e2e014c34583911712072402f81ab239e2a2c57a85050a12195c8e4801b011e0c8c7498289040614e498b88f50ee901060208af48b373d346b885f902a613ec1ca80f3127230445fa8ed28a8f3e8c389866d0ff2178407d810d19fe451c6b88189173647fc3ad453792ce3c5c3a1838b0ba632ac2fb809b037a17cc2fa859b00a6176c38481ad1d1e14dc2a38de908f60c048f545db92ce19b431e85db25e62d622fbc7431956174c4b38f53072218f45a4873f0b821d5434693710bee166c6f486b11d2a1c4c5c0810c8eab1cfc2e089670ba61d0c6558b491e2e19b402985db92ce0e446f487130bb61d5435981b329521ac239fc9670ba61d0c6558b491e2e0e2c1c8863d0be617d400d873f00f6166c029832316ae352c2a381371d2a2d666f486b096af1d0c78b85f50be6201c6024b498cda18f43a180ef16920e541558d70969318f407790c31ae1)) (q (ReplayFast.packedGroup 6 0x55244fb819110da0e4409a909f0473231c56641358b0e174c0b786b315b2072457189f708b6106c51989bb0872373449786d50e1204d43b741f9857a292c18e8d2d098625d43bf81f90f3d06462f085c9116622246da86cf0d9a292c15e88d2813720d40118f1717120e441ca809b1c56217c4318f5303860644073812726e208cc93c8ad88323008c1ca809b10be2b8c41a827712cd04d657189f7046623bc56c868115aa1c9c75b40a780a63b847478eb127e2141c11c409b8136008c1ca8f6681373c5c053896701362c649b8409b8a3a3c5c011839503222f740538967013620d45c483911ea61fe409a8d3f15b104d60e48687026a21ac43485f10bb504d634381c915c653940028add10062ea419282d72aaa53ec246823709b2023c0d580df02690646053896700460e5441a8f17171238ac7a9812726e217240c88ad8814f008c1ca89f71e2e026c41a824f1712116c1c8860d014e38ac42f8f5302b6070c571824d26e2201c1408ad50cd20c14476424191922b32053c8ed1e2e09049b88807014d0906011839508722b341b8867504820ba456a424180460e545ee883517123d4c3fc85c915b207243408241115623ac2e987090bb653cc3b740a780460e5478b860d01362e241c88f5306a245e41408a8b037a070c0538adc86a319a40118395060b10e4566837105d3447c46442818d06014c14482bf0276006c140817f2b450afe08282898d063a3a13fc053100e472a0c0c32505ae5142096c5152a0e546c10c83810cc1026e04d883500462e241c883951ea604b40e1818126e208cc42f8f670b9108ce2f087f90e862b8c47b88b3060e36f20c0c12d00460e5404d883517123c5c09389670302217c6a28ae28303026c5c4812d1e2e070c7a98023072a1d0c41a8bdd29ca104c0c0830704662b745458eba825b3d4c0118395013620d478b8b8918e238ac5718bdd1ece001456e88030b924dc40298917025a56e403e409b80463c5c5c48391072a3d4c56c81c901361a1c0c88e2b17ba2ea419282d713a612320c8c0772899026e1c88b891e2e008c1ca8ad901362b8c41a896703222f7413bcc1b08f509be02988070bda1a2c7708f0b1d7109363fc88d322d20934456419192ce008c1ca839117123c5c56c809b15c607247a989f7049e116c408887b29ca0644120807d29e615ec2f589d126e21fe463386d31d664a1c126d201057a292a120c87b1e2e2e241c8832505ae09fc246409b90d2026a0c8c7091a99056640185150b2d026e04e809b13de1a52011c02315f1010666185e10cee27ec0d88ed122e223b438c88890dee1d72011c0231596010457d8e7102b22f7203fc8030d02488c79e82371791010612680239e2e2e241c884250322008c45f869514722f7403d86f510f601fc04840238082064401193710ff227ec78b824f1712116c57886770bc209046d3810d02d2062c0dc85d512a22bd448c88031a9a013c5ee852d10be40da120caf108b605d210bc84f06e906c633b89fb1105064657d8acb032207745728d4d118e2f72052cba901ce02920cec3ff08022ea20c8cafb159645c40ee81991e2e093c5c4845b03223e3418e8443131225ca0c8c8e915f62b2c0ee8ae500464dc43fc88ad118e4f02026c68119710106011937115962e241c893d50fe601347a9819d039206c42128491091a23d41838afb109243dc02088e911590316ad2856f2b25010657d88490fe627ec45985dd00821e541a7834d06820fdc489879b064e06440ca88b5018a26520d8cb89033a07247a9804d00464dc49ea87f31e2e06c447a9451060e0c9450c88e7106a22cc2e9937e83633d4c9ea8afb10922b2c7388bdd2286016a0cecf53009a008c9b893d50fe62b2c4fd8f17049e2e241c88af1033a09dc57d88ef10923ecc87b8ed10e322a04193419d884a178433b87f308b605d46d3810d036605a40c5848d060e22cc458884d109622243c341758e321c5c47488b1057e3e34095ce21063903f638686b9139d036e4648ae480b7231c572404d95f201341eb802326e24f543f98f17049e2e2440487b300b62bc433b85e10082100c6f68ae501b618f46438ec7216613a427d89151822013c296852b093e140206dcae500464dc45788b8908b645e4155810d01f6321c76390b30eb5016e9ea8b8900b62844208840311ea457c03f80db117e37143b340db9596008c9b88b8b12ce51d4801835101b501fe5c488f50392008c78b86810bb647543b885eb00361c241918c890c8d016e1eb804127a901361eb93d5009a3d4c0208af500464dc44fd8acb1712284402d915f0df22bc440d896680b72bd4011937113f62b2c03f917900b62bc440d8aeb117e3e3c94c8bdc80b72e2447a805a80ff2bd40119371117e33945ee405b9712072434087710e12364a026d3d5171201fc02d81c90099016e03f93d500b60136578802326e219dc02683d70fe62e247a985e1008214b450884b5098a2bac37c8639025618c202dd3d51e2e2e241c8805b064608ec141821702ea03f4323417581320274a8940fd97123c5c1918099013a0f5c47a847515f6090469e8bdc80b70f5c9ea8b8900b623d457d8e7f1ea5016e7a983d727aa01040118b8900fe3c5c02d917901fa191c13788bf1d1903f621280cb990a28e203fcf1717120e44ae0808100fe0c1c24180ca81b7) (ReplayFast.packedGroup 6 0x195464641518fb2565417a40cd80f221f431c84d501da3ad406681a702a1060e28d86f9139210ac1c8925901d256c429c82010c721354a0780cd0a6204c413581828a73146c37c80e90a6e272496a842b24b207a430d8a83024a18e425a8539163a4c64799453987462afc55d8f3f156514de26d8c768a3710ac20b95b08a131054679442b972649944e483910856141e47888ef0a0b06a41cc82aa8857102470441d38332483a06cc1d301b10cde215833689fb1be447a81c905b113469938e7116a10ffe20d89ba84a309441bc438187fa0f5401088c886df20042868818862f15ac5b54307a1ba024a145c28b09f63d0c4a080f8857f06f415f40818d12049c545880500a607240408d8485131a0c0298cd705110b8647a849522be43f42f78a1085b31a1c33d42a78d02133a141c803050620cc4638831107643a415342838f52164c141883b22810a0e34386351076039c5d44237a40223ac32088ec8407080c11b8282854b080c11b82a4853f0c941ff829f05b1021e4ba89bf062e021c14ec0890e510a1e98487c0818b22246c0407fa4023b246c088ea80d7480476488eb110e1d6a011c07f26e2008c1ca80c515b219dc0358acd07022b8c5c481ab88b603f446440c580460e540358acd06de0b841eb8f1717120e440e481ab12ce1a1c143848d06460a740629178853b008c1ca806b159a01fc9b8866f13262322143c4251e4615bc56a88ef049b1c7446441ab80460e540358acd07022b8c09a88c721c904d660d88c880ff008c1ca806b159a3c5c1b782e107ae2e241c88053100a2a2cae0807f15b207246c280a7053a4bcca0b83d5148a0a1c11b8e7c80ff3c5c1b78023072a2a2c0358acd218606ac475406b9e2e008c1ca836f087201fc9b88a8b15aa01ac6488ad880d7008c1ca8f1706de01fc9b88a8b15aa014c7a9806b12ce0e0457189f717120e440e4868b239e06147088eb680ff09341838f5300d6259c011839507022b8c17083e708722e241c887f900fe23bc36488cf1166479409a424d9ea601ac4b382e100460e541c08ae307d20f9c78b836f07ae27dc1278b8908b60e4403f86d10d92233c56c81c9091a0a749b887f9049a22244438a4b026a22ca14ec05315161a2ca4191ce814f072434580a680ff3d4c035896705c2008c1ca838115c60fa41f38f1708720dbc4fb88ef1b6a1c249ea916911da48041ba887708c6124456c807f22f101ae0118f17072a10e41b782e107ae01ac5c484d115b223b46e688771ece1c2414e8ad5190a11ea14ec687151615bc03f86590cb6133c289810523920c8c14e9255228220cc8398f8e89a33d4c011839507022b8c4fb920108c637321c0c023072a57141c08bb4892b23d4a2888e7064a28621b7c023072a408c5ca8add092a0dbc5ee449580460e547a98add1f6208e21b7c36f18f5078625489d509d21b246a282c503c2215c85484818eb623721b7c36f11d906b656681ab918e3d9a040d1cf035a06ac4d0807d09020204a0b42e1892a4f541708023072a3d4c7b388bf1cfe2b8a267d5a52b2512561708f1700460e5424a88032045125624a82e100460e544fb8f1700d62e2422d8391107a38b406f8f531ece408c44488bf196620ec57187a926e249e42708ad900fa19dc0ad81c30466213c4288ec90eb90b8624a8023072a01ac78b8b8905c21f6426795490d0e20f471684c301be2b8c8bf863485c31254267868717120724011839507222ed456688c315c623ac476917f0e1210943b785d31ea622c47c0830727aa1234170924e899f008c1ca8bb5159a133c4618ae2899f008c1ca8bb5159a233446a88c51191130e37886870c62138469c449580460e5424a8ae30702008c1ca849515c62ed4ae244978bc21f3c3f2449592ce235435f8023072a233423d954689233844727853284df09bc1404483887211d6477841d8e1a28e2209c7990f3e1dfc1608a3e882310fc220875c8803388c3cf4351a20e3f8a16bc5dd116506064448316813707240c0886c80d7026c9ea883500462e2422d8f1707220e547a989f705ae0d445718ef315162b540358ad9003202a46da88ef0d9e1b341b8843f08821e1c32688d3058222d45dd406b9516014c0e4868b1b0a473ca4181ad080201aca0b94a0880320143b8876f010217bca0b887486a30b5c04d8023072a3c5c7a98b89117e2f741a88ad903921a2c0c0c8f5030221c42ce85da86a33c5c011839501364f543a18e711a9a0dbc0548a8b1c962b72182cfaf15990b5e0118395060a2b647a9937105ae20d41c085c8860b0b5c9b8809b00460e54aa48f171ea62e240e488f503020d441828381917e3d9a1a8ca1911ea176c535859d00f90c1678b8023072a27dc04d93d5106a093c5c4845b0cc61a1c340896715aa13142fc922d0f3e4ffc45588ad0576161c7c68a4a85af4dc4011839513ee3c5c04d95491ea64f5441a824f1712116c571819115b20b5c18286871b6a259c369824c860b0e445c48f1701363d4c011839515c6116c127883527aa55244fb937103222b640e482d7060a23ac4768bb50e121094566876f0b3a21d49279416860b01aca5088ed084a505a16bd3711ea63c5c011839511122b8c4fb809b2a924f5441a824f1712116c46888d302de07e445988351e2e008c1ca8f5315c6026c46988d1110e2e2422d824f27aa))) (q (q (ReplayFast.packedGroup 6 0x1d0c33d868d0c8e2c349f3854f0d124af2323c83710f6191a346cb0f1bbe4f74587854f0d131c245d7467baa124eda336cb7b26aa2b8400a8b0e8ccf12fc5e04657963a3f7c73a4651a7de39c2324c3c517d9191e47693df086618be45589071946131c64b462d8efa12620d4d4710351186e44f8b52897b43cc44e81a8841b1fb452f85f91112221ca388e4d018a13ec274820d01aa034c25e45ff9dba2d4a2fbc8bb28aa2ff2030c061154117d62ee858f1165032e45f80ca889719d42fc905d1ae2400c695844a8be717e40d145db898a17e48a393ff09d211e452945bd8e5e006a2d1c715116116763a18a9e8afb17ec26390c6879f131452d852d27fe177436b40f58e4e03d21e6c379117634847cc824f101d0d4e2d1889681971d0c00388c301962c845998b7b161a4dd45a193e711da4f7c95e8c9906a60f346188ac507460c542359157193e1e2a1e6cc9916424f7c47687f911de288ca488af71eea0cd48ba8533001a454c324866714ad0d4e5908a2316de13140da83cd0afa2b141d1831506a60f3a2bed59b16a10f3e64c93df153e14cc2fd86f327fe295a1e6c8ed292215f457b430f901622ea0dac4c519324f7c3fc85f91c9a4ffc312808b0a6613a423c89711fc6317480e88b714d2202a065c2470e86230c0da830f01950c0e401957d055a0c0c50643c9900604b402b8300861f21ec47584af02bb1c2485e40cb9646154c06588ed166a4f74448888f10ee18f40038b45161e289c591878d119a1674abe90f9074628e490c8a970de614cc4a689cd14de1194233830f02ba06ec42e83cf079a1b0441083c88b3b2c3c1e88af90afb0cd48ba800c81972d4c5918553019506d64618007036a122c43d8e7127de40cc9db41b5aaee230c0038b23144e2cd45878b4516e219d4262877b036a31fc6ef8843112228e42fd8a9727fe0c9a298cb3516f657445bb401faaee1e6c6b1801e8813102445d801f1ac60d2c80141a1834226f2204d5770f3607dc0f781b503522ccc62e8b4283533534738887b23ca06640d441b5aaca2d1208ccae915f22bdc8198aea81bf2d0c8568b4480e3200c6634007836a037c08c8acf11862bf40038b1b00e228e43868e5711d621dcabe84088947231c5904409917e14c21bdc33106f50f6600c8e49169506d606f88bf118606d421484750aa106d65838b0d161e05f643d81519bca28e208bc3ed08f101c646180710232037c08b8a39036a05444758e57201a3f820a8c11901be01c44618117147206d40be8e57201a22fc0a841b58e121c34706946516362d8c5838ad905f62d943bc88bb0d324a7a08bc11901be0e2c46180710a3a006451c81170a3614dc67593ef05f60bbc0da8afd162e0cbc21e8def0c0240bc45d84fb0ef2304478f41b585de23a46739219160637bc300902f21e6003c0da8b3a876343cc19c400f801e128c2be41b58ef20ce2038ca39118610ac08c80df07b20ec420481b5159e2bf445f92d32b3601c20dac11901be230c51c83d9076206d46a48afe836b046406f88c314720f641d886771a92156c79389ff16121fcc0da88bf161906d63ca88eb0b7a22744478327036a1aec3a844099cae0f661c5870d142e519458d8b63160e2b6417d83d9079a51a423381470d3224444058f2a876305f458d42fb8b3a2c6a11fcb1b19ee2bc2103c3b11b71079e3009244822f2b5438e855a81bf1024378842b04a619e454e8631173a29ec256801b01be08fc08b82fb0bb6029410381e68bb7102421581070de219e43188b9d095a2a7453d801b04a6037c11f8117089e382c0d785db199e203ca8945db983a176c32d432987620ca22edc7091b4517563d08e188a87150c2e3cc85187a2d3a284c39f0025105656a8adf1dda2b82204c8bf08561054204442b917e091a20ccf672b7d102645f86f1118623c408c84091f1e12d482080cf083213843438e57257a1c242b785f12a06196a20ccded00464bf49c0835707b252347388b20882f48cc6d24415918623c49d4949d2579102645f851f147106a61498bec8233046420b86f925aa10ac20c84150812142457e8b17162619bc4e48b1b035232447638d1f1cae11fc212925907562c7c94691d28a13046420b86f908564b544e48b8d0a120eac2048a390a3610942ce870d0b8e339c58145c79e8a37222cec429160d142608c840911e2105c37c92d5139214222c9cb2116362c5ca5f8b1e8aa710a45874543990a2d4a29bcedd11d61c345a5453182a2150c5b3451f8a6e14c458b45098a3628e2123c8c30a7228e20c1c8b90d4104661238a1d0dce1bc40c180e92b62142428f863d118604645788abf1ba22c1a28fc8c311e2146a123c8bf048d028628f80a082a31c3403841258fb20494a9d83a920be05445984551960e09746ef454f99ce3f74475454d8b3216fa123d5b1048d14e629c8b21162e3bb459145398a722d445a9853fa39a2c0a29cc71d190a339c9f38eed161d091e13982468a6f1c749d4453196a22bb48ef8b52848f176412385308a37318c6428b4a848f4b541238a390a363c3c3554531918628e44788119142e2d8c5b38b0715e21dec19a8dcd1a1a22ec39187210d3222441e984fb0522181a28dc70d0d55072e0e58b62885703a429b4419882e102443484e108310bd629f807c84d70e24612810f003636e429f80930c5a) (ReplayFast.packedGroup 6 0x1fb456f8f67294e2b542778f491ce22fb47218293a42207441e282b5052500765a1801d0baa2b4a0d1c1a3063f2dc45b78eed1699068e011831f0c22068a18fcb4515c20c7c5bd42cd917e0b320d1c30f24ae48040d1430f8bf62e9a0d1c1a3065a534445d85331016130c1878b3883472b4c56a80f503450c3e069879326dd03ce8599175087237345da8f75153e03140798645061d0b3627582cd0a3a08543d98015082a1746461953e882b008c30887ed0dc228e406f84150bf60cb42e846e195ee51d46af8acb0bab1dec79584bc8ba322ec7a48fdb02122d0c27ed147065a03d43f68d5b240251c43be84fb1822164478f80f303d913ae10a801516e22be49aa8ae1065a3d247b642cd917e0b32261c0f3223d068e5698ad50e3a068a166c015042a008c61b82cd0c2228e427580df0bf61b0443488bb1fb63bb40e9871d16de068c57b42cd96e22dec57c93552b1d085600388f5081e08541669061074e28bc0e48bde859b085401f8006842b001c45f840f002a23d410a9061074e28e416a90d514320b342478425098613ae477871d167255845a844c3aaee2d145b88b7b28e62cd216ac007074e4184736880f09f213aa10ac8bf002a085435986e11186037ca9f86ad0bf6296c38e8b28842b001c45f80151186435451c88351cda037c356871d0ba10056261801482f31abc43d84151dba27e4581401582f2001c47a86f1002a030483d844d1f0d030633c86310a9a421a00ac015018228e400386f1118622fc20a8125042a13f469c42158d0e026a092c9f90d5e2c246ee84ee802b030451c88bf11862dc45bd8b0f16a6005457040c182f228e400388bf11ea1bc486a9061106a07a416a80c1024a085471382530f362d345568b6c84a72d4c59a8e4916ed085600383a720c2338440784f9042905e6378800711ea175433c863104a6311427081790a8331c469c42538de2175433c8631096a001c47a88c3117e2314129889b0a5f19e42974253800e23d437888c31bda19e431884b504a6033c5b8854116ee48d42dfd363106a3d722a0c6f10cf218c400388f50a5f07243bb92eb0b7e14bc2a08596918b1bc496a85d491374e0444d93dd113f2ed457b4897aab62dc47758b7a8bab225c261c00709861a1c2ea8a92912f28e446188bf102a37b444f88c5112e37b446e40158c02005246ec891118b2c2458694191605227e6f68b7116f650645a94815902a001a44dc90710f64e7244bcaf713722d42448c87b1f5e02423f9cb3d2bc62d922d4c7f317a216a2446c59510fb24fc29980f91c6121d63608c09069521c6360810121e608a445d4101916e15f408090f30efa21ae24c879306b121a6308950b065a4d0c1a58af690cb2d0455c93532932297242fc3a904e121765e885fb0c4212fc87985a90fe5073e38685fb277a248c0e786210d361e5484b849d1a251f1e27489350ce629043ee87790f8e0c9ca3e9458907b2bac3398af087bb06dc1ee8466906345d454f48219d8e00320e7c6c7039d207e64a87f38bf61fca40ccb3d162a4684575473781ba0d9a1a5c737113a1deca38834a90131f2c17f8aa68697207c45d8333149e18941a593188fe7188c0a48fee817f402c6ad80bf01ed1f3e4618b0686e724941b947cb9b7e041c10c94770cc11cde63f8736800f22fc00347a19f5202ba2efc6c70bbe452a018c88711f100be018802d005e47144fb4611a0c627da2a8c8ff141d05f658a8673163505463088906800f05f40038fdd02a22c6a0bec7cb1186001c2a8817d11861e823e5c8c3000e2da42a984748f434f9c23a4611a2de544229fc6110aa250243d091d70a7d1e86993854f161d1e4656f8ead15b11e1e3f68a5f27be486c64394710a661f2c45e80ae8c233f74a0645bb8c2222ea114c333149e08a222cc88b181e0cec19e888d188e116421e85ba8eab14641d585888e7f2d349968edc8e6f227419346c18bf61b048a64733960233a459c473194f657da38ad13b13bd19fe5a1877b167d02c650c80b088572bd45a789b91615001e45f800681972c2c4fc8adc800f10ac46180cb0cfe001c06486f927ba1c543f18c3d11d64f9c3848dcb1b551cbe39590bc8e2b4f7458f8ddf16151be659185532579032633f88010191113e917844f07751bde8aa871487631f8c1d846f5878a344208bc5ef09ba045a375c32d0cd255fc27387850b2203cc39942478bf61c746c990db1c22393447793df048d0dee27d837b181d1b9e90c909727be3552346c9db15651a264ed8f188cbb06643c846578e56196230ec61d0cae226cad246578c3a33446a0461d8a1a3ce432b45a58cfe1f640648b848b472c3c5138af919360cd48ba88648adb06ec77d456188d6332c23341db83b608b2263c4cb0b4512ae29984e906ea11e42638dac8673187476e93df228e14cc4d384fb0ef217e487988bb06720dec25f84ab0f32160c2b04423a6de108a216c58d0b1e35a21d8c669273218742fc8e1127be14cc27d837b11763a643c28a530b2a4dbc5e8858f0859045e2b685a481d713a40758d55127a045c8da43778c860ec2123c4a9001e0dda003c8bf0196001c4618647048d195ead28bae8c8f195c33f86470fb22e14aad87ed197214345d79165161e197438480ed217d191e3238b151fba2c845918a7915fa14743a18e71216610f431746478a3a)) (q (ReplayFast.packedGroup 6 0xb565a28b7b16ee2c3c57085fb1c050ad60ff836d000e22fc9ee8a391186093c1d68ef1056a0c1418f85fb12860b5495e8709084a0e2434a83c916a2519c19d43c99d6a043c30a801a8677303c16a8b4e863f4f745c88b4316824d4c5698d93065e1c8439188bb0d2e2f14859882d05223552182c007075a2d145bd8b77004e578a16ac71d223e33ec47942b5961e2b345868b0b16021f8c3c08d930bf622ec390872306622f1475192bc83ff0aec0ff4039803a22fc0a193dd1472230c00a81db0bf600e415a82bb1bda0b545da8af7181e2bd216ad37d16190aee003840f21990ad69ee9347113e0a3c2fd8c0912860c7c7d787090ff62bd484e845909da3b9c5cf428f95f22dec5bb87db158d076e5a28b41280a30f20a2c4fb0a6616441ba86bd17a1029e1dc80a68287001c00e8143028a051e9dd80c91dad05160a187b3003a28e446188bf002a03240a3833f1c52008c0a2906305261ab42fd86c10e421c8c45d81db216613ec2748c2700c22bdc574887b1f3639c43c487e10b224dbc3fc86f3115a0aec3b541db9c5217ec45d833f00462c345728f9b0f1244ec0ed4145867e008c7148af9028a2c3a096c4390bf61ecc7cd8dd31b5e348409683c9114207a416d8422828b2d142fd8b7b028a2fca0a3c01d028622fc51c88c3002a051c15a828f0bf60a4a15acadf060a2b2a147c01d028622fc064863d1472230c00a828f0ffe0a4c3568c090e421c8c15a82d5063e1e5c57b8ae910f655ec73886f30ed50c7e5628faf15610b565868ae515fe2acc43d957b24021bcc24242b5800e056c9ff8ea118e212d4a4a41479472230c45f8b4515f22dec5878ae10bf60cd41478ac7073622ec0a2c439194e3dd407783350c7a0ad4479881d0d4605140a385c2856b1c2450a428f9ee2001a0a1c007003a28e446188bf002a0c3c06f8039277607fc1478179144e2d4c5bd8b0f158e0cbc38e8f2b1cd61b047da85570f1224341ba81430ab2208c3db83d2851f05e457041ff800e23d42079061074e08445ef81c71d4100e600a801d117e28e406f830f11860ad45138af916a62dec58781ff072a1c7421c832d1ba639ac360855711e64b5c2618039111e0f8414742b59472230c45f82158d5a1c745a88891160507fe0038ee515c1007645f801c807700ec31241db8a66260c2758594824b2be457081ff16ed018654481db1b5d00ee55080d31329007601d836d00c218f400a8743000e116c00e8b3f16e23f7c5b7821515b604945c28e2716da1eec6c985b7178a39c41758199131e346c4994125803a085456d8b7116de00ec03080071ce210944708124842b00745b78b711fbe005459f8a1b007601840038a391186531c2fd8b09019e08545c28e2716da189445d87bb1b260cec19e85b7093616543db8e70842b001ca6380cf15de353486a8709175e0b5200ec03b00c218f400a80070e86085418f801d056a389c582800703a22b7c79588e116190ad600387430c7a0c7c00e8b05000e074456f82b5097a2cca15ad003019e07241d781072b3608ba0e8c87b09de241ca888e711a9a2fb47a481d105ce0ad41e289aa803b1fb45a19509003a175449895111ce2353458085ad0d2e066421d8932863f001c51c94c720c2033c0f484ef168617ec8018f091665085601d8015168a2c14324403b802a10545c28e2727ba0854678803b167e2bcc5b68b6f1816373c3dd8bc5033216dc1b9403b802a105410a87431472230c149939b257a1c8c18f8439216600ea20ac4150ba113ae003845b119a034c9b7835705820fea20ac015042a13ac011861100c21d0c20a88b911861ab414987090bf62ebc08c80f32ae517565a18ad3029e4c4220ac2150fda005427580230c2201843a1801d118637b47a48adf15ee2c34a6880f324ae105201ec8bb0a6613a427d880b154200f49b744eb918654fc00a88c31472085403082930bf628e435687230e421fb4003840f082a0e44275877b15ee0e6c56285c79cda1252275c007081e22eca5683630d6607a49f290d4882b1ab43848743063e42cc27d803b08723dd45da8c27066a03bc43b8d41079900ee3f68af71abe00ec43d862e863f1fb45868ae510f620dc81992010c5d0a4e5a194051ce108565b88af916f61dec00a8b45147217ec4618ba3161d068e3ec93212aed018645f8061002a4f740d18215063e105456d8adf294e2b7456a84eb09de3d247388bed19b20a4a20ace27170a105439f8a38882b10541878a38882b3cac20493be863f2dc49aa8648859b026c1704215834601849ee8b85000e28e483081e91dba1cfc30d8bfb169d068e0308e27170a005410a9585059a0c7c37081a314710c7e59f8af32afe2d32166cadb09d6105210ac061002a1d0c0038a3927ba2e1410a873f1dba3b7c2e3809124022d4430d8441206618ba10ad3dd007e14c2030c8bf14720c7c00a8215059a17544618a39061e018432245d58baa2dc22ffc36d08b61c749088c850f2a10944c791fb13f116e65a9871d168a17fc64290db1ae60bbc2dc819506a519260038b7b1e920ebc01340618fda00742a884bd00c1191656f8f6709d62b347a486491ce11756461866c824b47ec09244eb95a617e456a44bd800e28bc4618124881320dc25e40618fda10247a488bb1666131452d900327fe034c4ca8060881322dc1978408882b) (q (ReplayFast.packedGroup 6 0x221ca8b810d1b4e23bc0c581690eb50cee00588bf11861abc7568b06863f182c6aa4305889a2b5a148c8bf00220a441828cb31ff90c1618282910e1a22fc01c836d002a001c22d84751a9a321c3c88795166627e44c78c9f02190c16148870d117e00e400882c3986223aa148c8bf0072004400a800715b20a444fc87ce8523097429b8b6706da116c12783ad16320c0cab18b6524ae23ac3c08c3d03321094a0d8dab1d6a0bac6aa84ed1ec2263c148855480bf2194575402796622ba47d88afe803f13ec30389328023001c02f801f16e20ebc0138011081e418445f95b103d22dec5a2877b1ac62cd403682c326aa22ea170ce11056b112c3db4011803e0044065c8c324a5004600a801f16d2017c1b6824f117e032c5bd8b71170a4f745bb93251ffa4af48f5912505d6066400881d71aa9032e00f8015056a2da200fc05f002a001c06583a7117e007c5b78d4d1ce2295498f401f800e032c207805f2b6222fc83081e9298e033c1b68015003e147403688c3058600642778b6716862c345a887131c22364c3ca8ec702a50b0e8068248803f048c277801f1685092617f82491b7d0aee2268f628197017c00a8007117e032c15d8fdf16de0c14584800b05c22e145b682c3020e0ae46f28aa71cca1982182c8e12b210aee06588bf00be0db400a80070576002c12782e127ba389c16a8de521663b1c64391eb09f612a43899329184e26b45a882f31c950b5608382b91bca2a9c7ca82d485c3566c43c88ef1922134215dc8bf05c2230c15d86ae85c3032c45f800700be005417093dd11862c3441b85c915fe23ac3849085288d0b86014959b161a511c6a640cb917e017c00a8b6316ce09748c68ad90ef644ac55f88c3160e5194170959b0df619f434180ca85c3285c5a584ef1e9207bc30186050b2a451c3db88ec85b3041c5e782bf05721d3a16ac1071c16198434184ed149219c45a042cd90f223ba161c88113090aee9d084ee856b11d4212805f23f6001a145c3c11ce10a0619a87791c5e22ec8d785fd051503fe07f8b52824b2b8457c801916a614dc30081251c9e30843d9882706a509ee2f08174803f2ccc00f88b52005085644684e9130213aa0ffc6730e1a07fa01ed4d1065a48043f687210afa1b042fd803c80bf005446188bf2a7e017c46188bf002a1ab400e8c870e1a085457b8ae51ce205444d387b6842b005446188bf003a1ab438c870d190e480425489ad02a2120c58641ff8d6a3b2440f807e83972afc5628d4d10f654444838837190e1c342e48bf0838b3ec46d78f75066a10e439d41a985262d120d1c837113a06a20bccb091602317457f40cb975a072a060c63d01372ed4006c439001901be402806e807322fc01c405f95f22da42418b0e8073005446186ad083a00768478b06802b00543318007003a00e402f809b01960ebc2c48f868137017c00a8663003a00e40038ef1180e0eec056405f802a198c00e8039000e28e447a88c3117e017c0e4809b018237b40bc80c9268e27e45f285fb038905e668789f917ca19d456840c18182001a058cb450cea2cd204dc21501c1017e00a8663003a00e400388f5057607241dc809b01621ddc3b8805f0b82201c14040b1800e457c46f849480bf001c1dc81c9057600e447a87770ee229ac2e08c710be2398497587b104f6335c02f409b800e0ee40e4866311ea02b463e8053016100e600388f50de231143188a6b09c2150200ec8bf003a001c47a80390136032c0e483af1c1e041c02a8763089a51bc7c192be8197005400388f503920ebcaeb88c317ca19a49d1409b802a068c85e80071de2569201cc01d002a198c00388f50de228e401c81c9075e35bc3b387770b8211343478099073900e600a86630de2001c47a81c901360b6469c401d917e00745c280150cc6001c47a8e2727ba00e406581c9274a23ac182870922be1dc2065cb7115f22dec5bb8e07158d03061da95d6807300e400e8e27002a198c00380c10046032c04d81ff05c20f5c2018c371bda16ec14940cb8cc6001c5a2867501360b8459a40c1802a198c003840f03fd00e600e93dd170a005433188c300724d1c14789f90182008c6f680cb15963de455740c18de2001c47a90d5106a22ac8c988ea8073005433180390de2001c47a80c1058628440ff4039917e00e200ec8bf003a005401c8179059a0b5446182b50d5e27e47d78aca860b21ec6a68e710e1210943ba84930ba626a216ac66316e22be45bd8b4515c21dec33a832d166a14345f98656859b001c47a83b50392575a0bcc01d0072005433186f1118618c425a8179059a4e0435789f925f50b36aad8b7116f62b1c6cb8ae082f31bc496a40399472230c10a8015000e2be45a9866f166a00fc1b0401d917e005400e8023007205e40d1863d118628e46f682b5052619d42fd82d5059a34ac05e8af685ab2a2c59742cd9caa22ea15acb09159a2c349c08b010fda183c20441ff800e026c24a41a38cc6001c16680ac82f3005401c8663000e23d43788a39118608542978630807300e40a1c0e1008b2d1433a8a8b166900e65b88b7b0ef60074331800711ea1bc431890d1096a033c01c81a315f22b8419685bf0f3100e6331800711ea01140e492eb14210076003840f0b8d005600e88bf02861c0451c88c3002a00e40ff82b505aa032c6c9815d02f1) (ReplayFast.packedGroup 6 0x13a044c8ed033219d40448f8d05d622c43de87c109ee2a3435f872882ff021c01e803306c20dcc01182b91655021e003803d170a00cc22d87430a3a05fc1b98a1b16e62dc45b681dd08d245c48b494a3187a0dd4475819913160b3c22183090c8253d424887c11162425c1118086859f02247c684c682ff001c01e803300462cac34581c905b2299c6c280531b5251fc07780cf0bf219a4ade862509da12d42a585ed0bde006c167807d02fe30621b9c007170a116c678804508ea0774334950128fe2384a7c832d08d243dc21194d122760b445bb884922d20dd452580c5115901160038b8519e2576c5bf8b79086e23b4aab88eb0ef2038c23081990b6e12ac1b98fd1131d00f6003803d16e60114abb8033165e11a45b89171143645a41ba81dd161210044708af324025344a7a80c50bae495c455855788f63aba200c00716e62cbc33a846916e245c450d916906ea07745848b4d0bf2484406283519dba232201ec045006600f40118b2b0052566cabb813503ba371ca5c8400826b001cabb80ad166e1a9c5bf8a7106a2400c2fb90f310962134316403d808a55dc0198415007a11d40ee80b11a1e212409a403d800e1ce459b8675007a11ea20ad57706da034c20a847503ba23846874415800e55dca388739166e1a9c43386750829034e0039577005e02b423a8b370d4e2dfc20e8a7116aa08a431285f71c22484485980d311c50116003803309fa01145b98b710aae2bcc234800716e6286c8b89169240253441ba849129ea03145a688eb0e420cea2abc51d0f660db42ab866920ed155e0038b7116e6286c28e874303ba11a48b88b0900522b04aad8541169a0cec30e9361183515062fc8e110dee3d6c20744fd804628bc5954045806613f42a0833b0bf6155c06a86bf1b6a289c0228423158d0356003851d14562dfc57d832d151622ec564904313f243fc4e18d2926de03545c74557800e187495993612ab64c8c09786191b6a3a7a2a0c00709fa19a49c980e11b6a1afc30c847b261d13f60198049067613f401e85a508e900f60038c090d8215f42fd921316fe2bec01e9257104e53441968dcd10ba13a445d88d7154113f6003833b0c3a4acc9b0955b183621d45be40498a3a1ecc2a084fd08ea43dc9a187ed009255fc5a944fd800e15445bf8b5509fa2bea2a0c54108ea0774aad87ed00522c3a2a0c00716fe29c40e88b7d145e07b64638a748067001c22d8ef315c627dc56d954915c221242a08ad1098a36d436886d3223231744fe8fe311a61dfc3be82c108260dd41938a33049e00cc4b490b30fe202dc05a829515aa35cc0f6830913ad1506003851d15b62b8c57088492a9227dc3a18db50d7e1b4436986130a822b2c19d8ad50cd2155690088d301ea384420784e9057a26bca5d4541800e2b8c56d8ae11092552430985410cd2403456a4541800e27dc57181d115be187456a8e1124223adc11c452faada048c1b0846903ba33c427586c9068a1e3c55588e115fd13ae4708b0688eb43dc024802f08e9012645b8048897b001c5b58ec914564cac2f98b548937053c1b443458d920d1431d4499918e1e8a24ac423157d012645a877f0efa01244354493800e509c5b5869f1592410ca388d2906aa185c9b4936f01aa1df4790899514860af424c4229800e2c440148afa815f001c45c88b7005e08a45b580af16f90d0e1a1879c89070fdc7e643bb988e342c60582eb121108a6a3888bb21ee11a411442b9820e0ae41dd425d800e2dcc0ee834b04b90d86ab680ad0906124c3bc956d08d233c41b090f30bf22aac5944493969e287c59885f9098a11a452d90030da2034c2fb89951b15120e0038a71166e1a9c5bc87790bed11d6a38836088b3001c3bc8a2b1592410c74b803686c343dc2348fd70bce0c9a161cb4715a60d840ee82c288471fd40fa947121ee11a48b9936f064e293c46d441d800e2dcc59b86a728e210560038ac92086378436c8bfd1ff62f0c87f858f058a1262207d2111d99070641381c11561102620988d2880709b446443e18c2209b21e4c72b0cb50da60ee8b0086c3001c5a38eaf167e19fc8958ab92ad2450c1f78b01029e2c521a5c8c716110cee3958bae8587231c580429194c62bf212ec007163a0da45b9421591922c220fbc03f024502be057834a839f223c47541c380162b32072c1d3131d032e3898e6f21b500ee3e28af2807322ec79080af007500561da81c301ca04ea008c5e1065a1fb42e488b31d96292c0fb82bd06a9001e00a80070022032c40a80391b1e531c83087ef019e082406e84d7138222fc51c80df0a6e15ac12e4167967a17ec5ed412d9eb61d5c543875b065a03540b38356819728e40088015052204b45b48b450e1a073c5bd82150586032a10ac6b50bf619cc3868ae1144e2be46e6832d277a374c7cd85a8839f00540968b6905222d1435a86731022073a096c01506760a440088015000e22fc0968c311bca30c41dc8b67167a17ec9dd8b65181e519431f8536825b22fc1488011000e04b47fe845b0e1a0d8402988071516037c71d8d4d16a104b601188bf049e0a44008801515e2285c5b3825d15b22cf419685370bf61fcc31e8a8b1006048c0968f9b1ba6495c360920122ea0852148c2910196001c148801516d21c340088b190012324c57c40ff8cfa03fa1b0c8eb1112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8447585b5029206ec6b2414983ea35ec1aa814911721a8a0afc85510a63b3c1e5897912ca2ad41188827058502e600381c1007200cc3068a2b0d3e2b248218b250e920ef490c816502be0b0405c81b703421c343a987510f2a19dc2f2416580ca16342c785830f3a471445a877f0efa3c943508949016e16420afc0071086083205cc007243228ac07182c107da401c6bd83550f3a02e40af816511720cc40c184670d3a1274218872117810b0600392191456291c193898d27b62a5a071c0071456068407141c180721ecc019860d08b6556c160802f043a3abc0ee81c104ba0b0e42a8ecf10a60f2c4bc831b078625941ba883f03ea08c412f89dd29a2086c46785330c0e1c8449142c186da116c01c87b300661834017821d1d9e3abc42a885303ba0f2c4b2897904ba08c60fa94110636097c3ea823084bb231c559421d800e2dfa106c8c716f906860b6816f06b9038e1ff86da8073001c3d980330c1a2b8c4fb8adb01c62b2c106824f15c208ac01c845b08f6106201cc22b1b6a2124469816f24021fb40d081910d9a3b2410e80390582242c731422b9b6a2124469816f24021fb492b86c304560dd410e9219007108ae6da86c3240221243f682c1057a35fc5dd88ad116a22dc3be9175007213ec4d3880b184e157c7cc837906fa23a4798421d86ea28cc4b08335087236bc89d887f0459083600380e315962b6c4fb8ae30066183455787f515c221246da813511a605bc10690111c2a33dc3a38aa2841b001c5718db5155e2124469816f13ee04d490087f503421d0c3668c871d92002c27d8a3313320b043fe8e62834305bc42480af116e1dec3bf9175007232544b58983136a1b54033829507f210e40c78f74821302bc23d810882ff10e48ba871481c7001c56d8ae30066183457088491b6a234c0b7817f0342038c0d1c00715c6212446987ed13ee00a456690b30346118c64389f511dd068e0038029159a42cc57183e708b6093c0b7884913ee2a8c4598a2f03f22b420d0c0070fda27dc571892f0d862b340148acf20224f7c90c8375007105fe00380330c1a2b8c4fb8adb15c22abc09a817f1192070a0bfc0070066183457189f715b62abc09a8db51092234c3f68743015e0424003860d15c627dc23d81359b6a2124469816f24ae24bc74486c3026a28cc19393df243213a209ac7ed05820c443cf88b310b6148c54240e391923f2a06ac8c715bd034e043898d1db902be0b7879b27e60b043b040878cde18046428edd242213cc1778352808b0cb48ba9201007314cc0628ca31f0100ce00380392902001c01c8b85006601145b9931d16c62b6c5b88b6d0ce614f42349169000e2dc45b988d114360dd410e899f29d24ef461e8c8729ea0bac7c680498fca13c2022c039006605fc02280490716008c0038b2b073e365429785ab05b251fa024c00702fe2e1423a86731b290116003803302fe00e45c28a2b16d62dfc5bc881b0ef22cdc07180450716008c59582d928fe29c436590f311760ccc5278342808b001c5b5867316fe28ac3c380448073001c161803300722b6c0038b73263a2d8c7f284991ae900e6003803302fe00e4024838b00462cac01481dd1ae901260038039006605fc02480af08ea1fb49838086809300e4019817f015e11d4aad957715160122057cb83024619cc5458a17092900e6019817f00720e2c0118b2b2b3628bc09a4039800e00cc5b5867316fe28ac0bf80390f0e2c9201cc007242600cc0bf947116d619cc5bf8a2b190e034c0578afb065a3b249008533117a00e406a86a6815f001c069803302fe2dac3399213082a1474959849314ea231c05740d3800e00cc5b5867302fe012425e80d282ff001c5718ad917b22b82019c00700662b4c59f8b47168a2ecc4248b1502fe2ee4895849b157105fe0038033168e2cfc5698b45176611543d9817f07420e540ee927082ff001c5a38ad317662c544248a0b0e8636d40ee834721ee234c58083f7029e2ae49d79173225650443b08375064e22d445b877d132a495c29989a5020334a42af803d816e1c8c3514033806600f412e8ada81d728141ba918919462a544b08785220608aa01ec0330e8600f40038b851de6142467880eb02022ecc8cd4101a1ee2c8c5bb91390ef2462451240eb800e2e14779850919e251c4aed8b7f16f201146ef88eb086e23b40d1877923ea46242178433067224cc07586e7049e1162043cdf1164500f6019803d010e0404aad95770fda2c8c513832907262be2080c0070a1211d433a8101176636d458995810a760cea080c66916462d4c05891910675021e0038033007a14243d98a2b24262dfc592947114be4f7c0438afb2a3e0cb47f694d119323a64274808b064e25944e1822c810f001c019850924262dfc592808716fa297c515874302fe068430e8b370cea017462e8aab02020e320d0c00727be28ac5aa9393041a384472685db11d622ac25484df2bcd05fe00380330a12484c5928b7f14be1d0c425817f0c3a566c59b8675083905fe003947114562d549c98a7110e206845474087a39a068a01ec00715c62b8442480331b6a1afc35482408067001c22d8743006600f45c2808702fe286c5b98b2f16e22db433a94a31b2611a40ee917122d223b41e1806907960dd40cc8919138a2644044844306121904a7a852b09ea) (ReplayFast.packedGroup 6 0x2be42480af15462d2c45a8f811166451c90888890255038e008847b0066183401c802f00220144080874301c6286c7ef812f2a622dbc73888c927de28bca9f412f800e4d8446888ab0b0e45c45f4937681c7001c9b0824f17661fb46da81dd04d245c49bb80af17d20d1c45b858716423e0445980e31112221c18e91751c410406080801108f504060038101007200bc028902722e20044019860d26c2559c3d182691da21b341e18069133226b40978b6f03d6066a097cc871da245c40e5815103ea504473194f70bc219dc38c93cc82030144008802f00721d0c23d8007204e45c4019860d26c24ddc3d1826907ee2fa4551858b115604bc7ef4059800e3d6c515845b11c22bec196917513ba3194299816b06ea02ac851403d918e00f2028c02f0022011623d803d800e2dcc5be92ff2b7654446a68e7105ce16cc682819919bd004601780390f6600cc306803d002201440228a1b16c61ae43868da7165e01bc5a685371112221c4978058808b2ecc3f688491b6a099c35c86c5142e2c6c8b88df306ea00a40228af080a3409c92b82671d9e45c40a4884920423a240288347064e040455f414984ce286c5b183750d721c346f28e7b018a228ca1c40519d120142008c007007a00bc01c8a2b16e6484c5b58de524ae1c3443b931311122df405c824f02922cdc6d3810d07b61aec35b8c9f164a13a423c82cd00222bea0a4c0070f661474ae78ea715f62d5468f80588173001c0f6405998c61c3430081831bdd00f6017803900b255dc0a481dd007a2cbc58488c70171016e11b88b0807b00f4127802f00b255dc0a48267007245c476781dd24ae1d0c019860d176621240289021068e02041ba8975063a22b406294d100b6128c57e405b81c60854433805a842b2c0c0148aec81c72c340148af6807b052401780592aee00e4019880f01c62ecc01e40e3805e016440795770292099c01c91711d9e495c0198a1b165e02e41938215169a15bc33c8be301c62bcca85920122ea13a210ac6010e3a19bc3ca821484cf213c10bc6c311a102e60038a1b16de4d847ef9377017235347388c4f250e1c8c7c68912807b45c476781dd24ae1d0c30688491b6a014481086c3068e0dd41938975007a0204080831d157622b42b7867917c6031407194d1156104064d2902103ea44aca088bc3116a22dc4ca810109d1020638e866f20ba020201ececf20420c9c4d28ac5025e07d489584b9282222d445b89950abe53dc01e8d288293001c02c8743007200cc59b8149042e2c941338b5518960a342178cf718c23802146c00716aa566c57d4267800e180438e866f1dba321432588772a3e13b49e24217800e00bc02c8b3703a205245b992570e8600e401981d316aa312c4338afb195a083621c89e111dd074e003845b14561c743378c8520ba447c212808101de0ef400b8f0483a3001c5b98b7d2a22353434b81d08293001c5b9802f00722b2453a91630419038e54e8f6b05190206300871d0cde3b7464290f303a61e5488f80c50f6a263a02cc743005e00e4019860d0a3a1a1402c880501c601440408149227a2c7450d802f00722d340c0c71d1d9e45c44699147042e27a2028c7ed00a1038e0038059100a00cc342808101c62d540a4c56f0a1a2f8a071c0071dba321443b95cf2a3d020602c88050101016628e8743005e00e4019860d204e27e492b80e31d9e45c402881492676016458e913d1d561b0c9ef94f482932c248b88ecf24ae14743a1845b118e001c50d8b6f26c23f7c6a68e7101720b3c391898e80a345c47679257176621246da90210d860f2c1ba83c312f226c44cc80511cc63e0445981f50301038e003802f204e495c28e8b731592410c07193df062a486427d900104cd038e0038b73005e409c01c8ac922c62df482189f900661a1430680e32a6a1b6488088b5116e12d469480cf02d618cc359914105620fec0a489810afe251479240e3800e28ac28e87431096213405580e3116e22e419684530f3a2bec24e861d1dd21a6a161c47b26ed0b060ee8b0e852323c430881dd0521097658d8af1085e1d1211fd397162500be0178039043a08c60ee88c9161d08569088c2129e9073e0ee8214824f11ec5bd41039192494a017c02f16e102e60038b731d9e234429a882729a21b0ca7a8721039d020601983b9024e361402980812b82040c2f4801a805f087401c81dd005e02e2092c5370032146c47484a7047d02e65878b2307de021e4639376805f087401c90f71d9e077405c8033005e289c5878b6900521ae438691ed1f662be4092879506ea53440378533166a19dc25d402f83ba00bc587957700524d0c19685a516a65064043402f8e860774019860d005e0d1c0e0cb0f036f231c5bd40878f6600cc5a98087166a0ee404041a18c021c7476e8c2124221e541a94183801e2cea05cc0b916e1059673d8b6281a719bc30080d303a632120afc1dd069502e601c803301720874aad87b30c1a234435c81dd20420d1c0af837f1565057e46886c520421b0c87b83cb12f225941938375176207d48958231282222d44ca94d118ca14cc05b872122ed0526003816b14560f2c4c38a8907f502e601c80330c1a070405c8eaf02921fd40ee825c8293214c42a87b303ba3b3c01783cb06ea0c9c4bc894f128a057c1f787451be2486421886b90a66)) (q (ReplayFast.packedGroup 6 0xfdc2dd468f85de08743f182e7072e15b40ba85ba8d131a2416a45738ae62c1a16ac36d08b6107c34782d503ba15cc46485b685ab107c2bb81ef043a16ec16a83f68d1f006433b82d90a950a46037868f18621a54470829123d64ca4993800521c11a561b6824f0d120b9c1778343039608743c08c3d0fc610ec21e812e8d1f01bc34a868e8d2f4cdc475932903324c9ca31827b16961efc27b8a988d2b231c3444551803215442348ca916962da448e8a3d22e20b3c207468f8aee0b9c6f2847a8d13093c22d86892ac607745878b0716162bfc61e827b1b251a2622d88071bb20b6433f447f8cde11fa33fc1dd0ce3179c583466d80320fdc14682ef08fe0b3232ec0191606511c57f847f818e11fa32dc6890045192e0118b2b0e161422324d0a91d8e0b42322c6b9167917de0ee8b0a8a6b0a342b58c84842f14d476785f7042d18fe65e8c848c7708f48f18e371c360e3a319cc8505190da61b48ad28c5f2b940ee8aca8c5b536c57f4389963e2c5c0f38b12821f043c22883888c370144299858d0b063254afe40d381a614d410b46198d7e4f4c642902d09c6235230bd44b063d18565858b0303ce2bfa302c60523dd183e146837f19090cce7088a2482db12c4358416987de2ec46f88535205a47d4726858f01161d844bc816d02d20d5c6b2833106661fac1dd460b96262c843f4878123121722302d01718162e82301c1dd16162acc37f8b0c8bfb0bbc166828d07b627ac1a145b39be216cc2d58b168bef209ca68898d20b213a210bcbcb042e0c9a2f9c8c9160d17c646481ca8bd317ec464436986d20bca2f3cb01039616ac58145e58ed6302a025ced1009508ce23d8b0c809714d40258233064d15ce38686b90ae6318a148c2ef07ee373c1a1425d8522179450b825c8bcb231c355870d1191176e23d8ade8bab11ec1a145d18dd21b9403e45c99816373c32e8d0a88df451c47d42f1931a3b8c27442339d920bc447588ed0e2e11ba003c00704650c5e003831682ef001c0bb45c7800e1c122e1c0071c891706003896c8b7f001c4d945bb800e399a2dbc0072a0116d600391dc8b67001c76045a9800e4a722d2c00710e5162600395ba8aff001c90f457d800e1fc22bcc007262515de00395da8adb001c9b24397800e0e5a2b5c0072a3d1586003919a8ab3001c4b7454b800e3cea29dc0070a7514f600388ca8a5f001c353452b800e29c227ac00713c913ce003947e82ab001c0aa44bd800e476a25cc0072a9912ae00391a4894b001caab449d800e35d224dc0072869125e00387de892b001c5f54493800e54ca23ac0072425116600389ca88a7001ca7c4423800e548a210c0072901107e0038d94883b001c9c94419800e4ad220ac0072261100600392b887ff001c99943f7800e4caa1f6c007260d0f6e0039384875b001c97f42cb800e0b2a1cfc00723790e560039360871b001c782411d800e0472085c00702150dfe00393ea86ef001c9b54373800e29d21b0c00708410d7600393508697001c5154343800e2df219cc00711ed0c7e0038afa8637001c5924309800e2b8a179c007168d0bbe0038b7885cf001c5b542cd800e2cda146c00716a907d6003841e83df001c5b941ed800e21b20e7c0071591072e0038b10834b21542bb41659d563a6a0afc00702ca2dca080cdf11762163c8168e4d23ea14cc27489b7129a215c031856c80df001c080806f16e600440af932d1c4e2dbc757819b91d6414c468415f800e01bc5b9815f15b50406003806f16e6073c56d406f800e01bc0088d951de604045bc8b7703ba3a2446495008203001c0088b8500de33c47798d9500661de48c481012336486c0cd94a511d623b4384932b1f2a547a0cdd0f71da229f2080c00700de00445c284610ef246247798d9508b6066ca528b7f11d623b4aab871909d212a44b989a302020ef44c7832d14ba22ec24b84a48203001c0378011170a1de48c484611b2a00cc3068ef303365294475871908921c4c6f28b7f0f7a23b49ac9501049e040421c831e8337001c5c28cf11b2a077487b8ed12a020b4438c8114830711ec5a841498cee00aa090d211024104be0038b79231213ec61384a9135a2df49c28e9d05e6342a080c00716f21de479588bb16220cb457d83ad2496086421b88c7270901be0038011006601bc7798007020218343a18b8519e20d1c0ee950121de06da080c0070c1a1d0c5c28cf1068e077470e950081c71f7423091390ef2516c0718c9f086645140d2856081c71f743bc918908c20b4404583f312f2517c46a40af80fe027e1f48a0080ff251c3ee8779231244e453e876b00e501be003801115c600cc0038b7900de19e45bf95db149215e4475406f800e2de43ee877908c228ac5aa8b7f2bb6292461e88eb03320dda028cd1914120c9a017c8b9067a484448484a90a663afc4d6809f0b29004601c801100a2073c0198039005e0044028810101c6093c3068bb30fda21246da81dd04d245c446983f700de02bc7d9819107960dd457f8b1312f200a418e8ae911661d1c03f40afa2e221243f68bb3049e37cc58d8aa300523e044598af11112221c18e94d11c4101be42488d307ee45c43f68bb3049e183428e880500de00640578fb307960f0c1ba832712f2266418e8e63116622b40f7874710ee0314477807f196a065457689630c99) (ReplayFast.packedGroup 6 0xf0c3008aff0dd605041b441e786da070400480370e86116c137412b849e070400480370e86116c15085f71bda1f8c0f3826f1d8645c4675902d22ea0a4444092010256132a150c74308b60db413785f6852f301c532426f8fc607748b88ceb1606451c4408c3d11d61c9c4c78f8d05d61ef43e088b709ee3b0c26341c1801200dc22d81c103ba45c46758b0b156609bc767826706ea0a5c6f68ae504462f544af8195212e4804299429784ce0dd44c5874308b60db4110c7e3110230f4475872308861d6411082cf207614843e0426f88f6180a0e0c009049e070413785f71bda116c1338ec303ba45c46758ae505231f8c440920100b509be01b81dd049e1a320f3cded0fc63b0c0ee917119d62b94900939b29a22204499858100b507062fb80c38012001423d80c280132ddc570800904dd06de34381c902930674163400995c22ddc01b8009004605246038b3503ba2c3c4708b5303ce23220a4cae1144e00dc3a18033170a2dc4306834703ba07020a0c68514e50026570814103ba2c3c51380090806053a06cc3b903920522004cae102820774587806f049e2ddc01b87430d0e29ccab18b3500122be476281e529a203645a9902d261a0a8206ccae115f253440f286870c1a0ee40e4824f1192425c052819d01161124a0b895d1276109406c4009961e116c1b688e100122d4c39285c9036d05065bb8ae1028209be16083bd158e116c37f81b6828300dc137802315c20504019864b16a62ddc5b887790522180414b8a2111760d0404342978c021de47954291806e09bc011814111922b840ee85b685131c9c493426f80de09bc13ecb5301c219bc58c8b3484df00dc03783b90392198c570826f014a077403d8077064a2c3c927848d084a4af4715829e84df0ee40e480b10293201c13782888283301c0588b350e1619bc5a94053809606da024c23915bd00de01b8049063e014c1848b2b039e0bbc10e832d04460df407787e30aee23ac3e0870918820fda024c053006e15dc1b988eb11c20fda01bc05308b600dc78b800b00922b6450b8ca916ca2da448e8af1157e489c4758c3d065a305c4ec8199087e3b0c3e08a95120a099c4994049809227dc8118b9515ba2b2c5708aaf1a8623ac61e82230e321c5c21f84fb0a6630447f882df028213c41ba85e1022b1b3c72e88d480933c5c08a81491102350c024414995ea2b0c19692011d86305c7648c8721562102024c7e3110230f447587190e2e3b448b882df028218443ae80691f1a0bac4d1804882831c5c38c88810cee1d2c3ac817509f6263c1118c1109e1045678b8b77144e2be456387eb065a088c5ea8c171d86110421f8a9509f61d6c299827d12320dd4132814905c900de029800b006e2cac56e8ae1159a23841a2403780a6002c1b6845b022a2b6450b8ca916ca2da448e84eb157e23ac61e8b4b0e4e1c944c78f5b044240ec8b893990f82148401b8ec3059d04560a088e1022a09fe054889515b909ee1f69327139d045647080191da2116c02982bf22e209ec994811484f7321c3f188811b26350c16f8719141e2aec3ae80691eb608844d185e109e1050602992532956220461e8d43084a3e1c9d14083893e157a029c291004601bc127845b05b2014c1a5857706120b9c177821d0d1e0c7c3f18c3d059a0cb4220843f11d6201c38b81410a6605d4752814f0e8e1d2c5e880830f061652029c45b05220b641de802300de093c02989f720462e5456c8add15c2350c475862f187a2b5416f817504f6174c3a38ad104fe234446a868314e612d4494816b0c522b4a029c45b05220b6419c80230772093c0298a1719522d945b4891d15e230f4196843f084a3b0c8b8805b0af60a5c265405b86ea292c02d405388b60a4416c80230c5e1844768805306f2053c2d58d450d921204576884f277a45c4900875c86f30a4422d82d900a6008c317861100de093c58c956306f20afe993811480a7008c3178611049e116c029956306f2120415f814e86f33b448b88c8706f22bd49008ec90eb60b944204379910230f46c982df04f6104457442bf804601bc30695631da218443c68b77166a2be4892832d1d92079427d84e90eb624644cc804f057e0b943ae84cd07ea1d1c46a40d995f20cb4011806f0f1a03641bc936318ca089c1fa81fa857f273c48786b307ea265c8204053804618bc768861100de116c40380530d0629cc15f814f0d9223549de83f5090245a43ae8b9b05b61d5c00d85d32b69120601186c911aa0fd425d93bd1a8a3b44308806f0f1a2ddc57c804b03ca12045d0462f80de093c22d86630ce619dc0a78a732ac62cc459a8881187a23ac3a5817485b318bc16c869b871a1a262b682ee8c5f2b745658ae11f622b3216cc2851bda008c16c862f03ba18445858b0f0fc6220461e8ec305be45c420842d9804601bc331867705b229cc1a7c1dd15fd0b660ee957485ab2c249e48b0685230b641488ad915ba2b8416a83458152364a16acae113ee238453f8acc85230b641b6824f08b60b5434483bd11c20a4450b8ca916962d945b4891d1b261a5c39387250a3a2c648b89337029e263c23482ce85230b6434488e105aa0a441b6824f08b60d14ab18697118e4f721a2c01908b6147458c814f068a1b242d58b53141e2d3c46a8083069e28c216cc24f08b61a3c16682d90d2b))) (q (q (ReplayFast.packedGroup 6 0x3c01180091a863d9c51788c703850106007802300122cac01482850012003c0118b2b005213f4005801908b6012c0ee80fe801f002c00c800908b6004400789f715b22b840548ad51ca21e542d58ad319662b443fc810d193e051442888d3057a34d201bc8c9001218042ff400f80160064004801108b6003c01b88e500822da45788abf1f8a2d2c8b8832d240253447629147089214cc49d826f06ea2cf44278cb311a22cb42c585870bea14b412c825506b23cdc4af404191ca004408d8cb30ffe014c0ba80408237006413d8175022b2bb42d58aea806f002c00c81dd075e00dc5838b4b196e03bc174403780120ce400580110032003c01b81dd08b6012c08a80ff93fe03fa08ac00b003206aa025c45b029609ea01bc3af08b632cc400867f088a32dc1f1925d09f2503c1ce84d3023e046cadc8f02801f002c0ee80090022116c127800f022a239401b8b6915e22cb45a59171065a4804a6887f9228e3b0c045853312f20dd418e884f05ad00de00580090022077408a88e5001e093c22d804b02ea2ba43fc803681ff0064a23888315fd012e005801908b6002400881dd022a239457c827b161e4c9c5a98e4f009603fc1578b7b0d660a94739411586da00a4abe821523f22c1a007c00b0012004422d8cb3145e19fc0a788e5001e2da45788b4b04de4804248400f801600640048011145e239422d8cb30cfe053c0ee827b0b561b241378c87042a4ef45e8887c8017003c005811500462caca154115801e002c0ca8acd155e2b8456c89f70012004447095c715962b449008ec90cee17843fe8115028905d690094d102e906c628688011aae12cc3304195801e002c004801108b6065447295c70ffe014c8b88041240253447628175160e030c464404195e22ac457485e1036201047ad819902e9014e5b48af900a62b1c768832d182e3b2489d875d0d9a0b9425d875a832b002422d88e109d6494c55989ff0ff6403457f93f90bc2220c7ad871902e9003e004800f2b36008a007c00900221f440078ad9032a2b2a110c47b1ecd0656570824f0c7a1ecc5458ad10cee17843fc8ec9190e480427484fb122a30440278f5882eb45c47688145990e14cc855837480a7562c5b4400f80122a2c00887d108b60774472800f00a61fe45968ae915fe012c4638b3280a745c44728a8b049e00dca6888271d8a014c061d25704ce1212029cec522e2014c06185f2825745c41379169018a016a061cc870eba1d6c1724053951623249fc403795e22ba42f081b102ea0102007c00900221f4447281dd16d22be40298b0e8013030c1de8009043a0c240078b2b039e0bbc3f1834b006e116c2bb88eb0e1204ac146914713b2172406c412b8d02238418f8223050e257a061c00906e6003e00780090aee030c1a8828c81b3231c1a140c3801215dc061800f043a0bbc3f18309069600dc31e82b900460c7c61e88eb065a10940cc843f1d4a036416680e505e619d446484e724ae1b0444688d902890396340819d057d03660a080d88187002410e8033006e0c24037864b051a003c1778aad1191003e00481cb0186003c146821d05de00dc0728121871a30f2072c24f06da301c06a82cc81870024007828d05de07bc184832f043a15dc789808985de1f8c252864311d5003e01b8009043a0bbc15c8fb1063d00260448037001e008c56e8b2b05722d3c1b6800908b6030c14b81dd228e2c2c464871d0c0232143ca80e48187022401b8033170a2db4061860d15ba287c3a183471c39030e7238089811200240028adf118e02240618acc81ab1f8c0638e2f0f7d030e044800913ee24bc0448009000a176a044c0890186002406a8aad000a182206ac00f11c2008a044c0c3001e0e8401180370112035459581dd180e185206ac1dd0d19030e46480c281130774510400f801e2b74004812b000a0352007c29d011208845a7871d11d60a740448221169e1c743008a1f02560ef40048889110e099c8b88ecf0a8601a44208121032a268c329866f001e11ba110c08902560ef4037878d001200dc3a1845b053a07ee76787e304ce45c40028881187a2ab492b88eb0332283c1ba832707960f0c4c58533128a26944ae92011872089417582210c0e1ef40fd88b70f060d541ac855f119e3c92167ccff141d0a8644088eb033245c40f3826f06ea2ce4427902d1872263a0f3c88111d606644c581e708860baca1682ce8113002414e808905422bd4196826724ae3b0c8b8920129a22102044c03702560a7415083bd00121d0c22d80891d9e45c4133888124ae23ac39182df065a0794626848485bf27ec5588375053f262c110408980de093c76791710fc6099c1de878d0e86116c0028881187a495c47587090e460b644fd8af7131e0dd461c8759059e072434089bf106a174c044876f053e45040a742d9a2e20b6215fc67903920ee4a0b80a4852330f43f1888111d606648b8916908d20afc196843f189a24cc697829085b30cb46268290857f27ec13781e685432384095429d919204aa137d17122d211a41ba41e78332262c4df829d088504ae095800915ba001456f89f7159a0706497847a8257002401b81c1025607746758b0b15662c0c0f38ae5110227620f3c74308b60db4137412b838201bc0048037025617dc0f382671bda07742738ec322e233ac5818ae50e36) (ReplayFast.packedGroup 6 0xaec014c72d0bda274200bcad5001200a40198ad30222478c00b84ed26cd00a600493bb0c1a00240148acd15c227dc56d892f034636d2040c06b00460104003800908b613f45958029039204ac1608091016a11ec30080e70cde30840ee8b0913fe0202073c029069d02d60ee937716122c341a684ee812300241b681dd042901ce21e807280d7010405a806b13ee2b8456a871d11d624bc0d6406b816a01ac00480110082001c3a180e701ee024428e8cb322e22394041811e8123020c4fd809081ef039c03589f9016a001c0e480410e86002407b917101fe0b1c1eb91a7118e037a07fcecf13f24e8c4ff814b0c5a1c743ca819481ef0ebc00381c900120044659868700aa04e40778149274618b488f40e7816a001c0e4806b0012004402087b3144e2d4c929871d01ce2be407b8cb3166a19bc07f40e7875e32dc1f182c7249603bc92782431ae6503c5a28511191d02d603580090022010405a89f715c22b548a380db1596480472784e901ce2b4c528824081cf02d4570804115aa01ac8a380090022036c5658e4f240214cc4b58c95000e1a1c36e863525be039c0e68ba9056223245658ae11bda2b3421c8faf0f723dd206dcae1228e27dc0038009075e232456682891d6e056456940b580d601044fc80b5020605d48b888e501b64804762818b015a23240cad3a317ca4d24207418b81b63b1490094d111ca45c44fc80070d0e1b7431a8631019e12d463288c90ffe4e8c5598aff0c5a451c2998375109e177482a88b281b727e406d4175800e01ac00480410e8623240a593a2823f2bb4558825b15d61fec08f410380d6040a07bc32d16a6289c0709355168a120cabf80f51c3e44ec76640b580d627e400480110082001c3a1836d075e232492993a3156627fc3fd917102962bfc316815917ca4d241378469242224fc062840f11da3e343ac82eb04ca148c29086250c9e02d407b4159a4a61b7496f824308f60e1c4e986ae8297494c4fc8ab322e21fec4ff80110a3a32cc5f28669023f11a42a0406b8012004402080070392029c095806b13ee2b8456a8acb15a219bc8a392011c9e12a44d6811f04ce24bc7768c850986271a08fc06b15c200240208011000e0724053812b15962b5490091471c9e11244a584fb184e093c0e2824080d700240208011000e0724053812b023e01ac3088090825b0a9496f914110c620ea048c08304ce2bb45c5860122e23b3c048921106ea0312035c11f0012004400381c9014e04ac127845b00e2077430888c915fe1fe40354071814e1b7403892de8257200c014823d2afa04448f1902b1ee6541c2568f6b003616941b08c18823f002400887b3144e09f45a981dd161e00a457c823101ff085c0d040f9a576103a020c007001201041c8802301ca2cac47081470afa2b32072c009000e1f44019856f0609020e1968ec322e2239407f406b95ca2c04a6892011d8a04aa020c06b00120044003845b0106571c02089f715a2099c4978acd01962b4c2fd86bf1836469c33a81fd12510106041806b00a60102065c56f00423c8c07240418012001c00895c7019603e44fc826724ae45c476788e5008203fe90094d10185010676788e522e2106c4a58069135a2ba457586750bf61afc8d386230c42319c02040f981f203fc086814e82371a040ac82a6821b1afc2fd9257175609bc08640ff81fe1afc234826724ae23541f283f513fe0dd4086d20129a214ca07fca0b01f724bc58040f995160ee43408ae915d617ec35f86750c46319c46880cf15ee20d427f8f6b0505032e0038681001200442b780a5099e0ac416d80cb004227e45728ded13fe3b0c8ba80c281970c841dc880304765552041c0070d02014c00480110c7a195c1e485130a2a4724267809901062abc5658dd10481020e029800700120cec00886810cae144c1e491c90a2a133c04c87ff11ca072404182db01de01ac4fc80cb01b62324a68895f15fe2acc5f2826f018a14cc4758237145a095445840cb83920cec04188c91a1d02661dc88030646080a041c72b0d021b747c7854d0edd01ae029806b00120044003808324a600845a283e12b8e02c2010c681039232cc2b780a5033a015479184cf00ee0a6404c83d50042055c19595de8107001c340806b15c2002400883b91516056404180b107c22d12041c681039202940ee84cf088e2c3a035c23115c1014e0048011028e001a020cf250692020a003c0090082008c0088007063e0874173830908b6014c14683f71c9e321c90084fb18220304166810d01f601aa060c28d0f66147465982f30b863c7cabf40538c7a00240208023000e0c7c10e82e706121ecc22d8053059a19dc1cb87f9190e480476484fb123230447ac804f01821c346d3810d0d7601aa060c2e71d92321c90084fb128214cc31e845b01520bcc06080cb17a204b407c8e008197072c643834b102e1b1c0f88058815319f410685f080a7571c008404b9e3a3f040d84041800e0b9c10e8041059a1fe41cb800908b6321c3ac804b051a0fdc07d8c91021a062c3ad404bab3623841b94041800e0c2400484fd0012001c1738011201a32cc400828d01960bca007ce7b11a21afc59e400b999a282a003c00b008202a45708ad913ee003c1c8845b00962b446d3810d11de1b3436781b303162e6c42880068097002c0208ad515b2)) (q (ReplayFast.packedGroup 6 0x2d4c81693d31be21b4c5128e4d23ea1e2c5e64059800e27dc5ca8add159e2b848118ad31a0630f42189169222203aa010c0170012001c010805922e2019c50f8b1f16822b0c3a283ef29fa45a413783150ff628140628ca31161019e8b8836d0e8622043f18c3d00ce0fbc6f88bb118ae163c0308a052222328c01ad189220600d2033c00722e227e41b6874314062ad458a846904de0a7c3974059804200240ee8059089e2c2a02cc88102ba23aa01ac03521fd00860038b23002e2d1400491910e5d005e0048007002e0bbc10e8577187a1f8c475837f0e120084126828c804319e4463865909da12f200bc01715c22b740028adf000e2b3c61e84290471005e306836d00121d0c0038509002e016401083ef00ce45c46f88bb118ae163c0308b4f23c20604068406187de53f49ef88810fc601440308761062a05c2033c0070a1201bc3c68b77144e2d4c080888b11d61c740b44021800e01644fc80170a1201bc3c680090e862c7c591802103f628a202cc017000e142403780090282077401083ef1be2315c3598745084a0162030c0510ec23b0c45b83310f7a46246aa4059840e4b7a010c00706da2c7c1c4847b0c15005e00385090042005a004c00707160024020825d00a7001c2b586888083001c56e9233187a2b8201bc00724521d14591403196ce20e45b4400986da010401b86950012024428e805304fe001c1c58061260645c4040914719fe213c58d8a251679002613f860d000e0e2c00c80610012014c035806722e200c450b8b65163632a41ec8315220637c40b88aa28063001c6a187130bc63f84018890e8013001c1c5806f0a3a002450b8b6516d2247458d8ca9157e40b47f883151be205c42634009800e350c0048df11fc100de02080070716005c01b834b06120c6c17382ef043a15dc17981cf0fc630f447586730bbe10c421987170a6613a43d092c300b100de0838007014e00dc56c8ae12046084a01bc007071602649818071109e214401b8a17163632a45968b3d2206175c5124037800e558c01b917b11da23ac2128709071e423433040a78152408c05340a98132001c1c5930300e245c442780a9142e2c6c6548b3d220623ac2d68a24815300dc053c8eb0e12421201bc007006e3f8204cc007156a2afc6fc8ab8802f01bc7ca8709002e02642dd40179f2a367c2e58489199e009400b409980de001c82b86b311d623547f083ef204501061b68007071601bc127804100d6147458c8695012309fc0038061012216cc6a186c920e902462a88b3c8103350c490907480e3001c5b48b231bf22d12030c06116a501ae336827f00a6558c003801922e201848a3806700d6287c58f8b65265223e4487406b800e031c33593df0f7d019e5968e871661018600391711696283c58b8ed127be486c0a2405396ee4c9c59a847f16a501060038021245e1094476857719523f8481180379bf241d2010cf951b3e172c0d74017901a3e2a008c6df10c2045a004c6b320f9001e0048017061208740038391004613f459580e5059a4eec14681ef228e074c0224007802e087418480070e86002422d80110082073c4fc8021051a451c01b831f29a2480429989a700a61074179806100ce3214776808080c3018416640678ff60cb4a27898300d6019c216915509820fec459852d04b22772035c7fb289e26d41a583750dae0c440f8922d01563df2030c7fb051a0cb4a27914729a2480427d8c110a66260c274834b0f661474060805900ce10b426f83fb115622cc4ee88e904a10166521831106e9014e00b821d0082073c010828d228e0c2401b831f29a2480429989a7126e13ec4fc800900220d2c3068cb3059a19bc030871d190a3bb4261905d138e16440328f7e806f005c10e804100420a348a3830906e6014c20e803680a7005c0208373001200440db80068043005c10e8041039e014c18f9201061253443fd806124ae14cc01082f30bf627e41b9800900220d2c00381c90d02571c16680550cea1bcc3608375062207c402c8c6510b6097c2e980cf0a4608640998de7278e56ca030c017008223241b94021802e0104029831f06e600240088007004202a2020c0090022005c10e83090696001c3d9824f27760c7c1968041051a01ac20e82f31ab603d470892010a66022c4d3896500c2072c03880a711920b34642808189861bcc4e34071865a39ac3c48595045a5382035c017051a0024003821d277601ac6428eed071a04b41a1406b801201c40034041802e0c240048007043a00449dd831f065a032416687f929a2480402082f30cea01ac92b8bf309d2245417980c9059a18f4401824f06961a0408d804d0b2e013c04c90e909da14a40598343096e1e24446406b802e00240038011043a4eec18f92010612534431e8743153e23241c64041802e0024003801127760c7c33c820d0396032c464401780d6008c020845b010227dc5708ad5002e02440198ad322d2036c60d91a7125e15d2048cae113ee008c1c88007001202440db8acd125e0562048c0070d0e183457091090ff607244fb83910e862b6c424809100aa2b4409c866f01de36d4469911f0211024656d8007039227dc0048023072202445668cb724960f8c1638243249e503c26d85632a95024600480070722008c048894707061b1436182bb0b4e1dac64240918dba) (q (ReplayFast.packedGroup 6 0x5c2db801300662e1402c8b6313ce2bca02cccf100a702bc5b2870d271900ce00380332ada025c01dc6e521bd00ce00383b3002e11ec6788e27006600ea024d13b108101060b18e5a806f001c07492d50dd21b944604017802e0bbc0f782e70ef21f742308037005900e621b88ed043210944bb403783963b1c1b6824f025e00dc23d8d49063500de003847b18c61094ad04017802e00b2011c6b90f8500860118020805b001c12492588047001c91f8cf1074e11ec7578e270f4600cc4698b6d16c62dbc1f483e723121b342f2402196162acc37f8232802f008400380172ada33c41d4836d005a00dc01183d706ca004c18380391d5e389c019815e8073001c04b84d503be1134ad04037a7f215ca016c02d0026001c67883a9012e15ec23d8eaf1c4e00cc4698b6d16de0fa41f391890bc900ce003920916ea2d9ca2d8648805b001c1d48b09241208ca010c5b707be0084011c8d50d721b145b28a1700fe2d8a010c55723dd005e14d800680272c7c5018b1d15fa2c6c3ee89470c91002619f80078012001c0098309159e2b8400b80231e32566c56a9147146a4f7c72680210e3a12a456d89ad21620544024402ba7be103a00bc013002e2abc01688c7005500b60098ae1000e2b3c184855b1a663f2c4748f688057004c5708007159e0c248728f6723b1005e0098007001200e400b8ad5004248cc20b822111d900860038013001255f443b8edd119234ca00bc0090026001c01c880315c22b3c9ef830913ee18f400b923311da45147dd8c9911de21dca9487411bee4a2c0c28145018624ca00bc0130012001cabe804110ee34ca009c013043a00cc3fd81cf00420bcc003850900560a3420e852b063601bc00b831f006e55fa00bc009005a005a019c01300420bcc003850900560a3410e831b00660c7c196957f1fce3a648a3842f19f23fb410f80379fce00243d9914727be3fb48cb84fa80670db4009802105e6001c284802b051a1074295821d06360d2c03780091c9a451c9ef801709f61124299894112a600b40e783150066017401b8375085a177470a40379c9a0fac0f8846d21fe02fc0dd4033800e14240378013004200ac14682f3002e087418d83bd048e2322016c63b2af900ae009821d001200ac3fd87f9039e2a2c166402b802600ac18f8007063610bc196800900420bcc10e834b0a1201bc74c919d29a223b47f68877018a086478e83750fae0b3426085dd09da19d4292402b80260874004802b0ff61fe40e792b3059900ae1b6801300420bcc10e800706360d2c284806f00121ecc9ef80170082073c18a802d24ae4864274853309f624546138f6f00661b0401b83eb06ea1bcc0154037800e1424016801300420bcc18d9219043a4f7c92b84e9122a0db4004806f002e01040e783150f6613ec6138f6f00661b044a6846d00960b3426481ba806719d4015402d800e004c284806f1192005a010c0090026008418f80070a120874037831b085e3fb44768e71043221dc1a18f3d017100860038509002601bc010828d043a005c4648eed01b1008610e8017118e0d0c2a28d4c802f001c18d800903960dcc66d8dde802700844648013002e001c2848037144e48a43a24021802637b400388f1002e0fbc2848357005a1d12009c021002e00cc01b80128067001c284806f001232cc01080370066008400b80090f66289c5a98b350cde37c436280d303410106abe91e31c6e0ab2019c021006600de00b83ef000e142446a86c522e2315ca7e8035a7be030a019ca27000e14240048021002e0fbc46a86b90e8a2da421287308043001c28488c9002e0fbc0ee88d318ae2c3c41c874508f64f9a00bc0070bb2001c0048b23002e1fe458987fb06522ad200bc0071646005c0ee8afd006614ec63384a2802f001c2ec8007164614248b880211d86280c019826706ea01bc0048cb303ba2bf400b88b5006a2c5c11f8edd2422031201ac0070a12077457e806f06da2c8c0198267140600244638fdd06062c8447688eb156a3acc94381990616244a019c007037d0086003832f15fa22dc00bc8c9118e001c5918fdd164220e40cd4013a3222d12004c00700262e2400487430082014c00b802100662c7c5018ae71fc22c5401b89d927a611a416c40338042004c029804100121d0c01a83ef000e2e2444087e31a0630f401988eb11aa10bc21886d10da627ec1e18375120a2ec44ad86410f76440c0ea90fe806f001c5c48b1f15ce2c540ee810d0521005e010860d0026014c02080090e86005c0198035943e0e4c57a403387de001c5c487e31a0630f446a842f13f601844278bb08043004c0038b8900a601045138036802f004c0038b8900a6010458f8b2315ce145c0029345010611ea009c009000e005c009834b0b7e0c2418d82ef043a15dc17987e3187a23ac0cc8431004214ac146902d07624e641bd4021843a30f438484250fc6041c340838f211a197a009c0170012001c010865b08fa14240098ad513ee2e54570902315a6340c8169169140a23b2010c01706da0164010805900ce00243a1800722e200cc50f8b1f16822d3c8b48332806745c444087e3187a23ac01983ef1be22ec48fa8c570b1e0184888826f144a190401a4033987a1f8c0ee80330f1a001c5018b172b022c540fd92bb0541019e0048743000e2ddc5138b23168a) (ReplayFast.packedGroup 6 0x2c2c5878005046501be020800c80bb024c9d34041800e0ed433e95e8802722048fe400d801a004c02081cb0636377c307805c8083004c0208b6d163a2c2450d93ef00d730f463a808323de302c80b858f17410106009800d0082287c5858b1f04962d3c033c3df18ea019c04188a7128e47bc64288530ec10106009800d0ef21f74678945b2996010403780af0c9201ac14482d1214e020c58a406f96062bf49a48b01222239343348ecc8083001c00987dd0ef2532ca2d8cf1001a0104057864900d60a2416883e911aa1acc139806e810710a48a2406f96360bec8a2406b962e2d2c1ef842929fa1672020c00700261f743bc945b19e200345818afd1c9a0b441f988d50d661b3c1398b0680670cd44f888ba805f22ec69587dd0ef250cc19e921128b238bc1dd8667005d004e006801303de0bbc3ee87792312072c717828d051213ec1a58577043a4e6404488bb1a561012009c01300662db45848af3087230f45b8403380260034020842b008200cc009800d0ef21f74678945b299602bc03740418066004c22d800d0082287c5858af5169e2d0407a8335087216ac6ad80f30ef61c52020c033002600343bc87dd19e2516ca65918900d61d0c0378049051229f41f490a711aa0104575406f96062b940299349160203d461d406b8fba532c3bc945b19e200342db8649005900ce009800d006610ac01987dd19e202bc2db4033800e0164019404980c22bb2019c013001a16dc99f800d0146251c3ee8a41111611ec3248b6680270034009803316da2d3438e93f48067004c5b68b71000a11ec5b74013801a16dc0098a1f169e00cc5a086690bf230841448eb716ed00ce0198a1f007324bc5bb4033800e00cc91f87e72ad900ce00383a7241211ec5ba40138fba33c42db87dd002500b65a58b83167a28f407c4013815e44e43bc945b0c9200e2006c02d002600cc02488f1001a2db458e8b09143601ba006c02d0066012447880130b6e003450f806b163d00360168033009216dc47880130c7a1f74678894729960034324808100c2019c5734033805a004c31e82ef039607bc01982f3063e1de43a18335117617ec0304049805a18f4024874301062db45848a1b15e60034030c439066a01846e6408380921d0c01680130c7a020c50f8b0b16820264048892f04d90266003803f04f102465858af508720cd49c68061a2763264030408380921d0c01680130c7a1de43ee90ef19e2532c8c485b7015e02042d1843908a502065759405066a20c2038c009234e3be46e14053800e00fc6874049800e002422d802d002607dc0248b6d16c62c2450d8af3273a2cfc98e8e2f1d9229fc892888b03c22352024c02d0026014c5858b6515ea2d044a386c921523b247d984bb066a0122029c02d0c7a1de43ee8a412996516c8c485b700a619245788dc1066a01868ba8932805b00b40f782ef0fba1de400982f303960d2c717918900c20c6c1bf8ddf07b601c491a84bf08f617ec0398d2b0eda22ea038c00903de0bbc3ee8ddf07b6302c61e8779231238bc179834b202e11ec2fd80731a3234ac45d8533126a273419e859510b212fc03293f32359018600381ef05de15dc6a78436805b004c016806116da2c745848a1b27de01be59f8c3d18ea4514368860480d72d04033c3df18ea4514368894719ce377ca7e8d4708c900b6003802d0e8618f45c2806116da2c2450d8e2f16e2528c4978c3d11d6109421e8c731049018601680611616287c5bb892f0e5d01863ee8cf1005a1d0c89c85b7015e00e62ab87dd0ef2516c46888d3246a0fa45f484bf064e184c371402d8012004c01682ef039607bc17382f31c5e3b1c892803906360dfc1ee8d910f8d00e617781ef05ce0bcc48f803900bb11ec1ed402d8026017491f8cf100c2019c88e80070ef204fc429885529964624016813f160e0e7c57e957513da2a6a030c00900ba48fc678801308b601845b18b3f263a19cc30f87a30e1a11ea030c05d247e33c400985b70802251c01c8649015e11ec80a405d8026093c02e8067223a1f7409f911d1092019c678885500c1019e5b293d1288101860718afd0c922c6a02ec00700ba01b4ab6405d99e2004c2db841f084210046a290a91d8e44947178a7f0a6606945b8402d815e2022009c01300ba0bbc0e581cf005a185a00fc059000d005e33c86dd0c6a005c31840138026017417781ef0ef21f740e5834b0e8618f4717918900c20c7c19a8dcd1b5e45d445d8227003d018600381ef0fba1de48c481cb1c5e19e42e68061049e50fc1eb806706360dfc0fa94fd187a1194158831880cf019c022c04504390186003820b0402450417a400d80e602bc579800d273901762db805d170a33c40304067800e0ea433c8a9d1de2025cad2801b0dde033432c85eb0a1e121c1834061925e2ddc0578b7080bb001c00980598dba09ca00bc72b153a195c0b986b108f638942b280ba802718f400b80330026016491f8cf100ba2db4560944b15e501764a3805d16ca2bd49c68fb321523b1c19a913b0e2e121202ec9470c922afca258af080b3001c91f8cf116162b945598b07161224b4764912514fa1b3c46a83d707e63c6c57e403383960b9c18f838d104223b2009c0130b6e00cc003829b2ad900ce1ef801708b623c463a914519e247bc2328467202e163c1ba89108027))))) (q (q (q (ReplayFast.packedGroup 6 0xa401c80f528f6048401c80f500520b3c00b802d290a2124033402d807203d401482cf002e04fc469812f0e8613d4016833523de2c8c0798b1c81eb00e400680170a1a057c006850d0072005c014833b093a51ec54881548073001c01480f4802f00a400b814b030a3abc01c8647026500e60c2814b005200e20c2c14b002e00a4006947b01a61874090414b802e00340a581692ab606141348067005204bc46888d302de04fc3a1851d005647bc1f38ab5162e150458a402b80522bf45808b0326923d04015406780ce2c3a0c2c00d02d2052c00b80291b8e20ac167806710924fbc442406780522dc45918b530aa6019a0a5c0170052003419d947b223a04fc42483ec802f005c014947b0d6603ac0694017805200340b4947b0d6611ec75793771c6a005c29f86850c6212d444b89070ca1005e006847b2ab6005c82781eb096a225a014c00d029632cc0c28029106a003c06482cf031623420a5c007029600fa0c5c6bf02b1052e0068029030a20d4517955b11a21afc134814b02b106160038029001a11ec01f800703da200441a83a709f2124c99788d307ae0b220acc159160105d61f3816f02ea060643d8d4d1ce20f042ae417596862d442a08ac482e32dc45a2935516f6225c7a48d2b067a293a0b4c8050ebd058e3d19377093a4c741f6814d051646020afc00d01f62a4405940fb9602371c60d402380462c1c4978b68800302cc49780011ee900b628e8b0f1602371c5728b0316124d249e992bb0fda1552014c007001a00fc1da806d1b360aec0a580fb005a3abc01488d10d7e047c5058159925e2d12016c00710023efc98d87aa8053001c01f800d076a0aec0ac814b00da556c757937711a21acc08f826907ce00a41f69413029a42cc8eb802c82b31cd484240fb813a00348068f6b249a0b3c23d810302a2234435f80fa82a324bc6e3414b800e0ed415d850b1b3601b46598f1b24b20f5c2058f970ae24dda0a4c12108f504ce09088d0825f56048f7812a825b188446a93cf160104aea248b00824314ec35f8732823f001c5868ab316121fd4904411b8e7a39ec58d411790ee12ba08ac11515e1044600491a70d7e234416285fb15fa343c8888623083601a449d89ad146e035a086c00713c6203455e410981620392081c2cf168a03841364101800e2c0458186bf234e240448140ff86ea485a07cc6bf10a2234207bc6b30f4503d65fc947a81d709cc00340e799a6001a072ca2704da2d12071c9ff161e2c048b4807081b7001c0748c292729034ea3d82d50d722da458d90b116c5022631c84d9281d01460288c1b1601014646891ef0a7500ee293800680733abc46886b916361dcc583401180122c24a2d8a32801b0044006841505dd0036044800d143e00e4585400d81120044006878d01a601442148c3d144e00ea028c9ff161e1f8c61e82671a0610c402840d395fa280c4978b2281731d8c0474089802202245858b1f08f652c2044c01108f6022461e86f881134f9c0028553164501be00387d90fd61f8c65f8ac680d741d49db403b885201aa008c01105de00ec2bb821d187a3794475838d05ce1c74057828c807700440e582ef0aee08743f1803b11d630f4212838d08760164397828d0a5610746108a6d2732269c2ea87810dea303a02ccf8707ed00ee003805900220874177800d0242001c19c8577015211cc47583f700de00ec406808880ef001c1d38f0700ee11ca048c00724c6433200fc00703920ed434081388023007c0488011017202cc21c85428173004405c8091003e003406982cf125e2ddc5a986191689034e00383a71e0e11cc03d807727ba16c44cd88eb04a61c74507892e80ef138403d88610b620302008c01f002211ec9ee807707ae0bf2065c4dd1982032a03bc00d003e004400390cd257a0a3c21c8af5000a2bda008c0070172003400881c7081a52d423d800700ee0e9c95e84250e1e49b44124011800e003400f80910172031c239857b00220b3c23d80d1aac64f74298935f23d64af484f90a70ed638442e091e480231b7c00885ef019b4f7463689d08197001c10787ac818f098400340c1800e36843fb40b98122007c22d8019266e10e406080b90a6e03f465440c185564e6a05cc00701220ce400f800d015211cc05c82cf08f602fe8f59329264e001453f8b66817302e400340bb800e138426c87a500b902e627080b58dca3af2055c1e3158d024631e801f012201cc055809b016727ec4978af88157007c04880ab015f001c93382b91dad02ae05384251f0e10e49cd870d15e1029e4768c631951024631e801f014e1d0c030872f01222be4002847b15ed029e00f80a7000e00fc23d80828153001c1d38077081a521ca5a9080814f001c28c842508f64af2051c00724c6422204cc00724c642dc23940238012008a044c007074e3c1ca5984731a3a45843728c490ad219547b040838d4a4af2037c0070766083c1b3934d1aa61b94970826a803f002422d806f1606007c58093d30106306c2ba91a681072c0c041801f26922c04334921125764f4c22d85e713fe2c2c5878c3d00263b341ba920103cd007e5818b0b0112007c5568b0e81132c2ca2392e681072c2c3f18b0e80df27fc22d800d00de2c0404186bf234e306c2fd83d7058a022402980710b1a1882044c007074e52d412483628107) (ReplayFast.packedGroup 6 0x2c3c57f8b0d11a61fe4633816f022502c600388032b190206003883500f6003400083a718aa480c25888d307ae04a2019c05d08b6005c058803302a21afc8d388d1058a02040718811107202a407240e38d7e17ec5d5892f0051020668780e28067001c058801700020034a1487ff00ba116c01988d311a205bc23d811307ce00b40408a231f5e27ea040c00700ba005c000800d28521ffc058803311a2234c0b7847b08b6044c1f3802d00f61d0c8598293025a02040ba806115ed00b65138b7b168a4eac0168af90d5a1b44447819705e20c9a019c0b1001a01ec3a1805d0f6611ec9c493c10d5a2ed419a80611c9e00cc39295091d9633fc4098eb706a505d62fc840e81034ed403080810cea2ba2058c0170002003403d805d013611ec05888d311a20f5c3598128825b05bc0c04129800e0e9c1b1820904220aec0ca90d705921e942b29514822700245878b01161a076443d91fd291102c600b800100ba01ec00680bb271202c4054883910a242cc5118b43214e02bc2e0938f05123b32058ca2716f62d1442390a7064e0dd400383a7028e0aec2e085a705121edc55b40a9816220e49ba409b800e054435f85fb234e2eac1eb91b1019e370c058892f1a1d01ee00b805d0246116c0008339004601ec41a88d311a20e7c95183ed07ce1fe4859809b083238ac05481551b9a2ed46d78f7508720cd48f2819709f603146138c9512d60714096818e813721ec6a68e711d0234fc8f2843d142e3ada03dc45b00ba005c091802300f6026c468839f07da05547d7847b0831026e03d845b00ba005c091802308f600749c493c11a3e3b1c04d407b800e005c000800d28521ffc22d805d0246008c19c80a908f611cc2bd807b11a2234c0a6839f25460fb443d8d4d1ce234fc8f28a1709c5008e0a88c09004501ee00383a7057602746cd8339015211cc03d942908b611ec01893890eca3b1c1eb88cf055e46c41b190810e260824089812906b6170202ec00100ba001c1da86872bd102ee427884516f5017602e800108b60104049c019030a03f450b405d800e02ec000800d0126234446983d70d6605d400380d30b4213643d3805c81a73af400340bb800e0004006809311a2234c1eb86b301a602ec0bac20905b902ee00380bb1d79024e003883508f6034c04982092aa613849d38bf726ba007435693c10e26170410693888127001c41a80bb0f62084405a801d0d5a1c4c2e080930ba218e2049c007012632842b48cdc816b001c19c80a9016a11ca069c0070f561ea4108804989c2435a000c0011d5e005cabb937711a205bc13480491c6a057ca05848b10f63534306845923fa34fc4558691154501260008eaf11a2034c02481718d7e0542024c00101a6005cabb81630e864ddc22d801107ce3abc13488d10d6605bc1eb800d0f66062c0568191101e05c40ba8195035254fc8198048832b001c1d382bb1b36171439686b102e60d920c8c007049e01f45da88ed02321094946407d801255dc7578fdf2a12545ca2b807c83171d0c31e8061015e046608c953e830b0064011417fa166118a0bcd5771d5e2dbc5bd8b3303222d9a0afceaf11a638d40af83df16262c747c88b1482bf2c243bd81788267234435992d481d756c400340d3800e0004757813280233abc13487a311a605bc5868b090ef64fcc008400188f60004069947b0d661afc0758151941605620a5c6b301d504b610d829481e32ad46458abe80030004078800d08f620443d9812d01f503c623d881101e200a400380172aee04bc0a8813391a60f5c78d412f986609a2078c007002e03c4407800d074e13e4074939481e3000400b800d08f620443d9824f01e20214096c2cf125e16e2078c00d000203c4127847b102200a409680b3125e10e46428a0e825b002400687b313fe2c241158ae481e3001c6c480951de2025c44c8567106603c492c4001801a005c096880f01da11ec000812f01f503b600383a709f223f462f8ad7026603b2000c00d025a005c407847b102218340a58029001200044ff8b09026a2aca0a5c007074e13e447e939515ae024c099c899244504b60068017049e219c0968085025f11ec4088001005104b6006886708f6204401481170d6636d44688a1b02a1045e96a8006805300343d98029161d03d62fd8bab04d903ce35f8644810b371c00488d111a605bcabb8b0f15fe2c04584916900fb1314209404980920a2401491471d6e2cfc575833501e500a60148af880cf001c1da868103924dec00f402b800e14646df8243011e03740d34029866a05fa00bc00d002e32cc014806701ea3bdc090800d002e32cc01480f500ce0b3c77b867b0da600ac2a787090d662004042807d09261ac2042c0f5001a005c6598029022e0b3c0338ef70cf61b4c015853f0e861474469940b025e47bc0ba87fb156901f6003883508461eac26e84d304220824042807c822f001c03380170052003442f942911e220d44698e351ce2502a07ac00d002e00a403388010a1a0c0478e85cf0362045a033c00d002e32cc014847b00ce0c3c167812102b2234441a8fbf096a04b4ac08fff0255019e23d800d002e2004659850d1e3a1f4c7b5806701ea0dbc7e988352846003a07ac0071e3a20bca144067801a012c00b403989ea4ec2016cf7515f100ae006801719662c3c095802a802f)) (q (ReplayFast.packedGroup 6 0x36d403f808b05120b2a022c007100e563201bc4e1011a0302006c007049e116c036800d006e01143d7869b022a4cdc99f84390175011620f80bd007100de003806d001a00dc3d781f708b61a6c011847b0106126a01bc0070c7a003403695630b6e107c229843911de318c38b8719006e1084678840111da0a04a51400d800e01b4ab1824f08b60db40068045296a1ebc1eb866d0d2e32a48949074808b001c006801906da01b422d841f0cda03f4040400d800e01b4ab1845b00020e441548f85020e19940068425005223bc384866111da143c2bb80dd0046524c02285b682d301ec0ad81150736526a01cc38d007105760038001072215620adc1cf07360c7a015cf8505fe115c71f810718d600aa0a8c2b511dd03de23d80f6827f001c7c28d9b1b7e041c098c42511de1c24942402f8ef200ba094c5070001046e18d8399063d045e00080db1725044e56183a3163d044692486692b0203c61d18ab881df0c6c1d181ce81db2ad455f845f157102260448130804b56c492c857f06ee03a41c88a61004a1392071c00700ea0bfc28c802508ae38fc6094047800e33c4023928f2b61036e2c2800681931cb42de40bd800e002499f91250032116c000803f2ada33c405d90a91c5e3b1c274875b12f60b941d2875d066a10e484a40bb8002511c581865d15fe23bc1b88e52808f2d8c583809f008d025e4a382d08043116c0104081800e0024127836d0032116c000806d074a55b44bd897d12fe2554678807f0bce3b1c85481b9194a0b9427483751c5e251c5b6407f800e56c41eb82c280f72afc1cd8af080c7273c6e68154808f01fc5b24029800e19f40144045800e3bc455380470b4e36fc08382190cc213b423d8e27008a2eda023c00729da284a022ceaf21521e8c46986c9029a1b341f38ec71416000a014d1c72596167c04b4017820e0aa499890c8801b001c091810705523e542e58d00800300040e5800d043a00a400b8045063e0e3406d8633216623b443b8c631b5e3dd410c8f3d039e0154023831b062a0f1a023c0ef003e0b9a022c007002e000410e80290396003442f81cf008e011418d837f062a42cc63183c6808b001c022828d133601ea022c045252a012e21288ed18c621dc51d82e6808f000410e804706fe036a023c0170002087401482cd0ff20034025828d228e011c21280da808f001c0e58289074e217c0e7821d0696317c412925d048611ec1a1857923ae55ec6278d4d05ce000c384815b08e636ec36f86b10ad21594023404b88f60d0c4e980458a32001a00bc001043a00a40e5834b001a07bc8598017063e0e3419a8faf1b9a2ed46d78f7522ea326443b8449011613ec4a5896512e201141e686990c0e075c1e94045866a063c0eb8295056e018ca6b40178002072c02280170636183c6a48ce702ba0b9a00bc0010396087401482cd2166011492b80730a6607440f7834b001a012c146871d190a112c00b82f2809703b4433880e8053000400680290176012c1c680bd0a6a314c78e404b8176003401480010396012c18d860f1a920324173404b800e32cc02580808177000410e80bb071a036e73885d4817b00fc00340bb800e003401488010002087423d8343092615e447587091ce210941bf805918be20941d38243225e4cbc108832b02d900a600081cb001a0114014831f071a2ed46d78c8510ee086480d828c8053011400081cb001a00a417985fb00c202ec18d860f1a92187417340bb800e4034040c28d083a01eead38c8480c307bc10e83430972162473883c5117500a6003800d008a00048068169051a183c0148c84808b0004022405d884a0efa01cc3f711dd00c617381ef06960a341fb82e11921005e0038425071a47ec00b4029884a005e41280db18bd000e193876b156d000600b80290002054435f88d1000638f44278ef7102217ec5d5892f0221000600b802900060004a05803111a2234c3a1816f08f638d433d848b10f639c46a687f90cea4a1c8fe819923ca11747c68933140605d2000c007001a00040148003106a50a423d8ef701764e24467867b214e4f6421490f908ca53f42338f69144e0aca019d2bb02e900c6001813e8053000c01880330052234435981170a7100a6019803100064e2401488391c7a2c8c3598ce9022e1702019c0070062000c000881100522344359811b11a60f5c07491f725bd00a60038031000600040068835285200cc4788029007223bc64288ed10a2480439188a500ba018449783df1405018600189ff15fa455c061405d91aa11943598117162d00ce003800104c200ca02bd219018500ce0038001001a20d4a148031000603c42138c2f16d20bec7b48b1a8063001c018847b0006502c46983d71c6a21ecad884ae806311ec00193891dee233c02b80310066229c7ee8e5880af001c23d80031dee1acc1394033800e00040018c0d0a7d000e02e8033106a23440b88002805b165c107805680070174019808108f6038c0168003141623fc05e89fa805b005c02e807b0066020441a88d10d66000423d88d307ae044c02a8129005a038c1f3816f0e8604b4030406783921cac340806680c32d0c57b920102ea0182094c663015a0724395806780ce1dbca4f86b082274334003402d88f6038c019883511a60f9c468816f0102017401640e3806620d402e845b002e) (q (ReplayFast.packedGroup 6 0x4cd40ad803f003600b41cd8aeb13f62be400fcaed228e00761448eb68037001c0028003007e203c02a800102b64cd41c8801d002e0724340804d003e04ec2508105004e006c28a87cd10ee2ed4059401b800e006ca8982f71b620d7c2464027800e1a040338657096214541028db1054d000e00e800107220aec2d38017015e1ecc00680030696072c0f782f3043a1074295828d00c242cc144847b0e3a05442cd4003803a00041c882bb0b4e005c057800d005e0b3c00180fb02b2009c1364003801a005c0578005005e0b3c00e800107220aec2d380290062000c8b48037214e427c75b876b051239c40c1403780020e4423d811e80070034002955b059e2c3c59a8b7126aa2d4c8539457128e4844001812680632d1423d8030805302740e4868b0bda00a2018d55b15722cfc4248b432a124a1c12b943a805f007400083910576005c057800d015a17b409580e10cc6169c04e81c9005200bc5058026805f19a43834027813e42cc0398eb70a662cfc0d280268053032407b876e803b001c00b8743001a001400085b7084200a427980af1e12056c229854b07360072014c421004733fc334802e802f003424e800508b600041c88017003205a41b680290f660aec2d3802305ce0bcc10e83f700620a3476390b302a5008e00b845b001a00640114029883e13cc21087130b5616ea00bc00d000a116c0008017024600a40ad807b01fa020a014c00d002e0014407955b00020e447c2842511de23b4384887700424a543e64021800e00041c88f85084a23b420087cb2945005e0038001072200fc00b8f8480233164864400d800e0014000839101d2003402a8021002201041b39277042200a40ad85b505de435c01b82bb09c2171c552809d11321f22014c00700020e44002800d00aa008400880e906ce0844020845b012600dc99a807b1d8e00a485490b3213e05142f18a06806f001c02480b48043001c0e48fa68023001c00280010722003440780e902ba00440ad85b500420bba008c007000a00041c8800d0ffe057440780e90022008499a807b21523b1c014812f2166427c0a24029a0a242fa010c00709f24e52008c15d08b60014049841f0b6e13cc0108d1f08a500361318006800b001c01b8011000a00343a1824f08b601b40589577005202b401c81cb063e0e340f782f3043a0b34295828d11de384438e8727176a480406284fb136a246402783ce8053001c0368005002200dc05880290696072c18f838d03de0bcc297821d059a0cd433a88ef075a480464c847b0bf601cc3798a5b27fe13a4349832707a60adc72d403980020214016c009015a0b3cabb802d213e42cc497803922d2429c1e5837512fe0e9421c8dcd09222a7c5948b4d0326131442484131cb500e6004892f2166427cabb84ab164e2cfc42488d307d207e455188b2805b55dc59a8b71168a1314a2b8947214e3352014c00700da00dc002800d0d0200a4401802c8053001c0369577006e00441278029010a00e4097892f08f60a4c08c9377214e01f45da4039800e00dc0368029049e02140028a27168a09b4853847b03224dda014c007000a00dc0a1801100a601b4014829326ea19d47d78ae88053001c0028037028601b40148675165e212413b4029800a00dc0a1801100a6282ca028b3f11da212423d8073018a009e4a388d1013e1b0c1ba4011800e002401b8005012a169c9468425047a217c1b6800d049e116c000806d015e0e944bd897f1236013c01380110395009e0428011aaee02b447688770fae13b400890b309d20a245948b4d203e2ce2008d577166a2dc480f8b44800b004434d800d002200dc01480450e86093c00282cf0072009c5bb8b4f16822bd452890b31c9e451c2744027aac602b401c8e2f0076009c7d880d515d900ee59a93ab26aa2d4c449921105d900e65858b0f16062b9457f88811bb623b2002c001001a004401b8029008a0e4401c956327ba076c9cd92bd275645a498a800510723acc50f8b0b23ca138a01cc0070d02083c0e4809110c21ec42cc859f09ae1dbc39b95a50546255a014c007006e00440068743049e16dc229842100da152c33a869b005200765c28cf1214e00740048b8516ee2db48b484c51092102200ec009003a2ed46e68439214e38bca518a9f0ef244e40cb886f174900de01d800c8023001c127836d002200e401b82ef0396087414680d5048a0b3201bc007007200dc00894b524c60f5c06580778af6026c23d82cf01a21da201cc00713c6003201bc007002252d4931840d07ae00340a0807709c200dc0608679106a234c2fe4011801a000400885b6805f17e401482ef005e07ba014d2bb170a33c470882891d6e2ddc04b8b70803b1afc2fd892f14b62dc2008c00700122e141b6824f08b601b40578527074a13cc210897f19fe004417785770b521292008ce110512022c75b8e2f16ed003600680b108b6093c0408029011a00e4008809308f5004600e953f1f6655dc1ca80110d5a09a485489471d8e1c5c00181788053001c04695770102093c01481f7093a02ec173838d05e60b34297821d072e3b1c64c90b31aee14b205dc007005202040fb845b004502360038081007d008e011808388f6058a040c0070012003442f80950b4e4a34212836d049e116c000959b074a25fc47783f7288e4c9c98f80932166) (ReplayFast.packedGroup 6 0x3fba016d099162900ae004801300020ef42fd86bf1756306c8d382c500524864888802b193229dc5d086fd0b1a160c3138f25016e3dda015d1112432306c8d382c50bf61afc5d58001077a10c498590970c3500a60048c1b234e0b142fd86bf175600041de8ae7163e00a428181e5212e0194391853313060fe2014c009058a00041de8b15163e2b9c51985fb03ca425c281816b02c21c8c31386a1086a14ca013c007075636fc7c28107021e02e2012c001001a006c011c00d0002007c24c8021800e004c35986b925aa2c6c578842f0a35007e00380012b620f5c043401b9052003a00bc0ed1575005600382010469004e00383b500020ff40098365019e1c445e380dd25360054179800d043a0c5c73c801106860d747768d4d051a1c249ab4015800e0ed400083fd00260d940678711178e037494d800d002a39e400b8dc30022017ca8480df0a2623ac3408e90802f001c00083fd00261c4400a8e79007e01540e4800d076a0d948ae8bc701ba01e494d8663015a04e4082815705c6231c0548c1b00be4f1c9ab4015800e003400083fd00261c4494d83b508b60ce4079801b03ee03f40b34013800e000494d83b5002a004c1a581cf03de0874179800d0bf6005c0e48e79007e0c7c02a82cd0a5e19d4379900327fe033c0f9920102760dd434084910519005e003800d00020054009929b05e608741de82e7067207fc00d831e8027001c00a80012536116c00b8e79007e0034084801d0d7e004a00ec00914162ae459f80290269005e003801500024a6c22d8339003600fc00e8017001900760048001077a282c55c8b3f164e2cf42558b450ffa21247d986cf1466234a00dc007076a0ff42228c6f058e123c0de813d07aa0e04464836502ae037200ac00700024a6c0a7806d002a0b3433a852f043a07bc1a59577049e0ed41fe845b077a23242fd86f30a7a4ffc067836b03d2125c7f18bc30f6608a4426847924020dd402d899d0922221c45185011bfd005e35f8001077a048c00781091b6a213c4288a1b00e10056003806d00024a6c0a7845b001a1afc0848013802619d46da8b2e80271afc2fd8001077a36d43108a1b165e130407c80708023231c000400d91920002005c385000d000e037801b16ed000600083910006002c5c980ef001a005400b8011002600740158006803b044492485f919fe2aa2009c00b0006000457e83a315650046000800300162e4c008800d002e005407781130036220400e92491b2633fc39387251d6e45a400988ed140a2bf200ec0010006002c0718b928023001c000800300162e4c00888af0002000c005800d002e00540778111249233fc2fc8c2128f604849088eb7006d005e0788b14802b2c8c1d18ac6802303bc2b083a30dd9003600380010006002c5c9839101d24964ad882d30afe07d40bd800d01ce49dc02a8088801b001c0008003001600945c9400b800e00041c8800d04e2004400080030016046c47883d1049e005400e948511de005c424850511a61d0c27a8399007100761e893430fda256200bc0010006046c47883d1290a23bc42488d309ea04bc8f28399299a2c5c00e8b14802b0004001800b02360f440068a8b290a2124008815f00a211ea008c0070006002c008852702510046001800b022d00360008003001623c41e8851707322bd444084ae8017001c00180010722002cacd8271065208f49468caf084a115c9e187d72716003405682cf0022072c18d81ef05e60b34146821d11da15e40da4011800e00041c882710006057c0a4947a801b001c92c95b10afe4ada005c00700060034008820f292611c41ff80cf0f6212d400a89e3015a0b3c03586250bf64d249aa85f90a56002c0c14015800622a40358629073e047417c92f902150046003800d0b6e108400889e3004613ca008c00d170a16dc0018561085223bc3848021266d0036003836d0006036c3d785270fce55dc336804700fd002e84f88391d6604b463340058fc64a02001c0070006003400280010722004499a815b007e005c0058029004e427c8539169216600541678375005a0e6c00f402d9562124455d4015800e01543408067002a1b7c0514029a7d22ae2013c01702b602cc497839b13e5002e003815b08b601ec0fb8063001605fa00bcaf907362b1a008c0070006003400280010722026403c801103960bcc00b82bb1b36009c0e4814700521074146802d0e3a23bc02e8d70804f0e4415d85a70f660874179845b05ce04fc339828d07ee151c3ca82890b35005e00880030132005c057828d0b761c7423d80270bf9005e17785bb0ada109402c40118006026403c800d000a00041c880110576366c00b81c9005200b404d85eb1002142c26e8548805b1b7c39685650d6100a60b98dbb045d005e000839100220aec2d380030132003409f80170af6003422d80930ce20b3c84f847b0052429c75b876b051213444774029967a2ce4a848d42802f116c00b401180060264008800d015e01dc000839100520b3c013892f0201009e2f780268053000c04c8011001a02bc03b85ef144e2d14070826d004f11ec36f80cc8023000c006800508b600041c88011002e0b3c33881c1017d006e0379280802f2d145b485ab16a500460038f851b7e041c1548075157a109400892508007001c00b8743000a003422d80010006)))) (q (q (ReplayFast.packedGroup 6 0x874009831b00f2031c07381cf05ce3d94166400b8092000c006800b051a1c7400782f311de10947a28d72801f000c0f78007043a01d400881e909722eea003c049000620d400d8007001a002c146841d0c7d002e0018001001a012410e805f1f0a043c2128c3d05de2ef4025400980d6276c0678316800f000c10e8001018e03ac01b80e705ce01fc166870d0085000e003800d00061f6400b800b0012019408188d10ff64612004c00b002e000c0068c1b08a9000e006800700061d0c009800b002a005c1878009001e306c67f8b1515d60e6446882670d8a234c1eb83f108360dd44a98019167e020455c91d9062a38542d7801d208d006600680130016005c0078c1b162a0054575839911a21b1467f800904ce234c1f8841b12a60f0c613895b06ea0c9c003830f00061d0c00c91d9062a38542d78a85003b0cdc337846b0376062438f864c8033234c1f88399149a22ec8a489951f323a1200bc00b0006052c468401580020054005800d001e306c38e892b11d5003e005800d000e306c59c400b8016003400380130002231c28f400b801a001c00a830f00020db40058839001e231c2e08b4327961c7435f862311de35cc92b8433086218da007c00b109e0034003801300020ef429d8b17162a01dc46a400b801a001c0098b2316a6002400a909115f100160028b848013040c003c00100061a0400480071192002c020801311a21afc29d8b4511a60fc400b4005aac601f4002400b801e000c3408009106a571c0008041002601bc00388c90212214442788390032235400b85fb1756002c46380a8802f004c58a8a0b002e2baa00cc6bf0a76233c55c80311ed1003e00c800f000b0014055400f8002004c0018009001e232402080230212213c41c8019003a2354162801f013217ec33a8bab0015008e28e801f8002004c0018009001e232402080191726007446a801f0bf62eac16287430046213c012802707e6106c4a9802f061a015a013c013005100960098ae707e6486401a40238002000c004800f00821e34015401f858a2c545058b4515d62ae45a083f3109e03fc6bc401d80262e4c00187430d7e1b0c362853b119e282c5a28ab910a20c5420d895302c90066000800300122324020808100fa0f5c0848839118e469c5a1400f804e0432004c03f001a003c00d800911a21afc00e8b448013006c468800d007e006454580130212093c3d9800f0d7e14ec5058aeb167e0e640044019801e003401f80030e86004c5c2801b003e2e4c46886bf0a7600645058b45167e2ee45a083151c2a1e643158cd904ca148c823401f8036003c006803f049e234400ccb8500261afc36186c50a76282c5a28aeb167e2ee45a083991776516c66c837500da0cdc43f4017a4320fcc90080c2801f003401f80030d02000402489db004e017c7c281070106043c02a808f026e5694067865f0a2a10842a586750a79000e00f800d001e007c0068003061e006407980170026040c16788d51072213c428800b0059000e006801f001e004c00b8003004a007c00680f311aa0b14ae388190076048c2fd8c0922d220e40054021808e01ea00fc017001a0084009801700460034042851b0a6e049445192288037024400040178036005400680f30002000c00f80170032012446a83d700a6146c29b80cf084a21dc4748dc324ba493413a401b802a003400d8000803f114403340178092000402f8f85020e043c0984015800203ac1eb805d003e13848bf80d28017188c0b58069078626b449c8a3700a1000e001803900c5000e01c80930032004c022800b002e000c0198015001a039429b88a3094d00ce049801300720064022800b00064cdc1678b1b16d232a459e8b4b086247f401940158026351458a8b4520ea35b2005c039000202240358087009a002c1eb83ed11a620d441c87b1029a135c00a8072808b004c01c80930842107c279845f25e100e60008013012600e407583d7008a016404a800101d6013c1eb80e7101a33040384095985e107a02cc00101d6017402c86e50c72138400f4045800201d402680910089024e04e809300c700340798001077a0254007809b11aa025c2fd82c50c4618845d580a702d616342178062813b00040248f85084a231c95e409b80262d1404ccb41006230f204bc01315ce27ec5788af915d605549de8f4127be44440a24095802605f441e842f11da41d43398ca88127024c03c805901ce0214820880d0dd21acc468883500e1024e01f80010842107c3648498807f000401f8091918e0e52004c0090455001e3aa8006811b217c0034089a96a001a043c703000d02160bb800681070bfc00340818e22001a03fc19f000d01f6238800680f709c400340798f5e001a03bc0090ae901d692c800680e7037400340718fee001a037d429000d01b60048a3e80d7524c00340679a2e001a032d537000d018e0048a3280c346a4003405f9b7e001a02ed135000d016e63c800680b303a4003405386ca001a028c00901ad013e2038006809b083c00340498756001a023c3b7000d01166fe8006807f04cc003402180422342015c6bf007e00aa020c0070d0203a496580a509c211da01fc67501e900e646380388077004c09180f301ea206201cc5930d56497c21782aa806f001c38195b10dca067a018cd09162900be0dd818d030e) (ReplayFast.packedGroup 3 0x16bc007828d063e0c6c2b593df1c9a33e48ab878b08d5003e00980030636087418a811b0c7a003c00ac31f063615ac9ef91a1078d003e18f831b0ad64f7c67b846b193e1d3449940098026000c003831f063600240078011a1220a32007c0090006004c06d82f30bf6006c1278007023607bc18f821d063615ac90c93df234233dc92b8c3d11da0f1c04582e70e120bbc43b831312ba25945d78a4d0799002e001831f0026046c10e831b0ad64f7c8d088ed114a0f1a004c001000600f410e40078006004c0008007001212542bc80d88013000c003800b001e0bcc046807d05de0b3433a800d00123924146400f8006)) (q (ReplayFast.packedGroup 2 0x5c003800305de0064001800d05e617ec0058009043a011c026807d001e0184166805b019e19d41a184bd01421892005c00d000e002a00cc8c706b9005e0208084801f00240018001009a01f403c87b100c20b3417984b5019e19d42f486248013000c00380130236087418d8009039e0c5400d84951c2a) (q (ReplayFast.packedGroup 1 0x8740008475000a1fec01081ce8003000c009831b000e0c7c0068011001a00240018013000e046c10e831b000200840e78315002900060008009001a) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2407795 : (runProg 6 (evenMask 217) (s2407795,get4 s2407795 0) p2407795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h59 h60 h63 h64 h76 h120 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2407795 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2676,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3912,Z873,Z873⟩,Z1510,(R u57 Z2076 57)⟩,⟨⟨(R u7 Z286 7),(R u63 Z2811 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3988,Z998,Z998⟩,Z1626,(R u76 Z2256 76)⟩,⟨⟨(R u76 Z504 76),Z3317,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u71 Z1155 71),Z4079,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1772,Z2378⟩,⟨⟨(R u70 Z677 70),Z3598,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1914 6),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3928,Z905,Z905⟩,Z1532,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨Z315,(R (R Z2856 u120 120) u127 127),Z315,Z315⟩,⟨Z1041,Z4004,Z1041,Z1041⟩,(R u1 Z1650 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u76 Z562 76),Z3375,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1191,Z4097,Z1191,Z1191⟩,Z1806,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z720 71),Z3645,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 Z1390 60),(R u70 Z1950 70),Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3950,Z937,Z937⟩,(R u63 Z1553 63),Z2179⟩,⟨⟨(R u1 Z383 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4041,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2336⟩,⟨⟨Z586,Z3425,Z586,Z586⟩,⟨Z1270,Z4117,Z1270,Z1270⟩,Z1837,(R Z2434 u127 127)⟩,⟨⟨Z775,Z3754,Z775,Z775⟩,Z1430,(R u71 Z1993 71),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2785,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z974 u148 148),Z3966,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1595,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z454,(R u125 Z3193 125),Z454,Z454⟩,⟨(R u7 Z1118 7),(R Z4059 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,Z2358⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1316 u89 89),Z4138,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1876 u5 5),Z2469⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2028,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2694 u120 120) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3916,Z880,Z880⟩,Z1514,(R u57 Z2083 57)⟩,⟨⟨(R u7 Z297 7),(R u63 Z2815 63),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3992,Z1002,Z1002⟩,Z1632,(R u76 Z2264 76)⟩,⟨⟨Z512,Z3321,Z512,Z512⟩,⟨Z1168,Z4083,Z1168,Z1168⟩,Z1777,Z2382⟩,⟨⟨(R u7 Z691 7),Z3606,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1921 6),(R u57 Z2506 57)⟩⟩,⟨⟨⟨Z35,(R (R Z2724 u61 61) u181 181),Z35,Z35⟩,⟨Z916,(R Z3932 u120 120),Z916,Z916⟩,(R u63 Z1538 63),(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2869,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4008 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R u125 Z2312 125)⟩,⟨⟨(R u76 Z566 76),Z3382,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1213 u120 120),Z4103,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1823 u164 164),Z2404⟩,⟨⟨(R u71 Z727 71),Z3666,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1403,(R u7 Z1962 7),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z3954,Z947,Z947⟩,Z1563,Z2188⟩,⟨⟨(R u65 Z399 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4046,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2341⟩,⟨⟨(R Z601 u5 5),Z3445,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4123,Z1275,Z1275⟩,Z1846,Z2439⟩,⟨⟨(R u76 Z784 76),Z3769,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1445,(R u71 Z2000 71),Z2630⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2796,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3970,Z978,Z978⟩,(R (R Z1611 u64 64) u160 160),(R u60 Z2226 60)⟩,⟨⟨(R u76 Z463 76),(R u63 Z3231 63),(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u7 Z1126 7),Z4065,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,Z2362⟩,⟨⟨(R u6 Z648 6),Z3517,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4143 u120 120),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1883,Z2480⟩,⟨⟨Z845,Z3898,Z845,Z845⟩,Z1491,Z2038,(R u60 Z2655 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2700,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3920,Z889,Z889⟩,Z1522,Z2121⟩,⟨⟨(R u71 Z303 71),(R u63 Z2821 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,Z1636,Z2278⟩,⟨⟨Z526,Z3327,Z526,Z526⟩,⟨Z1176,Z4088,Z1176,Z1176⟩,Z1784,Z2387⟩,⟨⟨(R u7 Z700 7),Z3611,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1375,(R u70 Z1935 70),Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z2735 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z3940,Z924,Z924⟩,(R u63 Z1543 63),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4033,Z1057,Z1057⟩,(R u65 Z1679 65),(R Z2324 u105 105)⟩,⟨⟨(R u76 Z574 76),Z3388,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1827,Z2413⟩,⟨⟨Z735,Z3690,Z735,Z735⟩,(R u76 Z1409 76),(R u7 Z1971 7),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z2768,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z952,Z3958,Z952,Z952⟩,Z1572,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z428,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z428,Z428⟩,⟨(R u70 Z1099 70),Z4051,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2346⟩,⟨⟨Z613,Z3471,Z613,Z613⟩,⟨Z1283,Z4127,Z1283,Z1283⟩,Z1850,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u61 61) u157 157),Z2005,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2802 u120 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3976,Z984,Z984⟩,Z1615,Z2234⟩,⟨⟨Z487,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z487,Z487⟩,⟨(R u71 Z1139 71),Z4069,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,Z2367⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1328,(R Z4149 u120 120),Z1328,Z1328⟩,Z1890,Z2484⟩,⟨⟨Z856,Z3902,Z856,Z856⟩,Z1496,(R Z2060 u120 120),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3924,Z898,Z898⟩,Z1528,Z2128⟩,⟨⟨(R u71 Z311 71),Z2844,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4000,Z1032,Z1032⟩,Z1640,Z2289⟩,⟨⟨(R u76 Z557 76),Z3353,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1186,Z4093,Z1186,Z1186⟩,Z1795,(R u63 Z2392 63)⟩,⟨⟨(R u7 Z706 7),Z3635,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u60 Z1382 60),(R u70 Z1944 70),(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2755,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3946,Z929,Z929⟩,(R u63 Z1547 63),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2928 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4037,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2332⟩,⟨⟨(R u76 Z578 76),Z3415,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1232 57),Z4113,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1831,(R Z2429 u127 127)⟩,⟨⟨(R Z760 u12 12),Z3743,(R Z760 u12 12),(R Z760 u12 12)⟩,(R u76 Z1418 76),(R u7 Z1977 7),Z2610⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2777,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3962,Z963,Z963⟩,(R Z1586 u127 127),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R Z443 u12 12),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1105,Z4055,Z1105,Z1105⟩,Z1727,Z2354⟩,⟨⟨(R Z630 u69 69),Z3489,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4133,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1866,Z2462⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,Z2019,Z2647⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2807,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3984,Z992,Z992⟩,Z1620,Z2250⟩,⟨⟨(R Z496 u12 12),(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u71 Z1148 71),(R Z4073 u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2372⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4156,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1902 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z866,Z3908,Z866,Z866⟩,Z1502,(R u57 Z2067 57),(R u60 Z2664 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3913,Z875,Z875⟩,Z1511,(R u57 Z2078 57)⟩,⟨⟨(R u7 Z287 7),Z2812,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3989,Z999,Z999⟩,Z1627,(R u76 Z2258 76)⟩,⟨⟨(R u76 Z506 76),Z3318,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,Z2379⟩,⟨⟨(R u70 Z679 70),Z3599,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1356,(R u6 Z1915 6),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3929,Z907,Z907⟩,Z1533,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2862,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,(R u1 Z1653 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u76 Z563 76),Z3376,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1194,(R Z4098 u120 120),Z1194,Z1194⟩,Z1812,(R u63 Z2398 63)⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1393 60),(R u70 Z1951 70),Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z3951,Z939,Z939⟩,Z1555,Z2181⟩,⟨⟨(R u1 Z386 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4042,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2337⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,⟨Z1271,Z4118,Z1271,Z1271⟩,Z1839,Z2435⟩,⟨⟨(R u76 Z777 76),Z3756,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1431,(R u71 Z1994 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2786,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u148 148),Z3967,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1601,Z2223⟩,⟨⟨Z457,(R u125 Z3194 125),Z457,Z457⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1741,Z2359⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4140,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1879,Z2470⟩,⟨⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2033,(R u60 Z2652 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2695 u120 120) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z3917,Z882,Z882⟩,Z1518,Z2086⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 Z2817 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3993,Z1003,Z1003⟩,Z1633,(R u76 Z2267 76)⟩,⟨⟨Z513,Z3322,Z513,Z513⟩,⟨Z1170,Z4084,Z1170,Z1170⟩,Z1778,Z2383⟩,⟨⟨(R u7 Z694 7),Z3608,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1923 6),Z2511⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2725 u61 61) u181 181),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z3935,Z919,Z919⟩,Z1539,Z2154⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4011,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1661 u161 161),(R u125 Z2316 125)⟩,⟨⟨(R u76 Z568 76),Z3384,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R Z1214 u120 120),Z4104,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1824 u164 164),Z2409⟩,⟨⟨(R u71 Z729 71),Z3668,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u76 Z1404 76),(R u7 Z1965 7),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2765,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z949,Z3955,Z949,Z949⟩,Z1565,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R (R u125 Z3155 125) u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4048,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,Z2342⟩,⟨⟨(R Z602 u5 5),Z3446,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4124,Z1277,Z1277⟩,Z1847,Z2440⟩,⟨⟨Z789,Z3773,Z789,Z789⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2002 71),Z2639⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2797,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,(R Z3971 u120 120),Z980,Z980⟩,(R (R Z1612 u64 64) u160 160),Z2228⟩,⟨⟨Z466,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z466,Z466⟩,⟨(R u7 Z1127 7),Z4066,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,Z2363⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4145,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,Z2481⟩,⟨⟨Z847,Z3899,Z847,Z847⟩,Z1492,Z2039,(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2701,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1523,Z2122⟩,⟨⟨(R u71 Z308 71),(R u63 Z2823 63),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3997,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,Z2280⟩,⟨⟨(R u76 Z554 76),Z3328,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1178,Z4090,Z1178,Z1178⟩,Z1786,(R u63 Z2388 63)⟩,⟨⟨(R u7 Z701 7),Z3613,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1376,(R u70 Z1938 70),Z2551⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2749 u113 113),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3941,Z925,Z925⟩,(R u63 Z1544 63),(R Z2165 u105 105)⟩,⟨⟨Z368,(R (R Z2885 u64 64) u184 184),Z368,Z368⟩,⟨(R u6 Z1060 6),Z4034,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),Z2329⟩,⟨⟨(R u76 Z575 76),Z3390,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1828,Z2415⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,Z1412,(R u7 Z1973 7),Z2594⟩⟩,⟨⟨⟨(R u76 Z187 76),Z2770,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z954,Z3959,Z954,Z954⟩,(R Z1582 u127 127),(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z431,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z431,Z431⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2348⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨Z1286,(R Z4128 u120 120),Z1286,Z1286⟩,Z1851,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z800 1),Z3816,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1454 u61 61) u157 157),Z2011,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2803 u120 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3981,Z986,Z986⟩,Z1616,(R u60 Z2235 60)⟩,⟨⟨Z490,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z490,Z490⟩,⟨(R u71 Z1142 71),Z4070,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2368⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1333,Z4151,Z1333,Z1333⟩,Z1892,Z2485⟩,⟨⟨Z858,Z3905,Z858,Z858⟩,Z1497,(R Z2061 u120 120),(R u60 Z2661 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3925,Z900,Z900⟩,Z1529,Z2130⟩,⟨⟨(R u71 Z312 71),Z2845,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4001,Z1035,Z1035⟩,(R u1 Z1644 1),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u76 Z558 76),Z3357,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1187,Z4094,Z1187,Z1187⟩,Z1798,Z2393⟩,⟨⟨(R Z709 u143 143),Z3641,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u60 Z1384 60),(R u70 Z1946 70),(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,Z2756,Z88,Z88⟩,⟨Z931,Z3947,Z931,Z931⟩,(R u63 Z1549 63),(R Z2169 u122 122)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4038,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,Z2333⟩,⟨⟨(R u76 Z579 76),Z3417,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1234 57),Z4114,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1833,(R Z2431 u127 127)⟩,⟨⟨(R Z761 u12 12),Z3746,(R Z761 u12 12),(R Z761 u12 12)⟩,(R Z1423 u124 124),(R u7 Z1978 7),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2778,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z964,Z3963,Z964,Z964⟩,Z1587,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u76 Z448 76),(R u125 Z3186 125),(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,Z1730,Z2355⟩,⟨⟨Z633,Z3491,Z633,Z633⟩,⟨(R (R Z1294 u58 58) u154 154),Z4134,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1869,Z2463⟩,⟨⟨(R u1 Z808 1),Z3825,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1483,Z2022,Z2648⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z2808 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3985,Z993,Z993⟩,Z1623,Z2251⟩,⟨⟨(R Z499 u12 12),(R (R Z3313 u124 124) u127 127),(R Z499 u12 12),(R Z499 u12 12)⟩,⟨(R u71 Z1150 71),Z4075,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2374⟩,⟨⟨(R u70 Z673 70),Z3581,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1345 u59 59) u155 155),(R Z4158 u120 120),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1905,(R u57 Z2493 57)⟩,⟨⟨Z868,Z3909,Z868,Z868⟩,Z1505,(R u57 Z2070 57),(R u60 Z2665 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z876,Z3914,Z876,Z876⟩,Z1512,(R u57 Z2080 57)⟩,⟨⟨(R u7 Z294 7),Z2813,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3990,Z1000,Z1000⟩,Z1628,Z2260⟩,⟨⟨(R u76 Z507 76),Z3319,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1158,Z4081,Z1158,Z1158⟩,Z1774,Z2380⟩,⟨⟨Z686,Z3602,Z686,Z686⟩,Z1365,(R u6 Z1918 6),(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2721 u61 61) u181 181),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z3930,Z911,Z911⟩,Z1534,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2863,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,(R u1 Z1655 1),(R u125 Z2305 125)⟩,⟨⟨(R u76 Z564 76),Z3378,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,(R Z1820 u164 164),(R u63 Z2399 63)⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1396 u12 12),Z1952,Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z3952,Z942,Z942⟩,Z1561,Z2183⟩,⟨⟨(R Z391 u137 137),(R u125 (R u121 Z3148 121) 125),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2339⟩,⟨⟨Z596,Z3441,Z596,Z596⟩,⟨Z1272,(R Z4119 u120 120),Z1272,Z1272⟩,Z1841,Z2436⟩,⟨⟨(R u76 Z778 76),Z3757,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1439,(R u71 Z1997 71),Z2626⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2787,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u148 148),Z3968,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2224⟩,⟨⟨(R u76 Z459 76),Z3200,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u7 Z1122 7),Z4063,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,Z2360⟩,⟨⟨(R u6 Z644 6),Z3505,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4141,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1880,Z2471⟩,⟨⟨(R u65 Z830 65),Z3896,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2034,Z2653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2698 u120 120) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3918,Z884,Z884⟩,Z1519,Z2117⟩,⟨⟨(R u71 Z301 71),Z2819,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,Z1634,(R Z2270 u124 124)⟩,⟨⟨Z516,Z3323,Z516,Z516⟩,⟨Z1172,Z4085,Z1172,Z1172⟩,Z1780,(R u63 Z2385 63)⟩,⟨⟨(R u7 Z695 7),Z3609,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1373 u123 123),(R u6 Z1924 6),Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2726 u61 61) u181 181),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z3936,Z921,Z921⟩,Z1540,Z2158⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4012,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),(R u125 Z2318 125)⟩,⟨⟨(R u76 Z569 76),Z3385,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u57 Z1220 57),Z4105,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1825 u164 164),Z2410⟩,⟨⟨(R u71 Z730 71),Z3670,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1406,(R u7 Z1967 7),(R Z2590 u113 113)⟩⟩,⟨⟨⟨Z141,Z2766,Z141,Z141⟩,⟨Z950,Z3956,Z950,Z950⟩,Z1566,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3158,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,Z2343⟩,⟨⟨Z610,Z3469,Z610,Z610⟩,⟨Z1280,Z4125,Z1280,Z1280⟩,Z1848,Z2444⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2003 71),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2800 u120 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,(R Z3972 u120 120),Z981,Z981⟩,(R (R Z1613 u64 64) u160 160),(R u60 Z2229 60)⟩,⟨⟨Z472,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z472,Z472⟩,⟨(R u7 Z1129 7),Z4067,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2365⟩,⟨⟨(R u6 Z651 6),Z3521,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,Z1886,Z2482⟩,⟨⟨Z849,Z3900,Z849,Z849⟩,Z1493,Z2042,(R u60 Z2658 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3922,Z894,Z894⟩,Z1525,Z2124⟩,⟨⟨(R u71 Z309 71),(R u63 Z2824 63),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3998,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,Z2283⟩,⟨⟨(R u76 Z555 76),Z3351,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1181,Z4091,Z1181,Z1181⟩,Z1789,Z2389⟩,⟨⟨(R u7 Z703 7),Z3632,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u60 Z1379 60),(R u70 Z1940 70),Z2557⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2753,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3942,Z926,Z926⟩,Z1545,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2926 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4035,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2330⟩,⟨⟨(R u76 Z576 76),Z3412,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1229 57),(R Z4109 u120 120),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1829,Z2419⟩,⟨⟨Z749,Z3697,Z749,Z749⟩,(R u76 Z1413 76),(R u7 Z1974 7),Z2606⟩⟩,⟨⟨⟨Z190,Z2771,Z190,Z190⟩,⟨Z957,Z3960,Z957,Z957⟩,(R Z1583 u127 127),Z2205⟩,⟨⟨Z440,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z440,Z440⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2351⟩,⟨⟨(R Z627 u69 69),Z3473,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4130,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1852,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1475 u89 89),Z2016,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2805 u120 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z3982,Z987,Z987⟩,Z1617,(R u60 Z2237 60)⟩,⟨⟨Z493,Z3306,Z493,Z493⟩,⟨(R u71 Z1144 71),Z4071,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2369⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1334,Z4153,Z1334,Z1334⟩,Z1895,Z2486⟩,⟨⟨Z860,Z3906,Z860,Z860⟩,Z1499,(R Z2062 u120 120),(R u60 Z2662 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3926,Z902,Z902⟩,Z1530,Z2132⟩,⟨⟨(R u71 Z313 71),(R (R Z2853 u120 120) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4002,Z1037,Z1037⟩,(R u1 Z1647 1),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u76 Z559 76),Z3372,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1189,Z4095,Z1189,Z1189⟩,Z1799,(R u63 Z2394 63)⟩,⟨⟨(R u71 Z714 71),Z3642,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1386,(R u70 Z1947 70),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,Z3948,Z933,Z933⟩,(R u63 Z1550 63),Z2170⟩,⟨⟨(R u1 Z379 1),(R u60 Z3072 60),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4039,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,Z2334⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4115,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1835,(R Z2432 u127 127)⟩,⟨⟨(R u76 Z771 76),Z3749,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1428,(R u71 Z1988 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2779,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z972 u148 148),Z3964,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1589,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u76 Z450 76),(R u125 Z3187 125),(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,Z2356⟩,⟨⟨(R u6 Z635 6),Z3495,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4135,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1484,Z2023,(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2809,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z3986,Z995,Z995⟩,Z1624,(R u76 Z2253 76)⟩,⟨⟨(R u76 Z501 76),(R (R (R Z3315 u120 120) u124 124) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u71 Z1152 71),Z4077,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2376⟩,⟨⟨(R u70 Z674 70),Z3582,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4160,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1909 6),(R u57 Z2496 57)⟩,⟨⟨Z871,Z3910,Z871,Z871⟩,Z1508,(R u57 Z2072 57),Z2666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z878,Z3915,Z878,Z878⟩,Z1513,(R u57 Z2081 57)⟩,⟨⟨(R u7 Z295 7),(R u63 Z2814 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3991,Z1001,Z1001⟩,Z1629,(R u76 Z2262 76)⟩,⟨⟨(R u76 Z510 76),Z3320,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1163,Z4082,Z1163,Z1163⟩,Z1775,Z2381⟩,⟨⟨(R u7 Z688 7),Z3603,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1920 6),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2722 u61 61) u181 181),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,(R Z3931 u120 120),Z913,Z913⟩,Z1535,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2865,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4007 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R u125 Z2310 125)⟩,⟨⟨(R u76 Z565 76),Z3380,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1212 u120 120),Z4102,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1822 u164 164),(R u63 Z2401 63)⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1402,Z1958,Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z3953,Z945,Z945⟩,Z1562,Z2185⟩,⟨⟨(R u65 Z396 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),(R Z4044 u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2340⟩,⟨⟨Z599,Z3443,Z599,Z599⟩,⟨Z1274,Z4121,Z1274,Z1274⟩,Z1842,Z2437⟩,⟨⟨Z781,Z3767,Z781,Z781⟩,Z1440,(R u71 Z1999 71),Z2627⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2788,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u148 148),Z3969,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2225⟩,⟨⟨(R u76 Z460 76),(R Z3210 u122 122),(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u7 Z1124 7),Z4064,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1743,Z2361⟩,⟨⟨(R u6 Z647 6),Z3506,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4142,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1881,Z2477⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3897,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,Z2035,Z2654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2699 u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3919,Z886,Z886⟩,Z1520,Z2119⟩,⟨⟨(R u71 Z302 71),(R u63 Z2820 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3995,Z1019,Z1019⟩,Z1635,Z2276⟩,⟨⟨Z519,Z3325,Z519,Z519⟩,⟨Z1174,(R Z4086 u120 120),Z1174,Z1174⟩,Z1783,Z2386⟩,⟨⟨(R u7 Z697 7),Z3610,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1925 6),Z2547⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z2728 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z923,Z3939,Z923,Z923⟩,(R u63 Z1541 63),Z2161⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4032,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),(R u125 Z2322 125)⟩,⟨⟨(R u76 Z572 76),Z3386,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1826,Z2412⟩,⟨⟨(R u71 Z732 71),Z3689,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u76 Z1407 76),(R u7 Z1968 7),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z2767,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z951,Z3957,Z951,Z951⟩,Z1571,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z421,Z3178,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4050,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2345⟩,⟨⟨Z612,Z3470,Z612,Z612⟩,⟨Z1281,Z4126,Z1281,Z1281⟩,Z1849,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2004 71),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2801 u120 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,Z3975,Z983,Z983⟩,Z1614,(R u60 Z2231 60)⟩,⟨⟨Z474,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z474,Z474⟩,⟨(R u7 Z1130 7),Z4068,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2366⟩,⟨⟨(R u6 Z653 6),Z3522,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1327,Z4148,Z1327,Z1327⟩,Z1889,Z2483⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,Z1494,Z2048,Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3923,Z896,Z896⟩,Z1526,Z2126⟩,⟨⟨(R u71 Z310 71),Z2829,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3999,Z1031,Z1031⟩,Z1639,Z2287⟩,⟨⟨(R u76 Z556 76),Z3352,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1184,Z4092,Z1184,Z1184⟩,Z1794,(R u63 Z2390 63)⟩,⟨⟨(R u7 Z704 7),Z3633,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1380,(R u70 Z1941 70),Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2754,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3945,Z928,Z928⟩,Z1546,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z373 1),(R u57 Z2927 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4036,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1695,Z2331⟩,⟨⟨(R u76 Z577 76),Z3413,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1231 57),Z4111,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1830,Z2421⟩,⟨⟨Z755,Z3703,Z755,Z755⟩,(R u76 Z1415 76),(R u7 Z1976 7),Z2607⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2776,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z962,Z3961,Z962,Z962⟩,(R Z1584 u127 127),Z2214⟩,⟨⟨(R Z442 u12 12),(R (R (R Z3182 u61 61) u64 64) u190 190),(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2353⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4132,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1860,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2017,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2806,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3983,Z990,Z990⟩,Z1619,(R u60 Z2240 60)⟩,⟨⟨(R Z495 u12 12),(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u71 Z1146 71),Z4072,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2371⟩,⟨⟨(R u70 Z668 70),Z3547,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1339,(R Z4154 u120 120),Z1339,Z1339⟩,(R Z1901 u69 69),Z2487⟩,⟨⟨Z863,Z3907,Z863,Z863⟩,Z1500,(R Z2063 u120 120),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3927,Z903,Z903⟩,Z1531,Z2135⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2854 u120 120) u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4003,Z1039,Z1039⟩,(R u1 Z1649 1),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u76 Z560 76),Z3373,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1190,Z4096,Z1190,Z1190⟩,Z1800,Z2395⟩,⟨⟨(R u71 Z717 71),Z3644,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1388 60),(R u70 Z1949 70),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3949,Z935,Z935⟩,(R u63 Z1552 63),Z2177⟩,⟨⟨(R u1 Z382 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4040,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2335⟩,⟨⟨Z581,Z3424,Z581,Z581⟩,⟨Z1269,Z4116,Z1269,Z1269⟩,Z1836,(R Z2433 u127 127)⟩,⟨⟨(R u76 Z772 76),Z3752,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1429,(R u71 Z1991 71),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2784,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z973 u148 148),Z3965,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1590,(R Z2221 u123 123)⟩,⟨⟨(R u76 Z451 76),(R u125 Z3192 125),(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u7 Z1116 7),Z4058,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1733,Z2357⟩,⟨⟨(R u6 Z638 6),Z3498,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,(R Z4136 u120 120),Z1312,Z1312⟩,(R Z1875 u5 5),Z2465⟩,⟨⟨(R Z814 u145 145),Z3866,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1485,Z2025,Z2650⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2810,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z996,Z3987,Z996,Z996⟩,Z1625,Z2254⟩,⟨⟨(R u76 Z503 76),(R (R Z3316 u120 120) u124 124),(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2377⟩,⟨⟨(R u70 Z676 70),Z3586,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4163 u120 120),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1912 6),(R u57 Z2497 57)⟩,⟨⟨Z872,Z3911,Z872,Z872⟩,Z1509,(R u57 Z2074 57),(R u60 Z2667 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2407795 ok2407795)
