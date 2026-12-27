import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2431406 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 125357748158536) (lf 548869) (lf 548869)) (lf 132504104607913) (lf 6376054855) (lf 1007715)) (node (lf 117110136348821) (lf 139100906021045) (lf 53332690034775) (lf 1157563658807279808)) (node (lf 14966841503) (lf 4765294659) (lf 60480052543526) (lf 14362001415)) (node (lf 128104447385737) (lf 129207314768067) (lf 9298240007368016167116) (lf 116559507521576))) (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (lf 103366241058964) (lf 794697) (lf 8255266907)) (node (lf 7896026205551489900678) (lf 1564735) (lf 140202833862871) (lf 3342667)) (node (lf 11208532131) (lf 125908377215173) (lf 132506789404841) (lf 11274616849)) (node (lf 129205167055019) (lf 15906480325) (lf 140203907735787) (lf 119858847760436))) (node (node (node (lf 918828892453732484) (lf 128657893703776) (lf 918828892453732484) (lf 918828892453732484)) (lf 532533) (lf 1810525) (lf 1153060608667254972)) (node (lf 120407060603027) (lf 140200686117039) (lf 141302345490653) (lf 12885991488)) (node (lf 125906229502117) (lf 127008023060679) (lf 130307900137643) (lf 15033573472)) (node (lf 12684992677) (lf 16040845519) (lf 8855513644349823500462) (lf 126456051843126))) (node (node (node (lf 1450129) (lf 138554572243056) (lf 1450129) (lf 1450129)) (lf 104466155389082) (lf 139103053766869) (lf 140203773386943)) (node (lf 12684894365) (lf 106115691421873) (lf 1876069) (lf 1187975)) (node (lf 127005338427555) (lf 936859236700815496) (lf 132507057873125) (lf 109961363914776)) (node (lf 16040452263) (lf 8855378520966094717072) (lf 132507191877809) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 8855301943827497287824) (lf 14967038103) (lf 2089143)) (node (lf 7822230220957885309060) (lf 106115557138589) (lf 69825498701855) (lf 3195149)) (node (lf 123705863954585) (lf 111063963566275) (lf 131407277777063) (lf 15301640199)) (node (lf 8560081976655523119240) (lf 1679437) (lf 9298226494919463764140) (lf 125355600674856))) (node (node (node (lf 1630343) (lf 131955757547606) (lf 1630343) (lf 1630343)) (lf 279253416822489110) (lf 52233044189259) (lf 68727664902236)) (node (lf 88520954929289) (lf 69823216705591) (lf 122610245099727) (lf 3285391)) (node (lf 1351717) (lf 8412670170696942895236) (lf 128108474212521) (lf 12214255633)) (node (lf 1053944578930204834) (lf 6376005711) (lf 132507192058063) (lf 128654940913716))) (node (node (node (lf 1695889) (lf 126459138850916) (lf 1695889) (lf 1695889)) (lf 532505) (lf 68725718605853) (lf 69827176415294)) (node (lf 120409073901723) (lf 140200551866551) (lf 141302345490593) (lf 14362001413)) (node (lf 8412526040113556504708) (lf 8486466154191170060422) (lf 1071986469458493610) (lf 15436226662)) (node (lf 3288719399) (lf 62128917192777) (lf 1974385) (lf 139650191573046))) (node (node (lf 10403111059) (lf 68723570860085) (lf 123709890928845) (lf 141304359002305)) (node (lf 14832607389) (lf 141300197744817) (lf 59380406452260) (lf 11275395112)) (node (lf 8486285992611741450374) (lf 1044949476249731208) (lf 139104127639781) (lf 123155503644696)) (node (lf 62126769446953) (lf 6107603027) (lf 141303419347153) (lf 119859653066816)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 712789) (lf 139653413519542)) (node (lf 118207768879251) (lf 139100905971885) (lf 69825364418639) (lf 3244303)) (node (lf 123708011454621) (lf 112713432342723) (lf 16040911015) (lf 15704580202)) (node (lf 1400875) (lf 14027432139) (lf 69826572574827) (lf 138549740404776))) (node (node (node (lf 7379454313395251101828) (lf 125358956118106) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282290327) (lf 121510733373595) (lf 141304224653533)) (node (lf 87971199107220) (lf 96111964126363120197550110) (lf 140202699612319) (lf 10201636888)) (node (lf 99517145063587) (lf 56630687899719) (lf 1049465172316979368) (lf 13422362641)) (node (lf 7315267629) (lf 14027448519) (lf 140203773485287) (lf 102266795671606))) (node (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 105016045559979) (lf 68725718556749) (lf 17249067231)) (node (lf 981886983952629915) (lf 140200551833759) (lf 1013431976714698912) (lf 15033475168)) (node (lf 88858040197222780681601030) (lf 5436416071) (lf 62129722712165) (lf 16912621692)) (node (lf 11879702699) (lf 123709085573321) (lf 62129655382064) (lf 117660227125306))) (node (node (lf 99516071190675) (lf 68723570810925) (lf 139103322218653) (lf 141304224686305)) (node (lf 10805829783) (lf 141300197728417) (lf 130307497435301) (lf 12214919222)) (node (lf 1384489) (lf 120410416455883) (lf 139104127639725) (lf 131951596797976)) (node (lf 106114751783085) (lf 121510330671253) (lf 141303419314353) (lf 128655746220096)))) (node (node (node (node (lf 1220741) (lf 131955623329876) (lf 1220741) (lf 1220741)) (lf 103915996881045) (lf 712729) (lf 8389615675)) (node (lf 118208171532435) (lf 9298023808194401697948) (lf 123710025195727) (lf 3178801)) (node (lf 8265006124671624773776) (lf 125907840311491) (lf 132506789404901) (lf 17046683655)) (node (lf 129204227498147) (lf 14027432133) (lf 69826438324327) (lf 105565196386356))) (node (node (node (lf 1679505) (lf 138553095848026) (lf 1679505) (lf 1679505)) (lf 450613) (lf 122060556427418) (lf 140754468831420)) (node (lf 1269787) (lf 140200686117051) (lf 9371954918370892693662) (lf 12080685108)) (node (lf 125906229436579) (lf 118210990497987) (lf 4501501009324950700106) (lf 14362001425)) (node (lf 15906218155) (lf 14966972619) (lf 140203773485231) (lf 117659958689846))) (node (node (node (lf 401425) (lf 139653412798566) (lf 401425) (lf 401425)) (lf 104466222637226) (lf 123709890977997) (lf 141304358756543)) (node (lf 10537361557) (lf 9371810785588751483038) (lf 1153045214430625952) (lf 16107217008)) (node (lf 100617059377319) (lf 114912455598217) (lf 68727060930661) (lf 98966247473176)) (node (lf 11745452199) (lf 132505178579145) (lf 141303419363561) (lf 126456320278586))) (node (node (lf 117110136283283) (lf 106115557187741) (lf 9298167940976811278492) (lf 1157564759124345056)) (node (lf 12819095707) (lf 1153027620231151776) (lf 129757741613220) (lf 13422362631)) (node (lf 128104447402149) (lf 129207314784459) (lf 139104396091597) (lf 100066832859176)) (node (lf 132504104607919) (lf 14295793812) (lf 8892402629997261095088) (lf 116561655005256))))) (node (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 7084346957107568115856) (lf 423386199232135190) (lf 67076786634802)) (node (lf 6641530511650192507012) (lf 139100906021037) (lf 69825498701915) (lf 3219847)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 56631426072614) (lf 14362402902)) (node (lf 128104984289417) (lf 981897982156300482) (lf 9298240007368016167084) (lf 117659019165736))) (node (node (node (lf 1122439) (lf 125358687682646) (lf 1122439) (lf 1122439)) (lf 103366241058964) (lf 794649) (lf 8255266875)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 123710025162911) (lf 3178833)) (node (lf 11476967587) (lf 125908377247941) (lf 128108608430249) (lf 11275477032)) (node (lf 129205167022243) (lf 15906611405) (lf 132507192090831) (lf 123157382692916))) (node (node (node (lf 9961593105864873607174) (lf 131956428636256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 434217) (lf 68725987057755) (lf 2089087)) (node (lf 120409073885339) (lf 140200686117023) (lf 123710025212065) (lf 13422862408)) (node (lf 6641602578041397330052) (lf 118211393151171) (lf 131407411765419) (lf 15301640209)) (node (lf 15906218149) (lf 8781650092566125297862) (lf 9372026984762365821102) (lf 128655075131446))) (node (node (node (lf 1712273) (lf 139654083887216) (lf 1712273) (lf 1712273)) (lf 1548349) (lf 121510733455517) (lf 1153061708313116862)) (node (lf 14832378013) (lf 106115691421857) (lf 59380406698052) (lf 10200743943)) (node (lf 127005875298467) (lf 8560226109437932765320) (lf 139104396091627) (lf 116558433779736)) (node (lf 16040583343) (lf 8855446076609906966672) (lf 141303419347177) (lf 109964048269376)))) (node (node (node (node (lf 1335431) (lf 139651399532616) (lf 1335431) (lf 1335431)) (lf 8855301943827363070096) (lf 14430036119) (lf 1892567)) (node (lf 1237015) (lf 139101174472885) (lf 69825364451415) (lf 3260685)) (node (lf 123708011454623) (lf 1613893) (lf 15638257863) (lf 15301927012)) (node (lf 1044928033423917192) (lf 6241755211) (lf 9298240007367613317292) (lf 126455112319016))) (node (node (node (lf 110512261243017) (lf 138552827412566) (lf 110512261243017) (lf 110512261243017)) (lf 105015642742935) (lf 52233044189211) (lf 68727664902204)) (node (lf 88520954912905) (lf 69823216705583) (lf 140202699612375) (lf 3252619)) (node (lf 55528894275619) (lf 8412670172895966150788) (lf 132506789159081) (lf 12215001142)) (node (lf 1053944579064422562) (lf 6375989319) (lf 132507192058031) (lf 131953475846196))) (node (node (node (lf 1302663) (lf 128658162139236) (lf 1302663) (lf 1302663)) (lf 335897) (lf 68725987057749) (lf 69826371108926)) (node (lf 120409073868947) (lf 140200551866543) (lf 141302345474257) (lf 14362386518)) (node (lf 8412526040113757855876) (lf 8486466157489704943750) (lf 129758144315562) (lf 15704662122)) (node (lf 4228259887) (lf 101553310987325458780586000) (lf 62129789829200) (lf 105565599039546))) (node (node (lf 84672462880915) (lf 68723570860077) (lf 139103322218709) (lf 141304358904033)) (node (lf 8117414157133615939732) (lf 141300197744801) (lf 130307766132933) (lf 12080021511)) (node (lf 8486322021408760414342) (lf 1663051) (lf 130307900350669) (lf 125354526933016)) (node (lf 91880723694654925561987088) (lf 6107619411) (lf 141303419347121) (lf 123158187999296)))) (node (node (node (node (lf 1597603) (lf 125358553464916) (lf 1597603) (lf 1597603)) (lf 1482805) (lf 6510272585) (lf 8523849851)) (node (lf 100615985504407) (lf 139100905971869) (lf 69825364418591) (lf 3260687)) (node (lf 123708011454617) (lf 117111478853827) (lf 131407143297191) (lf 16107044871)) (node (lf 102816082665643) (lf 13758980293) (lf 69826572574823) (lf 139649252048936))) (node (node (node (lf 9887797121271134814212) (lf 126458467762266) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 104465886920854) (lf 122610245001371) (lf 141304224653501)) (node (lf 84122707067016) (lf 106115691405495) (lf 140202699579599) (lf 11274616837)) (node (lf 125905424130211) (lf 56630687948871) (lf 1080992019110232232) (lf 13422960712)) (node (lf 11879686315) (lf 14966989007) (lf 131407411994831) (lf 105565330604086))) (node (node (node (lf 1695903) (lf 128658296356966) (lf 1695903) (lf 1695903)) (lf 105016045559963) (lf 68725718556701) (lf 17249067199)) (node (lf 1286173) (lf 7084410014100092207262) (lf 1153045214564941984) (lf 15301910628)) (node (lf 96218610196643) (lf 128106595147973) (lf 68727060930667) (lf 17046683665)) (node (lf 11879702695) (lf 132505178595529) (lf 141303419363565) (lf 119859250413626))) (node (node (lf 117108257235091) (lf 68723570810909) (lf 139103053717709) (lf 141304224686273)) (node (lf 12819112095) (lf 141300197630113) (lf 129757943210180) (lf 12483354682)) (node (lf 2751782949) (lf 129206509478091) (lf 139104396091621) (lf 138548666662936)) (node (lf 132503030849709) (lf 14765695172) (lf 132506789224625) (lf 131954281152576)))) (node (node (node (node (lf 1351813) (lf 138552693194836) (lf 1351813) (lf 1351813)) (lf 12617949348) (lf 794709) (lf 8523833451)) (node (lf 118209782145171) (lf 9298023808194401632412) (lf 140202833862875) (lf 3211569)) (node (lf 8265006124671624741008) (lf 125908377182403) (lf 128108608659657) (lf 17046757502)) (node (lf 129205167038635) (lf 14832771277) (lf 69826438291535) (lf 109963242962996))) (node (node (node (lf 1417373) (lf 139652607492186) (lf 1417373) (lf 1417373)) (lf 532535) (lf 999920078253801626) (lf 140754468700348)) (node (lf 102815008792731) (lf 106115691372719) (lf 9371950412022486253726) (lf 12214255621)) (node (lf 99517413531813) (lf 127007083520195) (lf 4501501009324950700074) (lf 14362484822)) (node (lf 11879686309) (lf 16040714443) (lf 140203773452495) (lf 119858981978166))) (node (node (node (lf 663569) (lf 131957099724906) (lf 663569) (lf 663569)) (lf 104466222637210) (lf 139103322218715) (lf 17114718431)) (node (lf 12684861595) (lf 9371810785588483047582) (lf 6913040483) (lf 16912523388)) (node (lf 127005338443943) (lf 128106595131529) (lf 68727060930637) (lf 100065759117336)) (node (lf 12819226795) (lf 132506252353741) (lf 132507192074449) (lf 128655343566906))) (node (node (lf 99516339658901) (lf 139101174472891) (lf 9298154428528259072156) (lf 1157564759124345024)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 1062977070777794724) (lf 13422878792)) (node (lf 128104984289447) (lf 120410416439491) (lf 139104396091565) (lf 102265856147496)) (node (lf 106114751766697) (lf 120960574849172) (lf 9445818464107209818288) (lf 117661166649416))))) (node (node (node (node (node (lf 1335429) (lf 128656283091016) (lf 1335429) (lf 1335429)) (lf 8855234388183685070992) (lf 14967038151) (lf 2089191)) (node (lf 7822122132367603810436) (lf 139100906021021) (lf 69825498701911) (lf 3350935)) (node (lf 106113677910173) (lf 13624713411) (lf 60480052314150) (lf 14630838362)) (node (lf 792726454291169416) (lf 1053955576194228418) (lf 8855504637150434525356) (lf 119858042454056))) (node (node (node (lf 1237127) (lf 126458199326806) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 598041) (lf 8255135803)) (node (lf 88520954929301) (lf 69823350956091) (lf 140202833862863) (lf 3277149)) (node (lf 11476983971) (lf 7822338331541218279556) (lf 132506789388489) (lf 12080021521)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 132507192090799) (lf 125356405981236))) (node (node (node (lf 1302673) (lf 138553498501216) (lf 1302673) (lf 1302673)) (lf 434201) (lf 68725718605909) (lf 69827176546398)) (node (lf 102815008776339) (lf 105015911309487) (lf 141302345490641) (lf 14227767301)) (node (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 130857723322570) (lf 15302008932)) (node (lf 15906349229) (lf 1712209) (lf 9372026984762097385646) (lf 131953610063926))) (node (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 35738222026805) (lf 139103053766861) (lf 141304359002353)) (node (lf 12684861589) (lf 141300197744829) (lf 59380406698020) (lf 10201653272)) (node (lf 127005875364007) (lf 1044945627757707400) (lf 132507057873101) (lf 117657945423896)) (node (lf 8781505959783715651750) (lf 8855446076609772716176) (lf 132507057856721) (lf 116561118134336)))) (node (node (node (node (lf 1597575) (lf 117661971955796) (lf 1597575) (lf 1597575)) (lf 3691421747) (lf 122060220711062) (lf 1892535)) (node (lf 87421443301523) (lf 139101174472877) (lf 69825364451407) (lf 3162383)) (node (lf 106113677893785) (lf 55531042054213) (lf 15638257831) (lf 15435874311)) (node (lf 1044931881915957384) (lf 5436448837) (lf 1957999) (lf 128654135607336))) (node (node (node (lf 6198790635083801870468) (lf 139652339056726) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819292327) (lf 122610379350219) (lf 68727664771132)) (node (lf 720660063086346376) (lf 69823216705567) (lf 122610245099679) (lf 3187075)) (node (lf 55528894308389) (lf 8412670172896167501956) (lf 1080992019110461640) (lf 12885426193)) (node (lf 1417261) (lf 7449862223) (lf 140203907735759) (lf 138550545711156))) (node (node (node (lf 1433735) (lf 131956697071716) (lf 1433735) (lf 1433735)) (lf 1531963) (lf 68725987057741) (lf 572024230268092478)) (node (lf 837756402579759250) (lf 140200551866527) (lf 123709890896033) (lf 14630821978)) (node (lf 1368103) (lf 1646665) (lf 130857655943338) (lf 16107044881)) (node (lf 4228243495) (lf 114912858317001) (lf 62129789829168) (lf 109963645616186))) (node (node (lf 1220629) (lf 68723570860061) (lf 123709890928797) (lf 141304358904001)) (node (lf 6375858207) (lf 106115557105825) (lf 130307766132901) (lf 12080701492)) (node (lf 8486322024707362447494) (lf 12175256455500821782594) (lf 130307900350637) (lf 126454038577176)) (node (lf 91882494649641645356941328) (lf 1744981) (lf 132507057660081) (lf 125357211287616)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187621) (lf 794711) (lf 8389615723)) (node (lf 118208171548823) (lf 7084401006900703232156) (lf 105784551419033653416149022) (lf 3326223)) (node (lf 7084274890716363292816) (lf 125907571876035) (lf 15503777959) (lf 16107233392)) (node (lf 129204361732267) (lf 14832738507) (lf 69826572574799) (lf 100067638165556))) (node (node (node (lf 1286289) (lf 128657491050586) (lf 1286289) (lf 1286289)) (lf 4362526773) (lf 122060556427466) (lf 141304224522429)) (node (lf 87971199107208) (lf 106115691405487) (lf 8265145767599913156766) (lf 11275378728)) (node (lf 99517413499043) (lf 98530627489893313900199942) (lf 1080992018976014504) (lf 14227767313)) (node (lf 11611234469) (lf 16040730831) (lf 131407411994799) (lf 109963377180726))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 103916399583387) (lf 105180088500219139439820828) (lf 141304358887647)) (node (lf 6241624093) (lf 9371810785588751548590) (lf 9445746397716005126304) (lf 15436128358)) (node (lf 100616656707747) (lf 128107132035271) (lf 68726792478821) (lf 17046839422)) (node (lf 12819243183) (lf 132506252353743) (lf 132507192107217) (lf 123157785346106))) (node (node (lf 99516339626131) (lf 106115557187765) (lf 139103053717661) (lf 141304224555201)) (node (lf 14966595743) (lf 869299194305052832) (lf 129757943210148) (lf 12885426183)) (node (lf 3288670247) (lf 120410282221763) (lf 132507057823949) (lf 139648178307096)) (node (lf 106114751783081) (lf 120960574849172) (lf 9445818464107210014928) (lf 138551351017536)))) (node (node (node (node (lf 1613957) (lf 139652204838996) (lf 1613957) (lf 1613957)) (lf 12617949332) (lf 696393) (lf 8523833435)) (node (lf 6715326495144419672198) (lf 9298010295745849426076) (lf 123710025195679) (lf 3277119)) (node (lf 8265006124671490523280) (lf 117111747322053) (lf 128108608659625) (lf 10200743953)) (node (lf 102816082649251) (lf 15906513101) (lf 69826438291503) (lf 116560312827956))) (node (node (node (lf 1679517) (lf 125359358771296) (lf 1679517) (lf 1679517)) (lf 450601) (lf 120960977551514) (lf 1153060608667254972)) (node (lf 120407194837147) (lf 106115691372703) (lf 1843297) (lf 12214902838)) (node (lf 125905692598437) (lf 118211393167559) (lf 131407546245323) (lf 14630920282)) (node (lf 12685025453) (lf 14966972615) (lf 9372026984762366017742) (lf 123157516910646))) (node (node (node (lf 1187977) (lf 138554169589866) (lf 1187977) (lf 1187977)) (lf 855787295844155546) (lf 123709890977949) (lf 17114718399)) (node (lf 14832345243) (lf 9371806279240076607646) (lf 7181475939) (lf 17046683653)) (node (lf 127005875314855) (lf 128107132035209) (lf 68727060930605) (lf 102264782405656)) (node (lf 16040452267) (lf 132506252353737) (lf 132507192074417) (lf 131953878499386))) (node (node (lf 117108525703317) (lf 103916399665325) (lf 9298167940976408625308) (lf 1157564759124213952)) (node (lf 12819095703) (lf 1153027620231053472) (lf 1892455) (lf 14227767303)) (node (lf 128104447402121) (lf 129206509461699) (lf 139104127590605) (lf 105564391079976)) (node (lf 132503030833321) (lf 120960574849172) (lf 9445818464106941382832) (lf 119860189937736))))) (node (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 8855301943827497320592) (lf 122609976533143) (lf 2089175)) (node (lf 7822230220957683957892) (lf 106115557138605) (lf 69825498701903) (lf 3178765)) (node (lf 106113677910169) (lf 13624729795) (lf 16040927463) (lf 15033491552)) (node (lf 1044931881915957412) (lf 1053962173398221003) (lf 9298240007368015970476) (lf 123156577386536))) (node (node (node (lf 1368199) (lf 128657222615126) (lf 1368199) (lf 1368199)) (lf 4228309031) (lf 1794139) (lf 2072701)) (node (lf 84122774184073) (lf 69823350956087) (lf 140202833862815) (lf 3342687)) (node (lf 93469629776035) (lf 8412634141899923931268) (lf 132506789388457) (lf 12080783412)) (node (lf 1053937981860438178) (lf 1695823) (lf 140203907735783) (lf 126455917625396))) (node (node (node (lf 1433745) (lf 139653010145376) (lf 1433745) (lf 1433745)) (lf 532521) (lf 68725718605901) (lf 69827176546366)) (node (lf 120407194820755) (lf 105015911309471) (lf 123710025113761) (lf 14228168788)) (node (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 130857723322538) (lf 15435874321)) (node (lf 8707709976289488486564) (lf 62127843418185) (lf 9372022478413690945710) (lf 138550679928886))) (node (node (lf 10403094675) (lf 68723839311931) (lf 139103053766813) (lf 141304359002337)) (node (lf 14832345237) (lf 106115691323553) (lf 55531914428452) (lf 11274616839)) (node (lf 6715398561535624495238) (lf 1044949476249747592) (lf 132507057873069) (lf 119856968712216)) (node (lf 1450033) (lf 5839167571) (lf 132507057856689) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 119860995244116) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 5839167561) (lf 1761463)) (node (lf 100615582834835) (lf 139101174472861) (lf 69825364451359) (lf 3211535)) (node (lf 123705863938201) (lf 55531042086981) (lf 128108608413863) (lf 15436144742)) (node (lf 1044931881915941000) (lf 6241787981) (lf 62129856929895) (lf 131952670539816))) (node (node (node (lf 7379382255801213173892) (lf 123159932829786) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819292311) (lf 122610379350171) (lf 68726725247036)) (node (lf 720660063086346376) (lf 69823216672815) (lf 140202699612367) (lf 1187973)) (node (lf 95119098552483) (lf 1630279) (lf 1080992019110461608) (lf 12886089792)) (node (lf 4094009387) (lf 14027448523) (lf 140203907735727) (lf 139650057355316))) (node (node (node (lf 1695879) (lf 138553766936676) (lf 1695879) (lf 1695879)) (lf 4501284810151336230938) (lf 68725987057693) (lf 17249067247)) (node (lf 981871590655615122) (lf 140200551833775) (lf 1153045214564942032) (lf 15033171973)) (node (lf 56628540153895) (lf 44535120453701) (lf 1941613) (lf 16107315312)) (node (lf 7449468967) (lf 123709085573325) (lf 62129789599792) (lf 116560715481146))) (node (node (lf 86321931657363) (lf 68723839311925) (lf 139103322218701) (lf 141304358772929)) (node (lf 10805829787) (lf 141300197728433) (lf 128108474179749) (lf 12214255623)) (node (lf 8486322024707295297670) (lf 113813212455107) (lf 139104127639757) (lf 128653061865496)) (node (lf 97318524526761) (lf 414377900465750036) (lf 141303419314385) (lf 126456722931776)))) (node (node (node (node (lf 1122437) (lf 128657088397396) (lf 1122437) (lf 1122437)) (lf 270245118056103956) (lf 712777) (lf 8389615707)) (node (lf 118209782161559) (lf 9298023808194401697964) (lf 123710025195735) (lf 3227943)) (node (lf 8264866511433774596240) (lf 117111747289283) (lf 1071984270166769830) (lf 16912539772)) (node (lf 102815948431523) (lf 15906480331) (lf 69826572574767) (lf 102266661453876))) (node (node (node (lf 1417361) (lf 131956025983066) (lf 1417361) (lf 1417361)) (lf 3691421721) (lf 999920078253801626) (lf 140754468831452)) (node (lf 87971199090824) (lf 106115691405471) (lf 9371954918371161129118) (lf 12080021509)) (node (lf 125905692565667) (lf 113812943986883) (lf 1925227) (lf 14228267092)) (node (lf 12684992683) (lf 13893198023) (lf 140203773485263) (lf 116560447045686))) (node (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015911211163) (lf 123709890978005) (lf 141304358887615)) (node (lf 10805813403) (lf 9371810785588751548574) (lf 1153045214564843680) (lf 15704563818)) (node (lf 127004935774371) (lf 128107132035269) (lf 59930565189709) (lf 92369177608216)) (node (lf 16040468655) (lf 123709085556937) (lf 132507192107185) (lf 125356808634426))) (node (node (lf 117108525670547) (lf 106115557187757) (lf 8265136760400524181660) (lf 141303419248833)) (node (lf 10671579287) (lf 1153027620231151792) (lf 127558718357668) (lf 12886007872)) (node (lf 97318121824421) (lf 129206375243971) (lf 132507057823917) (lf 98967321215016)) (node (lf 132503030849705) (lf 14765695124) (lf 9445818464107210014896) (lf 139650862661696)))) (node (node (node (node (lf 319495) (lf 119861129461846) (lf 319495) (lf 319495)) (lf 12148048020) (lf 696345) (lf 8523833403)) (node (lf 7895918115861830975622) (lf 9298023808193998979228) (lf 123710025162959) (lf 3342663)) (node (lf 6644097059) (lf 125907840344261) (lf 132506789404873) (lf 10201735192)) (node (lf 129204361715875) (lf 14832738501) (lf 132507192090855) (lf 117659824472116))) (node (node (node (lf 1679533) (lf 126458870415456) (lf 1679533) (lf 1679533)) (lf 450585) (lf 122060489179290) (lf 139104060407996)) (node (lf 102814874558611) (lf 140200686117047) (lf 123710025212113) (lf 12483338298)) (node (lf 125906229469349) (lf 127007486189767) (lf 131407546245291) (lf 15033171985)) (node (lf 15906250925) (lf 16040714439) (lf 9372026984762366017710) (lf 125356540198966))) (node (node (node (lf 1319057) (lf 139653681234026) (lf 1319057) (lf 1319057)) (lf 103366643761306) (lf 121510733455565) (lf 17114587327)) (node (lf 10805813397) (lf 1581121) (lf 7181492323) (lf 17046741118)) (node (lf 100617059360931) (lf 1044949476249747652) (lf 68726792429613) (lf 105563317338136)) (node (lf 12819226791) (lf 8265082710607389065360) (lf 141303419363537) (lf 138550948364346))) (node (node (lf 117110136316053) (lf 103916399665309) (lf 1826911) (lf 1157564758318907584)) (node (lf 14966579351) (lf 1153027620096835744) (lf 60480052543558) (lf 14228185172)) (node (lf 128104984289445) (lf 129207314800843) (lf 139104127590573) (lf 109962437656616)) (node (lf 132504104607917) (lf 1761367) (lf 9445818463007429755056) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p2431406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x251e09f852709e925161528648928715ec14886389283137c49fc33109fd24f613a821a8d4f080417a46958d4e1a1602186850d2924ee150891a92730a843244937850218fa49ac47f0c9524ce13d863a926315d4020492f851618ea496c59b0c8924ae2c9864492530a2c10d4927864213ca492c5750bfd248e2bc89149243164c48fc4db09fd247626d850292371214324491983be015a48bc47f0c8924562bd80409227164c323491188d2243e18e83f2921b11fc324490b8c920eb432345958b2a1912484c20105f9241e140825a920b086427c490389161922480c323008123fe133862c91fb12a41bf843e91f70c5c1f948f98afe010247bc4730c6d23d615c889a91e7080417f48f1870210fa477c457087123b6146804091d70c84474c46b07e51aae221862c8d2f1aac34b48e786420da2472c5690c71238e33784a109ad238614582fe91bf19a446ec28b0c71236e18684e691b3136c27248d7850e0102455c3951155235627b84f5074215dc02048b1877e22c2469c1a30a99232e26e85510a7523262d480568a17182c4648307076e142c1a28057070a0f640ea83970bf123261dd88b183c6015a448c38103460052347c39703720102081c1031082188430a882f108a1a3c458889102062104464868f0c4210e441748b18206210430a88b11089232608188410c2a211446488b184f622c43f548c982062104310882f11921a3c30a88451123224431f48c98206210430a88450c36211c36887410c4220bc347870711920b2c32888ca91a3163c41f48cb84b618dc1428283008222f61cb843c916b053c28048b18206210430a8845050222d2455c3970c6d219e0c9825c8d1f040c4208615108a188441784610c36211c08ec60710d5040e08188111162211c30388668207232c422868f1156066c3a086d102060e5423a80408207232c42288b1108e22ac34785410342068c0cd87410e0e1b4431f8637117a0954128827b050a005402083730726015c1fd865100ca01cc08e81029163232c422868f115606840d1819b0e821c1c368861d116220bc1c0837f06f2005402b80410196119c46648cf87fe21aa465c68f115606840d1819b0e821c1c36886130c2e211c417838106fe0de400a80570082232c06582cd01d2096a466c25b020210e2465c68f115606840d187410e0e1b443098617108e20bc1c088c9002a22de065843891530adc12d468f915606840cd87410e0e1b44454868f108e184c30e8845105e03240618057114201042a28465078210d2347c8a9115606840cd87410e0e1b4445b88450c2e20bc06480c311921a3c020843511870e8c2a248b7916e230c31d86690fd6182446648c3915222dc3a086d101ba228446188c78c9e18e2461c7410da2037445085449153232c45b88c3087e20bc30e88470c2e211446388cf0c6222a433148cf91961512466c23b0f79232e3838741116e230c21f882f0c3a211c34782cd04b5231e12d86530c75230e45b88ab0342066c461882f0c3a211c32f825a91871d0438386d1087a23244238613108a230c2338040916f22ac0d087410e0e09544638847116e211430b882f087e232625884af00ad231e455825503361d0436886130c3a211441782850082230e232843c9173119402048ab9156097c38387411172211c461868f0a9a151c45586d11182211430b882f06fe015c462c2cb04c1230e45c884711560b3413048c1850a228245ec7410da20e041bb882f0c2e21141428283008122e645587410da2184c42288b904be22c63098845050a22c245cc54b11420a1412f48ab8e821c1c36888ab01b622e406488bb0d1e211c30988b1108a22842a548bb8a8e15340e28397008122e645c88ab8e821c1c36888ab0192030c12c88bb0a8e1534450837f108a015c30988bc915720bc30e88ab108d22fe0ef8126917b0b2c42348bb81f21d0438386d103c6015c2db83bb108e152c309861d108a20bc06188a0917320bc30b8845116f09ec14087eb116b09043d148b38b72151a458c7410da2184c30e8845105e0a0c1bc80408d1f16e42db80568d131a3c341c0330d061a22457c58f0a0122b61c0854a9123186c42380c3019603243a087070da2224402b84af086a0dec1b880150082065c455c25911530b2415c88a78f7a08ec3f548a580860f2c452868c9123186c42380c30e821b441658891072e0104451c1b904b1224630d8847112210d4255882108222042448c61b108e14dc448863b1146194421a48a58d5a1a8a451c397070a0c141f948918e821c1c36888a306fe0ee41bd8371108210e430a861b0c46211442387d50196030c00a8041032e0a0c12c863f0592070c44887bc91471d04368843d086a12bc1e088470c3e186c30987d51082211406188a10c7e09542a448a18ae215bc020489f86fe22762578434913709d412d48998552191a44bc559112b09bc3154893866e0dec18448918472086c3d1488f8d1e010a446c2110c05222e182854491130c84443c07f07f121fe43f8870910b09043d9487f90e621fc09f88838f662206123877890ff21cc11e823b027e1df243ec86b07e621ee190887990ee208421087fa90ef105420b87fe90eb1ed420b87b890e7086c438c86f0f6609043ca486f847208ec3cc486d9046105441e486b90d2203420a881090d3106c433c4111041) (ReplayFast.packedGroup 6 0x16bc2fe49fd803200741fc420d841e08343d849fb87d6180a356c4db09ba214a346c6ad0d1927e6182838493ef0064072892293eb00d41a089f50e82115c208873693eb105401a49f388b621aa4f8c0b5016e019405149b78c2a26da4f6c613132527ae309862893cb0c2c27149dd890a267a4edc58f0a71276630f8898936f155431440398c26272a01bc4db138100d639d89b70c1e00dc39588e100c6017c01a803913a2135c23e40378e5600dc3a780350072276433b89d108f927664ee872a935b1c7c04b872a92f704fc27c474b8c36191a01bc60f13b21cac27e89ad136e1d442e4806300ba011c01b86af009200e4303840b0b8a274411e87370e461074399836106ce0c2c29487450656162c445897b0e9526b602f805d047e26b24dbc34108b626da4dec06904b50d06470806300be00d401c873d06821cdc23b847b09ae19c44fe86750e9e1d54397861d08221cec4de86470b262766305874886830d042358741082a276c39d49bb87d626ea1a0c3410e8a1cf4470806300be00d401c84410ea211e430b84d713b2269633b872f0b4f09044da89a486830d0401a803908f6169c4edc60f137d26c64e889b10e5526fe4e8872a91cf163432345a78e7600d401c834108f6105c4ed87330e4e239c12189ea86832384031805f0b4e0d043a789bf13f227ca1a0c9e50e7a27c439989ed0eaa18744fa846b0cea1cdc39784110e7626f41a0851b13ed0d06031805d06ce0d044fbc9130e9127d64f8873313da1d5439e803500721d0423b88e70a3627d43a449ed91c2018c02f89fd13d927c6210874108d6107439b49bd854e26f24f2c5a70e7a2384031805f006a00e426b874108ee27943a789f713e2239e031805d11cd2796031806113c927de4fb87490a361ccc031805f09ae10843a049f780c6017c26b874113ee1d544fac59313e927de031805f09ae27b63a08607082a1cea4d3c48b133d169e2d3874f0b1a2384031805f00ba011c01a80490072269c2a786310ad2135c2e0874108ee27b44c687330a360da24f6c321131a1cca4d3c58d0e7a018c02e89fb0e9227b43aa89f70e6e27fc20e873306ce0d044d349ff8a36107439949f78c3a11ac4fb49ed93f627b24d2c9a50e4d27ee2d388e100c6017c0238035009200e427e85c513f611dc4fec66709ad27ee02485a7008e13f42e285c108d61d044f880370d5e0c8427984f90a5227ec0a183f90432231a4fdc0490072004c09183830a95169e2c6873d11c2018c02f85a70b421d544fc89f50e8127e633884d693eb120c30e86448b4f15cc2c6873d00c601843a5862113ea14642d385ff0eaa19c44fbc741090619124fac57311c2018c030805f008e01242e3866509ae17fc4f9c7410a4a27c6210873293df0a9432346918d22010a4f6c6050e911936150864c93d714a439149e98b1a17ea4f3c5990c8927962b985fa93c70aa432449878496261c39149e184c618ba4efc011019626624dbc461136d25f630a897c93bb08ec39749d3825213924c0c6170c5923864e9873b11c226044edc05f00ba10644e7498193021c9a4c4c619131126064e9873b13b6260426084150e81269611d8249135e1cac38f808f00fe269232dc42d0cb6151247fc61911fd276e4e988e10092011425c8457097527663a789d78ab218a24eac5c50a89274e307872b11c2274602f805d047208fc39389cf8e3e01fc05b49cd8a9e18a24e5c26f0c5927262c784df09fd271e03c8220936b017c02e823b049226d439549c586160d824e1c41b0e81270609684e6937f018c03085fd0c6217e2470c8e1136f26dc3a049bd8c1e1caa4cfc61b133d26de20d87369353153c27148e18e6e26a44708727136e08e439549bb89b6180a4dcc41f0e3d26c602f805d048a26d2470c9a90e6e13044d889b70e56018402f823b11c21cba4dbc05f00ba107c4dac71f1367025c05a49b1935200e401a847d092e11ea4d7c05f00ba09244d6c0b50e3d26ae197836093531cdc4d3c4110e75269602f805d008a1b8405b809e934707a42e649a18aaa13924cfc5910c89267626e855109c9261e030805d047e261a4cdc45b0c7526661c2843e932f199431b49958b3213fa4c9c4850c8926462cc85008aaf18542aa862a861f13742ab830f09c52236311888c931f13742a884e28d131a24021498d8792172a4a4c61b0b3225224c0c06100be090411c89810e5d1a1e34380329317098c316498984d218b24c3c18d02ba1caa4c2c52304961c8a4c1c2a104b12606395897f857e0bf24bec5530c510c3618684e292f713744bcc55509c50a66182839306550a5e14c803b052d23de339897711da15e447b49778c7618e423a892292eb184c316492587b624924b9c15d031923b614788ec92e30e741cc84f292d725ac4b7c46f0afa18da4b5c8f912d525b6088847109a525ae31b863908e223b24b4c3a3008211c42c44967873e0c924b2c39f065525864af857d0afe25824b1c95f0af615e44b0c8b900820a3c31d495f8c6e18e414688b988ce22e24aec3430611256e2d683d30bf9256608980b492af0a2c10e4955893e133a464c5ab1191245607183a31229254e10082f68d8b1044362495182a6062a4a7c61f0c9125362c6864492970aa448d4949854e191a34ec63b0c72087407388a08d270a9c32442b180860ac434986a90d39)) (q (ReplayFast.packedGroup 6 0x18c1f143e180c60f82041c0190105021600c8084810f0064043420580c20812101c06104050826030820884170184105411580be045208dc05f023500b6011802c805f008c017411780be045a04ec0250139027e012809e81430094050416d804e05b20b3c02702cd028e01280a2864b0074192408980320222103c061040d052e00d814a8233017c08c416b804e05aa0b7c02702dd05a60138168865700741954327803a0c9a196c01d0659052600d8148828b006c0a241478036051a0a1c01b028527c602f8a309277006452948c9872627e214cc01d05311a760d982068c7b1a7410087370d8e18f440d867314fd18f634e82010c7a0ae440e86ff0e6e0ad415b8057054224ec40a860b1192148440689f10bfa0f54543881093e324ec40a860b101a18f415c881d0c261a7415086771236204249dc63d0572207434e86ff0e6e0ad415b805713e2286449d4a37805602d24f8c63d0572207434e86ff0e6e0ad415b80570cee24ee4088613054229cc323469d951218f415987b70e6e1b1c49d881b0d3a28da49dc63d05660adc536860b101a24ec408880d083227c40898762927718f415c881d0c2624ea544c63d05660adc1758a890c1627c640686ff082e10643fc8763005627c2548c37f08692a2654488110cea206c536ca6d10292a2625e8a89151f182c4354a898c7a0ae425e867910320acc3db88150c222a2451b4a8d86fe152a544c6ff0e6e18f415a82b700ae0ae440e8593054224f409d8a890c8d2a2e1e6836095131cdc363861b0c3a205c407837f117212a421a4a878c26246a542c2a10c8d1a7613d8a1f0d3a18e431d893d14220e8c09d8040943318f415987b7143208fc3ce876304ea2a0e08988f29503044417f4a7f84f6245417f4a7d86fe151253dc10d05fd29ce2c68599102e0a8448d8649101a120c5394a7987820ecc2fe4a778bee0ed42ff4a7586fe16cc2a24a73901e0dfc47e82570a9929c6015836694df0dfc1e14a6d8c7a0ae440e88190b2629ae1508a698c26191a533c02b016d2996245864494c7150421e4a61827a13d252ec0d705f129660c981e4948b03ec12d4a4187b6135248ac639122a18ea51fc5650ace0102515c54f0b991a360cd825880871a3402149318372069a31eca2b0f6e28dc498863d0ff209d417c842114ba2042498c63d0ff224c440c8677146924c631e87f914be18f43fc8a6114b2207451587b7148a24c40f385cd0ab22904409493194561edc49885c914b2189c33c82f5022628fa522c5931489298640d86751469297e20b880c94bb044c212876294b7039c268493185e224c252cc63d0ff219bc51a4a578c2a29562a9862a946b10844084a2d8bee0e742fe4a2782220bea4dec6130c5518f631e8a2d137a18f41ff802b0d8e21ac51a8113016e289c17c49bd8c7a0ffc4de8a3494a7019c06c808694a3048c0a44a4b805602b2524c12504b1291e0d382588887185c2218628937b18f41ff8a2b0dfe292417789bd148d2926524863d14961bfc515863d07fe294436385c90cf228b40158113016e0bd4513c065144d294613d82f5137a03c40514a4f84c618aa526c1b504b1292e40c8677119d292631e83ff0cde21aa523c0a301ee096a31ec80d0c7a291630588149487132417a463d94561edc520863c94730f5c268463d94561edc31e8a38947f28ac51eca390f6d22460d182588c7b204c448880d0d8e00ac05a8107148618f440d8a3d101a28fc303881c948700ac05a8a2b09fa1bfc17982f1148614ac0c6818f024205bc0ec825894871b1c01580b3016a037c1788107146628ac3db86ff0e6e181c33c82390f3a226c0388259019e24f409181b511720054020863f06720c441ce8360912328ac3db88911483287c51b4a3d9032080429582f7031e063413a82770242052231ec02b0dfe1cdc363827b05ee0be40fa81fb021a015c020833d079a0d841888965074218f2448ca2b0f6e28e440984db101a1bfc363802b0122224440c82010a56063c0c681290242005419c836514770c2c2734891901a024451587b7102628ec40e84091482206c13d82591122164c51e48918dfe1cdc363861b0c3a205c407819b1172224421a4a41903a28fe2c98a2b0f6e184c51ec647044e285a51dc607101928e611f8762946f08e43ce4a3181de035c08b4a2b8c1e20345188a2b0c1e28d6406886b08321d8c519c02b12b128ae307880d145e28ac518c4170ff128be4068a2d88321d8a515ca2b0c1e1b1c047802b10d6044c17c8a27016d28ae3078a2b103219dc4354a2b9456204c50f82310c1e2034363886b082e10643fc87630a52023c089802b031a02dc177808701b2096a515c609103a183440a860f0b26203443586751036184c49084010c8928a62ac862a944f09d413c8086944b0df41844a2387d6203a510c67707ba17f250fc13f1279287618f84f29437098412c80db117524c611c879d04ea0bd22c1c577126116062c0803f0b05286612082390fca0acc3db4a1789b6164c2804a159132191c509c2a50f65284601e803b0b090b5e21c8435038a036c455804085ab0b5c02882d491630b1c4584a0f88ea11cc0204a0d88de11c40204a0b807a00fc14a43c98792163c2a985ca9413137c3014a078fb6099c3f84a0589b60c32501c4df0a01280609984f49233009c48c49ff83ee) (q (ReplayFast.packedGroup 6 0x1dfc0188ac50d6a1e0c5b684250ead1ad620b877e861f090c3c88aed0cea1e3c37386b50e461c8425e834d11f211fc579878312da2dac3c2848d091e2d9c3c488990f022da43c685910aa2172c472830f1149226633a86b50e46187c569878d0b222264307877896cf25b435a87230db12bce35a87230f220934245878515e62cf247cc78f15da23e45738782959f2b3c2388b6891f323e459ec4110f0123e633a86b50e462b4c4cf878c80b7223c59e844e80b3016c02c85ce91cb187c155844e803b15f447c401b91ca15a400d801d09f123865b3805f00c6238426c4b6f88d60fda5b6c11313652dae22d82d6932b137c4ca4b69959e2bdc1468a0c96cf017c03184d696cb11ac31d4b6388b6125c26948e591ca0a3c36c4b618c1e1eca5acc457086a13441bf837907c1157622b8b28889f165c323444d84d6113c343844d0ab618a2227c44f04da18b2135c26b0aba18aa576caed16b12d7e2c68a6896bb0fcc5adc30507260c9a5accb3b158910ae23083f6849f2624107842b049d2d5e1c9843c96ab183c3804b538c1e1ce25a8c60f0f892d3e152894e969b0ec41f14b4b876e0e125a4cb4908692bb6576824316672ccc5624b4981f610f25a3c0d900ce020a5a2c7b30ce61f125a1c60f0fcd2d063078828967f15a431f426584ca093a56cc59315b12cf615682ab111d2cee30787049673183c3cf47278e4e0024006800b0da52cde20a882c8d4b038c05b4455902a164c40c403388aa00cc3524b3580161aba599c41516452cc62208988965f0de41ef4b2d864213ea595c09701652ca619083f2964f0c6c1f94b25829a285a591c60f0f052bce23086370c762bcc16b4b218f56164c3d34b1f8f5216443d54b1d8b1a276258dc63b0c7215fc45c4b198b32210258bc12503492c5630f891a96270f9c4164b118fee0a8c3e44b0f87da2c36307886a9617164c3f74b09909a16444254b078fe216443f94b05829a2642581c1990a8d2c0607a82fa95ff0034004802695fb15b427c4afb8a3213d2579c28f11da22ac1d0843d15e60fea16bc63b05ae18da57cc9450fc92bde450863895eb0ee44644af380ce2a62578c79d15df106c3d14aed84861e1a575c60f0f792ba62c889d895cf183c5624ae58c1e1f1a571c79304861eba4b8c97107bd2b860a7899095bf18343db488d89be223256ec9450fd52b6e121879295b318343c54ad78f5a090c3c84ad58f06090c3cf4689855a0aac34449fb841e27ea569cacf08ea11cc45088ed0c711cf639e800d0012002c3454ad18c3e189441d4acf8c6e18ec14788a0959b1e84240879e9597211c564c41b10392b1e563824704821dda563c77d04861e62562cac5047a090c3ca4ac58eee08e43bc4ac38c3e18743e94ac1832a152255fc3b3077a0d9a55ec1a314352aee040828904392ae655c877904961d6a55cc23f047a1d5a55bc7c30aaa1efa55ac78708421dfa559c0f5022d2ac62c18041064613e2557c1dd03c2049a556ca3f0a892aae02a83b90a9a1b940d24aa98c3218543ed4aa7877a0ee41844aa581fe0282551c75d13c61d6a550c3bd06952a5e30b86151069264626f89909427284c54b4a9f854a0aa43d94a138c92278c5094a9395262a7642f855510a12a6e4f187c5133e1f0a54cc0fb01992a4e42f8a9310a125e63568978952f1f2c34987b0952b1b5435f8a9389ba138a4b5c96b10b615544264a898782171402884b88033006c00c821e950f013c02584b894ff17642f1854494e7186430987e094db03fc04f4a5394a61084212876894a71ffc211876094a30c741b049f986260d82468c8d1108100c602e803092d7154c2ac884a8e3720f4211876a8e1f1c3c41084190ed11c5e1fc80e707e51bce470845f0de51c5630b86190fa51c4610281bf0366151a387c41508461d92385c6d1082a1b2a378c00f0de11c1e30c89890c5215643d247058f461c0e20a879e8dff00f406646fb8a8a1b942c546f789f21b8609186e08de710b423186e500811bc603c86ed843e08740e081448dd30e0418446e58a8a06e42a646e1836a050a36cc67512d5005636c80148d971b2c38146c78d8e1bfa360c6c10ded1b7e35e86f08db71b6c38846d18da21c1a36bc6df0e1d1b5636b870a8d871b0c37d46d38d721bb2358c6b10dc91b3636a87048d7f1b4c37946af8d6a1ba2354c6bf0dc11a2e36686a880471abc3454017802e008a34ec01b13f1015e0e8869c8063005c018402d802e00b2017c017005d003600680568017002c02b40098012015a00ac71500291c0e38180148dff1bfc00a46f78dee0052378c6f100291c4638b80148e0f1c1c00a470f8e360052385c71100291bee37d80148ddb1bb400a46e58dca0052382c70f00291bce38580148dd31ba400a46e18de60052354c70500291a2e3708014809b013400a404b80960052014c0290029009e01380148047008c00a404f809e0052012c025002900ce354868b006528c61d180408a1700a4285491580be24524b1c67312c5252e30f894a9433163c4a048b1805222c24b6c67512d907b602c81ec83d701640f54151803e054219ac02106690f2e02d83ca93f306d4528469d80c21a724b3c01d12cd259600e8964869700a41a5434580520d121a4c02906910d1e0148346865300741944031804600c21f2c06307c90f7e03183de87c7) (ReplayFast.packedGroup 6 0x1c8e03f83f680c30ffc030805f00ba011c02280490822106420b87370e3e1ccc05b80b500fe01cc39380a304861c8c4b9c52312e52fc61b38b7706d11d3e33a86770ea20c043a74bef80be01740238045009210543a088e1134a1d3c18084190ea21c7c33a80b70e5e01fc5f6c2410e4d2fae2b583190a8a0efc1844be98566087406c889a97cf08042fb4b7b8a3a2dea5f2c28f11412f8e140825897c3154429c4bdf8f621f8457087da97bb068c2a548bf843e086c07288be97b7086c5ecc27d04fe01025ebc21f043613d427b80e5074222fe0e28040916714f40e188bf1435156e0d088b2889f068412c81e30a8d072e0e5844e84db18a4316855b04da1a1a5eac25b04c203a40db804097a70e8c074804097a3035c0664bcf979a11c45068923050618e25e6c63b0c6e0a144914bc791420a4c31d4b8587ba133a5c0c72b0016002400686de96fb19cc10085fe96f714842c54b1d87ba19dc26c4b1b970a10e258ac71f0016003400486b08007000c5bd48d78006235a57fc00316f924b6001892c803b000c00e4af780062e02569c00315ed2af60018ad28757000c1d549018006240216bc00305ad2ac60018b1a92bf000c4af4aad80062bfa543c003156129960018abc809b000c0264a3f80062a1a518c00315591bce00186f28097000c025402580060092027c003009d009e00180268053000c0144a0f8006283a2c1c0030b0528360018a0c9437000c50d49fd800628fa4bbc00312ed25a600189689247000c49148f7800623da4b0c00312c11b6600186d891db000c47649638006258a45cc00311711a3e001868e91ab000c46a40418006010245dc0031175228600188a09183000c46049158c3a2992345c3930705008e06d80cc8033000c0138025146219a433a86d70da2006411982b30542183c3548b150d9500660018a310cd21b5c48a80150096013436f80190d520b740118929126227f43454ae981ce11dc1f8836093fb1b5c58e8546926306d40d2468b95d21b52011c28b0436000c51886690dae2454145804d004624c40e1821d13fa1afc09f801d040a037c17a4019946219a436b86750da2245400a828b127a0874001804b0046006431f80e7179a0a84345891b0c8e1b2c2c9860b0d991a2e30e868b08c22f1a5e6c003120e096406781b51171006649880190b221b525e2c1b5044128c65e2828b125e000c011821b043a06ec0738a0f146202125e2c28b0c76000c1458023178a2bdc48a8639003a0e8c2c28bcb8386086a5e2c28b178a0bfa5e4c6d1178f106c3634bc58516038c31d4bc381be0bea5dac0e3022d2456339828b122a08040ff86390ae62b3e0a2821a922b000c339828b122a0bfa4fec01509c2160400186d50c36164432382a1004e009411986df05520a9c35486c104f60062498c0030046228414989310d82092410e807b0d61260e073821c9263008c00286d108362aec36340058006001200cc003009a1b5449889830e95001e3338636800b19d456740038032001c002800313fa10445da49fd8006001c00289fd0d8d2f062da8b92977f03dc04f4bbd8baa13525ddc30100292e860b481e117412ee617c82f50be219e25dbc61d12052ed630786ca976710d45d8c3c10a892ebe134862a975b044c17a4bab821613424c0c44513012ea62c98504974f098c12d4ba5834209825d1c40706c12e860ec8546973f078c16d48c5834223125cec1a704bd1af62c8874a8033006435e46b9896210d200cc23900321ae25cdc27504b12e660eb82048b2b12442ca4b978cea18ea5cac159057608ca5c9c1a10a8d27be30f89ee9723044c17e4b8f820203ec12e4b8d888218b25c5c053068d2e262c985cc970f02dc05980f102312d361b28b4d06d124fe26d893e970b0ee421e4b8381ea0462518c21d043618e431d807b038628c25c0c56d0ad601025bfc07f04392df6148829300812dee1418285141e01041d0863696f3030c21e4b7786060d2a5bac1b904bd2dce12d81b704c11a8e07784d08d3f04fc27a455f81ea04521e5c1030c4a1f521d5c13f0ada15ac10d821f01ca01021c6c619069f040c3ea43358e82002c00486d084e309c42af862a8603136c2c984ff0c26164c32283ab069e00843238b7301da136c2ac80590b96010c34286a30d3e138c1d58301071a0cd424283ca869f164c26d85590b960d3c2714b73839a285a5b8c0f7013924061fb83f901d2240246bcabb11ad2dae2948b6980560d92457c4df115d2d9e27684ef074924b6005800d00491236246892c96b321244f3884a92ab0f544aa4ad987b61362359c6710c6d1a260ff85fa861f044c17c424f8ce218ea02dcaed061e090c3c78689049e253c37386b30e42187c4c4826b08a2114c3418ac50c1e016c3c1424f8f02187c32482690c3e18ac12785590f0a1e242ae8ac7158a09145b387568d132b6423f82a50efa0aa43bc878f0dce1acc39082690c3e09143ab860f0f061244245878516b21a243c04b59822618ac3c785590aa61e243c6855d16b12d9e018877f16da105c3c14ad98f1e187c32282a915b21de202dc4930922016a579c1bd0409093e134861f049d1a2630f898904d6114c228868891f3044c26948a586a60c0c193405b8c3e016a34ac45707ed125634a8494913311c431d46b589a613641d983e0861f2b1c1218aed061e)))) (q (q (ReplayFast.packedGroup 6 0x333e09984f6999b279c4134ccb88da27f2664c8290b262092663c1310435331631d8637198715e457f4cc1833e002a65fc46b000d32f60b181550a6532ee2f784d2997309e413b8040996f18fc65ac28519670a0c0204cb18cca2f325e7c671179d32be3c18cad848e1f9a655c21f158932a62d185a50011329e2a2854b03ba168c59a46ab884e1c543554be580e60fda01ac03517c92f4e01a8bd297ab00d45ea48bf806a22fa5edc03517b52f3e01a8bce979b00d45e64bd7806a2f5a002c0350009000e01a800291af00d446b4aff806a2bfa00ec03500392bde01a8af695a700d45694abd806a2af200dc03500350eae01a83aa920300d448042d7806a0b5a558c0351561257e01a895e950f00d45434a65806a2992518c0351461002e01a800a801300d4004400d806a0032507c035141d160e01a8582916300d44584a0d806a283250dc035143527f601a89fc93ef00d44fb4977806a25da4b4c03512d1248e01a892291ef00d447b4961806a258236cc0350db123b601a88ec92c700d44b148b9806a22e2347c0350d1d142e01a850a91ab00d446a402d806a00b2017c035005d010601a8040917700d445d48a1806a2282460c0351181329620e8869083e1fec3b2802b02262fca651c03508c6117c0204ca1843e04c40124c9f81c22dfa64ac07f1929268626e89a0993b07040a44c9b806a04fc34f84f7074222fa64cc863054e1fca64bc4d309ae0e6c1f04bd9806a2f6264ac03516fe087c46b8c93838203a414d4c91838a323e0e18222991b01ec10e4c8b889618b2644c9810f09321e01a88a10a8d32161ba8434977b174c5de4b35806a003459a4c838c1e1f02640c0dd17d529160808a4498ff00d4234846d008131f622f843c98f731e44328617107531e6309861d107131de430861310c531d62a5854503ba0692639c0350016002400686a898e319742a24c6f83b60692636c41b101d31ae01a846508ce2bfc5694bc7806a2f1c31b4c69806a0c8459484f309ee1c5c1d181c30081319e242892a98cb0edc183838298c7004c1be81a698c300d41bc804108ba02f421c4c5f8022027a5f5c0f717d5317606f811498b7154c3d44c598202315e07c843898ab030c12f4c53888225d2628c5990f512a6e2958a9a989f1e7c382841702261e6c626c02b17e5312e11f8794989329a43d64c478cee2f9a622c11309ad310e29585fe988300ac1b04c3f83e617ea61ec2c305821c9a61dc1ff05fd30e601a85f70bea07fc1ed8a0d11da190261bc0fd00d530d64ec879698670aa41088228986302340254bd181ee01a45e84c2f86021eaa616c1b3040530ae01a84c7022227f42fd4c2982ae062a613c3bd123130960e0825898470cc42cc891e916700d41c083790186032c02088b30099308630989388e5f16643974c1f936e1ea260ec44513d5306e0b08126983311fc4cf4c178c26191260ac97d0f51304e1ca8384982303f41694c0f887e10d406e80cc98171f742ac87d697d701a4066492d806a00244964be189b6138a5dfc3af07220f8a5d7c299087e10d406e839f08f92dc601a800b001a002436d4b1786962ab61b2836707320caa555c02b031d2a6e015818c942b07844d2c0351349113630c844c92f314dc4bc45bf806a036402045bd8b7a01542df405b8426016a4fac61b13cd278e30f8a9a93a30dbc5f549cf8c3e28524e2c4dd17c109ae30c826a93870f04555474b8b321d2a246c61d091926fe30f89e29373076458b4063876e018a498c123126126d60348b7087630d941d883688d9b00d40058009001a1b324d8c0350016002400686c0935f01a45df49ad80e601aa48cc035123126960058aac930f090c39349858cfe18da470c67f0c711d5637082588e9f003c04147498c322eba3a0c07f043d1cee09f821a8e6f048c0a2405f8346151a02ec00f010d012603f8a66808f19a449740458b3a29a40e68732806b0124023804500ba1c9c01a87410836105439b89b10e7501763a48737006a1d0402f805d0846273a3a4c03513851d1600880828e67136c280472f89b622d2395c59113451c7e23f84388b4f19f42fd4341831e0634090814880c70c1c1a340618ac618da01ac05f0682018c0308737006a1ccc26888e100ba011402485a70eaa26bc25d8b290e8a26d44e8872f0e561d3c5b687490e3e26144c345a791c219bc39780610b4e1cda01ac8e100c21cdc4d289b905be26b43aa8417006926b647089ad0c8619ea4dcc0610e6e01743978425082e1c7c39d8b6d137d1d460d2873d8b8a151a1f7c00f01990d06030873708ae0d02030c9ad0ea2302c3aa89b900c6017c0238045009201844fa841d0e7613444d787330e7a11141f4806300be017405b80b500da101c4e283ee981b184c3244c0b882200d6031805f0e7600d425084d098130a844734c078b2e0abc5344c058c32099c31543ad810a08821d4c3a9075a172a601c59113dd26b64708667135930061c08434935f018c02f89af09a126b64d68754935f125c030873a935b19d43978061047626bc12489ad0e752ffe333863a97fb032c12f4bfb888a18a25fcc55909c52fde22589ea97eb032c21e4bef889625f20b3ca4902cd01865f780610e912fce05b80b500ca028a5f7c64307fe018c02f80450092104420a84170e6e1d043998bef0e8a157425d834109a1) (q (ReplayFast.packedGroup 6 0x3676476863e9b37337410d4d998fa20f9c3e74d9780a6004c007860f0876033401e80d7064a0d5c6cac4d110d5363e04e80530532003c009832b007a35c6066843c9ac318fc172863682f70a6421e409d80aa05ec58d8257013a13bc29385191ac1143e42f886512f2214204ec50f1636094c31f809d07722f740bd8d710952126459b8ce308fe24e2671c6130c36217204ec17b0a1e2c6c129863f1ae2030c12b8013001e10d41b883b707760ebc19380410a3e14ac04e84cf0cee338c09a8ac6813b010404e863f1b1e19f42fd81bb17b62b1a6c9c85d0e96215a04ec053001e10341fb860f013a01fc5624d91909616644244d719636030c0298013095e22741b883af064e0d6c3038d711b0b19ac2674d718592010415c811907ee2fcc5a38d3f826a2f6a287cd7f02f636446c980130a4a0c941c98bdd073214642778d710876143c12b82530b1a1764093821b099e053469f8d851b19364e29284af0b5a35c42874d9182f6004c1958299065200fc1cc851f0a5610f421a82530952126425783c100aa18fc1018d8f85661842101c2030b4d08b6093822d0c21363641f8d8b8836205201bc84f10ae1e4401b87ac9ae735cc4114d89907e12144124d8790c620a424288429b0b264428288050662209a6c1c86310aa264442d46ad8d5a212c26f88489ac3049c116816c9a8f219442e899110ad1426309861510bd05ee0bd80531ac213bc2848b1b06420c8c12b82530186049c020850d197a351c0e38d8183f614ca284c5091aff12a46adc49910d514266b0817b1ae214241ab8d5b10d535d65ee85bd078514266b884ef02f6004c192850f07262f7421d85bd04ae14240934d7189de0154009860f086a10e4305837104ae0c94093852902d935860bd8b1b1afe10cc1d78d611ab7133c26882eb1ab535860bd8b1b04ae094c6bf843300260dc419380c30082360c1bf863f05420c2c6ba852f1ac204bc0e381fb1ae235f66af87ac9ae336044318829108612146b84d758a4635bc56b896b054235f42868127025235d46b14d8380aa014c305860f0a5e0b6c09781fb038d35fe58d82530c7e05ec1858bdd086a35fc6b64d818e0a2cdc436824106021fba6bfc47f054235f259bcb37108d35f66068a929adf04d46b74d7b905210544214d798c7e18dc13d867e9aef0c0441f4d75952613a46b9c485107935c64318c770c9135be28681269adb218442e898f109d35ae4098817131e20626b1c8231052263c413417b895e05ec6b18371196d358e21d82530c7d05ee6b184ef1ad62c6c190832304ae094c06186050a66049c020817b038d35ae6b184ef095e0b2402a86051ad614a40b6812704ae10e26b5c013064a35a61c984349acf2184415880910ae286442e4d658f4e1e7c3d587a914321e6a287c4ef00260c941c9839908760f0c12b83490a1e049a6b1cd6304a62c6a6b1c4af0ca61814297852d06ae358c2678bae9ac72c6c18e82570186010409781c702f6049a6b0c131175e0c745ed4d5f84821fd26aec86f0f29356e21c82530c7e19ea6acc2850081355e3058d55882e1b2a6a9c0c301ca097a6a8c03b01c6039c0068009002e24b40578b15083e108c3638c7f0da1353e061843908fe12b42048d5104b618fc6a74d518012005c07080e507ee02bc363841f162935360cd8d4d0082030c47e81a1087e10f423f84ad11722f546a7ccfb18422dc26a6c19b0342068c305803d06f235346a585450ad60e8c450843d0192032c67d800d0d9a2dc45ddcbbb0d7d35361bc819b095235344618cd69a9b0de40cd81a311fa12a41df80cb19ae013c1cf83089a9701041bc8a309a93151c2b289fd18ab2f6462a4d4783be0b6a6a2c0f700d2028a6a1c03d007e0a726a0c677188934fe3d782390f92055456d49278a4a249a69ec41b0822211c24b882c913304fc11146d98cea226436c4d3b8cee044c69d82ff11e607e40ff8d3d09a6135c68e83db0062010407380b69a7b128c24f8cfa9a77044c33b8cdd050e0f6c56c84d717a6128c24f8cfb03f20bf467e85fa99f7002c67d4ad98cee2b6269cc399073e136269bc55909c934d60fa8d3385760bf2698c2010a420632697cb1b119210f2696cb1b087a23241fd4d2b8b4616944964d298bf617d40e881b30a4e080a693c31106c634961c883089a47010466e8c8c9a4304c46144d1f873e337268ec3dd09ad346e3ad84190f7134662938c9a9a2f221c03f83f7073e283c57f8d158276088a689c0951259344644387b69a1f15642214d0d8a3631a2685c02f0309020e1fc8717010534260ac82329a0f13041f94d0583ea0612681c0930465340620f841d0ec133f667c8cfc99ff0acc12d4cc383aa17ea127c6371986093a67ec1010782078c67dc009001a1b5a67cc3c10202078c0054cf78b6a16cc4964cf5870231d2679c00d0012002c3654207831a062c0dd820699e3010419183f299df06ec1024ced98fe0fda675c031016933a60a088bf09f1339e19e840c98c312746304ce583a6081266cc411047233644114ce380aa014c02080cf06fe337c1048ce18b02071a66fc5f10bc6071a66ec289050e010266dc14f19b3183c3df4cd7887210d4061837900811a36141868c97ff11ac5ff4cd599aa1d7c11d875a99ab092411f87b28abf13642af84ce99a7188c31087d299a318e431b847315fd) (ReplayFast.packedGroup 6 0x217c405886310b2286441648d7813a36a4191831b1c9237e40bd8e3b09de001c150852711ae0b740268d9908fe370c6fbccdd138d366671d8ae19c420b7246bce49013a149c6d483231bf205ec71d84ef05420aec570847f11ae192467d849915d9235e46b821a95c3001c0bd82bb035602746d4832309de10d469788c907760ebc71a80c100821a240ff82e5038d282642e87c710ae2b843c843c990be2194405886310b20f24423420d841a37dc3cf420d841a016c3ed8d9914121f626fbc7970f2a1ea43ce8df70f4d36a67248e3b1b520b7402a88c9013a13bc1508435087a11fc6fd821f1cae2b1428e8611092e396a72ec7e110ca1ebc71f87489cb737e472cc64917df2fbc4324e5788fe37e42938dc297df217c40e886317de211a5efc7d917be1dea6d4c17b1c76001c15d860f1cae36a421a4e5790d6126400680091cab33cc729c4110d8d297e4af8a5f0ff136a646483af1b51394620b84110ff13916722881c963f2c7c3d74e4f87260c141924e4d8fb2164c3ee4e4b84861eb2724ce3b1c4a181c32f8653086a23241d784cf10d5390e66e82209c83071c020417b9c8211fc71d817b05b201544648623013a13bc150843d1bf6087c7214e478fa2016c3cf4e459016103c4164e438c9238e257cc47f1a7a257c57c87ce9c8338ec0bd8e2105b138fe42f855310c505ee32f817a9c7b1f9c3f187ef14321fca71dc053119236ba132c20f04c938e63fb8e3384821eba718c7f10e961fba717c41f0ee905ee3048439086a03e4464805505a5027600382a118b238bc69780cb04a618fc71a843502f60ad415c8e191b7611fc7198dbb08fe027270ccdbb1ba711fc2548e3082f705ec71780071a5e032c71a843504a618fc62c82a1061638e470c82db173e01540ea804d062638ec23f8dbb1ba538ee24b860b1ba219f42fd852c9c330b2c44e800d1c3138e6164830b1bab11fc1508dd49c6b2324182804e9b4f316471a88c9075e369a71bc7db0fae263c3ee4e359c4e10da628cc510f4d38ce24c8e318c9233ea49fc851105a202c49f88589c5f05ec62c8e249c5b01547024e2b8fba38a63a487aa9c4f37ec1fb4e2587ee388e6fd8d2e9c43015470ec8c90869386e42e8e158b32215a6e8c35707320f7a0bdc17b053237440038e151c360a841858e131c39387e36a86bf131e005270ec2990869386e14c8daf0616227400680091c332dc454ac6d50d7e155454a48af829e22ba70ac17b05320a84165843d086a094c31f8e14910b21bc4424e178836211a70ac30b1c2711fc6ea4e038fca380611d87b692bf104420e87fa82f70a646d78de70616257c7008e0305b205ec37f843508fe0f047098e0b8c460a847054e138ce6384417086409c070a646d7889d0dfe380c21b4e01853236bc1508df91c2605ec37f8e010869384e14c889d1c0f10f437fc00d00121bfc1954e0188fe12a424c809c92bf3804703895f05ca18fa708c6730bf5383e011863e9c0f014414c8e01086a380c16a862308fe07540f180551bce0a841858e071c15383606d8bea8c47188c30f861b0fb5188e3f0862310bd382e3248e0990a2217c4c788629c0f17ec3388e058c1e12e2701c6590c6d380614c843508fe0a84185865f1ba937fe09481849bfb37743d74dfb80ce36aa6fccaa90fbe188c42e4df784220f9c5044df580d2027c6d580b69be725ac3154df19b8a2cda6f7c81b1bdb106c4224deb903610444154de9900a107440b4de786ae0e641964de5873217ea6f1c411102d377e01e803f053535c61a983030651001e0038c59001635c46ed8dbf1bbd376e2778dda9bc304d40e34ddf9ae234bc129863f000e232421a847f18b2002c16582a1061637526b8c00718b235c40054ddd84721f226e9c6491016373e20b882c9b2f25ac6e9884e9ae336fc0288d71001e365c6974d71800e004c6b88dcf09de375c6ed800b0192040421b88c906f2068c19285470a3614942e24ddb83be37660ce81269baf0b2c166800a9b9f35c4003801306560a64194803d007e0d6c6e784349bab36ec3248a929ba721742a888609b9f040400582c505960ad40ce8919001e373c49b8087024e052c2958dd3014602cc66a4dd3892e10f433f82530c81374631f82530879373e5ee847f054236ec3248dcd8fee08ec3e44dcb8c92214442f84dd09cd3726424874b10952a4e54988649b7714246dd4dbd8f26091c3fb4d71800e36f42778d71119236fc00581011b7e315c0054dc794e6187c3ef4dc58c92191c6c385931b1137063e7841f0eb936fe0f181db0a8d35c66b88dc1020236fa6e1c64915c5370621b80bd1b7f002c48c81db024d36f6009832b053200f46b84dbb99c621926dcc6ad1b6936de33b85fa9a7b34f440e4db589ce36ce4098db18822208a6b8cd711b5f040407c84369ae3003c6b84dad9b36020409a80409b570364066409d8c922cda003c007013a014c0078b1b1b2f033406c83f69b1f049c304816c800f027402a80530026363c6cb837106fe0ebc1dc83250a3614a4292800705ba0b643078da990d6369e26782eb09a1001e303886b099e001c3378da9102e206440a87811036369c3f24da99b4610443c1882b104a209c3f38da783d2163c6d2c5530b99368e20888289b4302cc05a80df010d367e3c8823d0f8d365e04e805300aa227416e8d7f1b2d))) (q (ReplayFast.packedGroup 6 0x2fe422b846307e211846518313182208b47448ca31c76382a744ce8d1c77014c0288e891c762c0a746c6791d1a078c16c8a8d0e16002453a837f0a5e10fc0fd8beb016627c417f81b70a952a360cc8a8d00153a3674682bb1cf70464172c0b70e1d08b6651846108ae147c295861105ca16942d1822d057a002c3768aec845b39ec7448199045a04d45764e9188461d72172cb031d1239ec34482e5043a2bb2744c0fd1d113046003833516ae2fe41898ca307e2115c1ab8e13073e229460882c305823a3e74685b71d17002c7454e8d94de2c0c745c0090e1530463048ca30cba3042743c26904ce1e62608cb0318e236fc21882d318223a1a744c0f91d0f01ac0254e858fae23fc3f64e81966a091c4d84e138c0e0cd40038e13020210b40bd860f05b9384e19a8007073e2294307840d01fa382e6df82dc91cf365c3148d6c866b0c2c1508e0b000e0cd42308e1311cd39ee16c867d1987078c66148e79cf6001c1cf88a5066a118c7058e7908c237e41f8845705423a044738df10a462bb47418e1105b1239e19a8e8106ae382c003839f114a118c73c846108ae328c1f8852b11ce2bb41cf8e8399ba0872473cb37054219f44734e81800e2d5e1cf8b5b16ae0c9a473cdf911ce17ec0dd81bd03fa39f61108aec9cf7001c02a88c916ae001c19a845700aa37441cf88a508c6382c73c8ca308c20c2c193835b03c601446fc8e7b05aa39f4356852315da337473fcb7f0e1d39f6737868905d62fcc3874e7b83aa078c15082bb0cfa17ec3068df09cf339d4307840d119203f473bc05505b939d62068beb087d382e32f8e0a9ce7365c6fc86289cc32dc454ac00d0016002454a4e0b800e382c716c011060a1b2a705c3351c22001c651846108ae0e7c185832706ae382c71686071cc239a47378e718c0a1ab2737cd9709c621b2736c8451cd710544154e698cda16b43444e618c120b4a716ce11119200243654e1180a603e4464843e9c17001c19a835b07e2118c22b805500a20b3c16088c9023210fc066806918b302bc66a4335800e0e7c18582991bce2594008809d066a10fc32f810108fe22e462c800d05b20f047058dcb83fe384262cc45b117211fc0ea81db0c460a8462c82d511da071c0948dca98b304047164335800e259414c830b066a37540038bf9853225945abc0110d97027421f46159b2e18a219ac011013a197c21f409d81ba03e406640078542001c04e83350c2a13bc6df8b570d960c6c62c8d5b1cc2397c02786db17f21b5a730cd5b1b7e22dc66b8439009e066c1298547038e177471dc5070b89356e32f8cd7033619742a34b57967e0a0c142825100820e4c2a546cb813a18546df8335000e0a843658b570202397c6ad83151219356e5ab8101013a36fc36580070542393c2a283c119fa003462bcb7117f3184c2094b57813a0cd40038c01116e1b1c0128029081a3982365c65f066a0ae4164809d000e300445b86c104761b7a32ccbd90441185619a861516ae196462c83350d9638ec72f809d000e0a845fc8313121b1b5c36d861312192fe65ad843d04ae152a5abcc59066a1b2c71d8e5f013a001c33084ab0936222c38546cb98b20cd404e8007180222dc66b84390d7e066c129863f0d96151c36b804d009e2dc41508b5e8d97001c04e8335116e3004026804f18b210e4129863f16e2335c0cd8c01009a316402786050d9a136c18585470b422fe400a4659866a027400382a1053236bc5fa84350cb215143308cfd07820034365854b04a218fa365c58d14d21b6a32cc1e31116013219ac09d16ae36fc62b8c590646390432c8b5718ae0c6c0038c59013a36fc72089c3001231cc15086db0c320cd4209c0091ab50cd662b8c59013a2d5c6df800706360c8472089c300121b0c255849b0d96104c19a4c57813a2d5c6df800718ae04044e1800d11ae0c7c7348b710cb318dc6ce86589cd30404004800d18e611fc150861915c2399262bc09d1b7e001c60088d706a6315c7338025081a398a733ca910011235e72788d7064921a660086c7086a10e472780cd06ae035c268886896af02740038b5718b238ec733863f0c6e390417286598cb20b62733ce3b000e02745ab8c591c82399c0048e271635399e23f8007013a2d5c62c8e67054239a418986db0dae29cc3244e6996b610f4066803b18e9399e003809d16ae316432f8e419c4e10e271dcdbf0139381e2738dd38f7e08fc3b54b57853236bc0bd8b57138610d25abc2991c0d235e01f8c7482f7078c2a2409d82f6027430ac63f04a60a0c1428b5700810276003809d02f60a8446b831b1a5e358406586db0daa185432f8d5b921a1b5a46bc007013a13bc0bd8e411c760a8446b8dbb1ba6358423f8e5f1ab6399632486d69cc71b1c730c4110d95374e6dd8dd31ac1390602a81db03aa23245fa843d009a094c06183191c81397e00483b917e9356e6ad800c9c930c7c5ed4da986322f6a6d3c6c70d96103c3614d61916e38d421a48d791ae2b8624d84ab10d5235e1658e3b116e181c71a889d001a39520bdc17b1ac202746d48323063639246fc817b1c7613bc00382a111ae369c16e804d1bee2b8423f8e578c9237f2710cbe514a52b8604e817b1b52392471d88d715c2369e1908df90542369c23f860d0c1e19246cc4da7864237e4150860d0c1e36646d38dc49b33) (q (ReplayFast.packedGroup 6 0x4a410d4d5d9b7a1ab41508eb51b9207540e3812909cd2ed604482e5060a0c0c6f38b8b061604046ea8dbf1116168c0064b8b85960b3400684af0b5a0f0a172c089000e0e7c22082a11c0a115c1f8846119460b9473f8ec30cf2357427783210a3a3a5c6c9860f1bb62e2c15b827703f6071c12b819702de0bfc0c28bb5015226b400b4ddb8112001c1cf80551bb60134065806b0812277a6c9cdbb1b8a3af26aec0071c0a115c1728461073e39fc7618ca307e2022415088a5064e0d6c2918d5d1b263a5c6f84d9399460acc230844105423aec74b8dbb1b2e37f43148d929abb118465184411cf63b0474b8dbb1b2e35743148d5e9cf7115c23182c70c1e39ea6f8cdbb1be13b0e293852b064d39fe0038e0507e202241cf8e7f05663b14277865915893af642f886312fa219273fce7f05ca001c7028ca308ae02241cf8ebd1d8a0c84299860b1d863b1c16d8e1182023842763c05500a2376c25c89df00993b1600380891c0a328c172844108c239fc185852f11ce3b0e0cd85070a8d239e6dd88e69d832f6432c81b5026a097c06480cb009a0b6a75ecebd06423afe30685329d7b18342974e7f800e38141f88089073e39fc27786591d7a0acc5624ebd800e38142308e7f0a320c8422b82e50cfa3adc43c8b8b8c1e3ad45c582da9d6f01546e88cc29cff001c702845719460fc4044839f114a3adc1598277158a39fc75dcca304ee19645bf81b504be10bc75cc9b508193ade003839f064e147c1ab835b114a0b94702846107e2118c22b80890cfa330c75a8611058e39ea75ac60f05b603f4080840c9d672f6410e42e5800e381422b82e51d630c84757c60710f10b960038e0508ae022415c8463059a04641f8839f064e0d6c30382e494df12bc2db8a6e9d5b1ab47374eab83363a962d085469c0b001c044839f12ca259c27785291c093a5e6df819b1d1b151c2a58e5786fe1712702cbdb158a0acc56349c3961a2b1243dc7c30aa61f1211bc8b905062ac20bdcbdb1589022600380891b7e05ec009833513860404006417b800e08dc0448dbf02f6115c74b81010de60b741e08e0482f7001c11b808902f636fc277839f12ce0d4c1ab851b0a52149474c8e5708ba116c020887b0c1e3a34751ce131d371044723882c9d1b366c746821e9d3310b42a283c10b893a5e11b808902f636fc27780071cae0c841f88e5b1cee0b7407e821f158a14741a3840d10f1396e307887893db27b43e84e5792ce0d4c28d8b0d10f70b7407e8653881a184211bc089000e08dc21686610a8908de044817b09de001c1cf833510f6115c4b383570a5236fc3298609046e0b0c56342379b7e0b4c6228c7106fe30f45c082371629194e30486531b360b4a329c0f30ca6135a43dc60702f621ec08e46cb836e088219ac01107021b2a044cea302f60cd418d831500260224080800709de0e7c72b8e5b1172116c25c805505b206ac4b088ed05d2071a72dc62308823a6472d8e969d33188c08085271cb62bb474ac499098212fc661800c9cb7110474c4e579d4605ec0448101000e13bc1cf8e571172183c74d4e578112125c751817b066a0c6c23f82a11cae2bb42938e5a9caf001c0bd833506360e7c044849708fa13bc73c4e0b88ba010219ac0071c1605ec190845710f23a8c75280071c16115c2308df907e205ec190808908fe13bc1cf82a11d2a14cc30782d5066a395a754c8091d4f10844224ea59d46001c70584570112040430584b90c1a39da751c65f0111382e0448101000e05ec277839f12ce14a4292865f1c1622e422d8b0d1d370b5416e896111da0ba40ed81c69c17188c7058e13158a104469e860f1c8d382e2208e0b1c5b125c73c847c8113001c71680889d27205c749881c9d2f3a6c74b8ea19312305660a87aa9d3f2b8c74d8e4700b61e74207879a9d3b0b8c26b4e9b8f9e1f3420787d09d33086c4c58e9790362024207882a9d271d2c40a4e7981ce03a4110408982f6001c0448e931d2e118422b8df908c60c841508e991d3a39dc1a38e791d3539de0298e769d3b37e43078e9b9b8a366274cc3f109de14743068caa9d2f001c04483f102f6115c2778e958a4e087c5764e938112181c003817b064238ee22b8878913325f43ed433599ba2262044c17b09de001c4b3835b06a60d5c28d85290a4a0cd4044845b08ce39e443540898c460e7c04482d51c76039c73c8d9b1d2538ee3118e3b08ba39e410f8e93841a2b8a71dc39f08fa0374435840d01fa10fc16e8055119102261cf8e3b01ce11f40208e8d1b36021c044806512b13a3633d84d701e6317416c81df03b607540e3829700e23a26093804c9c77183c117821f016627cc709c7cf103a016c3ce49f3883e10443b243358c0e27cc303886b08ba0cd43048e12988b19bc6224e139c2237ec21f88c900aa0b4c33784d702260b8c10d80889c17086c608c2630c5a37aa19ac39f0c0e21ac22e8041088218247088d9f066a0b4c33784d705c62d5e1118ac4866b37e40ed81d51316071a116c2410f5905ee0038335045a0404216817b16ae222c5fcc3c100192d5e19a8007045a10b40bd810116ae328c54683f108ae10bc709839f064e0d6c5fc84b905ba0b6451f83c10a9201ac49881b3045637dc0c28aec97f319843794b5792ca004c4e1800c845b384c19a8007073e22945ab835b06ae) (ReplayFast.packedGroup 6 0x31d2274c4e90c1206a41cf85a112ca328c76183f10a8e06d40db8b56985b00244c3c987166913a60d485a1000e227c2748357185a19b433186890bf612c40fc854700160692616c4e90a560d5c0d485a10a8a151c1bc829907ee2e2c32885fb03a230b25c5c4391c8216fc0338a6d9606012a437cdfb044106a64378c590d6606a232bc2a90f6d06a64378c591d0a29b4627832b007e0a6421e803d1532003c0d4851f171614ac0038ec702d6184407d84a91b5218dc2ec86569d8f31645868c4f9a5e10ac5cec0fb1bf529b64378c591d0a2d6c1938329087a00f454c8067085521be5c58b9d14da21bc1ab852b176a12746278e239c461a52627c30b176a127424c8a9311920cac21e803f007a11fc3118a991bf636a40078145189e19dc0fc8eba989f377c49fc223158d21be5c58b9d14da125c24e8bb5000e0c9c194803d007e24fc7608875047208fc7628723189e21ba762c765082e1d82760cab90e462b1249fc4970932232424e847f0c461834298843d153236a400781f702b206a40f2858d0c8a24fa536cb9d1716001c760835b0a3e14ac5368ab91d8a0c747638ac49d8b2ae44b2832b053200f421e8a9917d6019c0594a6d9d8a0c745368aed1d8f32543914a6d8c1e2bb43788a3f14da08cc090821f07e2020454c8d2e9d8b25941958299087a00f454c8beb01f6003c30784b900aa05a41194ec196b60c9c194803d073e31f47108a989d7725342fd4eb98f9a10843ea4b9d973a38642958eb90cee2ed475b4eb99c322ebc18e8aed19ba216c1f8821c9d6f0d5c2674e958fbe215c42e87c70b3227625cecb9d176a3a1621a885b053139663eb82a50fd92e765c58baf1c3214ac72c8d9f0c462e7442d4e599c322ebc18e852b0c1e2bb4703885a9c332d6c193839f0869381e64a870e9b871f6c15287f097172e2c4cb8c5988c225925c5c4e906ae3164304852b000e0c2c5c5866d1b8637542d78df183f217ea6eac4af096239826e1c66d175e198c2d785ad0bba216c4648463087e36a46dcc0ef05f936a600480cc98b3126c33584cf176b115c4b24b8b971612c425788c91b3e2ed44708e24976b2594195843d1bbe37ec10e8ac6973b11041724b8b9b3e2ebc42d88e1888237e4172485b886a390402988c88caf17c40f244e98c0a2d6c19383290a6200f41cc839f18fa227435c8435019a00242d781f709cf19442fd42e59d0a18b44db8a068413191c0bdc17b0b261644429417b90aa166442d408989320f0a003c089000e0e7c17283050606238470884e709de0c540bd88b908b60a0c5588d5d001a08241f284e90cfe0ba40e38257030610fa274cbb50cae0f0a104c2e50112238470884e709de001c0bd88b905063574006845b062a0c0c1828b8b030712a443c417b85ca139c18d831509de02244708e1106060c14003839f09d22e7422e80410306082462c86110a3a05ea6c0c21b158935760ed81d5038d316624b843f04ae094c0e381d50c16360416d4209873e0c141818e11062a0c6c5ce845d00220b14306860f1b5200342de8087093208bc1e184cd016237a44f987f91032205450c880c8307117400882cb05920ae45da800d087e095c12981c70412060c32e860704360f0c0518087099a31625fcc5530fe52e76150847d018610fc23f8bb51b763962274c4e709de022417288e11c220c0c1828007073e13a422e80411d2a2e2e21f825704a6071c2f98db889d3139c003839f01120b94182830311c2384418d84e91b76149c27782a108fa030c073843f0cb211fc6e145bb858a2e72274c2cb171600341d983d5087e037423e44e781120b944708e1106060c14003839f08820c2c27384e908ae118418983e50a5a16ec47348e1860a152c6df888b04ae10fc0808bf889d3001c6f384e705ca0c0c1828089061638442748d5d1baa16f458488e1056a003425483c291c322e4141845b11c137563038b089abb182c584cd6b0822358a2ddc2cb001a12bc2dd83c289d302241728e11000e0e7c1968de709ce0c0c182844105420c2c6cb8d5d175e11740208dd51b7613a4314885710c2244c43244e99baa10fc12982570a46183427482b5001a141c1e144e98542373416d81d5038e04a46cb8df109d22c226f8cdbb0c8e36f26eac2cb0c0e00341e185bb09c71ab46cb84e31b6535766ea8bb5859612bc00644e785ca0c140448007176a328c6ed82e5176a0c4c0038ca307e2118c22b8303060a02241cf830b1c223574703853103fa37c41598611194609dc15982b5054211843568ebb1c3210fc12b81c70252139a75ac7b51cff10843de44e789ce39ee3df82390f4937c60038bb519460b94189830b01120c14181845708c60fc42308e111aba396c6f84e07800e2ed417284570626381630588789be319f475b82da9abb004416582c90572181c5c5800d0232028c2f983b30c0a10fc29886ad04ae094c0e38129030202bc7034bb585ca0c140448007176a22e46ae8ddb8336152a6aecbb50112001c45c845b073e0cb428f8de705ca0c0c182830b12c60a0c5c58d5d1d6a21aa6aec2a103b607540e381290d5a2b2c2738dc8976b001c1cf832d0a3e022417283050606379c5c5852b06162ed45d7843f08ba095c02088ad1ab936e666f81c7198617746c9c3c30019357612982571aba0acc6a08eb90c2135766ae8db9158e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc5da803d0a5e2fac7754bb586560ca401e803f0a46033400786370c7e19d43768294921b045c62c8e8508fe06a4185890d176a188c76f4bb58ca218da486c11718b23a1423f81a90616181431f86370cfe0a2c3068e371bf91bc63df87c3131e1f1232dc0cd19820f0421d4117822e2ed432d849d1c3210e41ab86a28cb706a437881170cb6001c5e28499092e2434296852f06b60d5c5dd8bb51e1a0a645dd8f0d06f20fdc76881e103ae06147888041025e013403282330c213c4606f80e509b23c3e17a867a9da33c341bc8ee10a8e06547684f0d8a8a07742a5490d8de2045c32d8bc5093206a45da8e9501f614d418e8e990012002c6398cfb121a0aa430686de9d3316d47708547032a371676883f6978b045c5da84351c820a62559c239048a1d6a537c7d713b21efa32dcbb50936386421a843906ae0a6426880ef1c81045e37881a9178a03ec29681170cb629bc559805300a212b42e28dc5147e3a641fb80730e1d371618e8b031d3201046e283f6956706a43788bc501f6045c32d8ab3151229f425c4ab383521bc45e280fb0a5a045c32d867915653c2e76385930f8a26fc3ee4ec78fb226fc3e04ab381f612a45dd8a6f063a001c55983f7194610b40ca854a956712a45dd8ab31d8d3c2609781849567183c5594bbb80122eea559c03b032a151c0f08f07009a01cc5594bbb96e21b340058bbb19f53c0e0ca8ef300993b1e020807d01ca01dc06f87510c1e3b1a3a8c00b0ea13b1e0268ee103ae0bec66a4a6f92ca0cac14c803d007e3b1a32dc6f1022e196c5374f018b722b02537c1a90de22f1407d852d06a60d5c5378607022e12c4435831d07ee3714020870f17ca1c2c660812f00163bce0a9812694db00245364dc580fa1c3a63ecee1009929b65b886cd00161afc00a855917c1045e0d486f1178a03ec63e86790a5a2ebc18e835306b6001c781846307e2328c08b8f0114da29cc33c8b370e1e1c146e28239048202cc5338ef317d603c40fd843f05ee0dfc0e0892d030a0564633c7bd082a1ee2536c7df10c220ac42b884510ca187c63341179cea1034307837f14da24b40ca854703c23c1c0268091022d3c1e097812694db014404c85c514d9045e496811703de0bf466a4f0580a217144a24f03886a0dfc1fb8e4117163a3e02885c498fb06a43788bc501f614b45d7835706a6181c63e83f11946182477e8e8f1e021c3c3828885020e299a780c13b043d302e317862d0c32302a77fc7dd13121eaa77ec5b91df706542a34ef9818e012a776c5590e9131f63788439178a03ec0d4852d0c0e2ebc1ad8e4101de03dc05a870e81f7148c53a8e9516b60c9c70c854518fa00f42da80fb1b512f1637881a90a5e3a5477683f1194614bc57685070a8e06dc5e24eed8de206a429a852f1d2a182c18e8eed0c0a2bb41fb80790102141c51f8b0300813bb637881a90a6a14bc74a831d07ee141c5c54e9594ea25941958299007e152c5a48cc118e934ae21d84d101de0332378c1a91b2e001c18586f11a563bb4220839f176a2a4c19385230d5a39bc30789eb1d293bb642d8eec9def04ec10d4ef58f7e0c043e24ef38fde39643fa8ef186021fca559cab319aa07d417e4eef8e921e8a776cd2b06160cac1948299007a148c21a843d16922fac6b78499092e36a4775cd090c213b7e7048d7782f619126b7cd6b1ada2a4c20d883d1aee210a695c30b1a560e7c5da83270c0e148c7564d2b9a560c2c4b283290532148c21a86070d5a126c73746f183523b7c42d83f119462ed4576852f1ade182c378870a9adf35bc09a86ca90b7216c6978b9d07ed3b9e1dd88c89dbf14bc4b2832b053200f401f8435087a3b3454c800f0c1a05146554e3793c638da695c85b1a5e0fdc2588dfa89d30a6421a849b10d506a62748c5903523b0c295839306523b3421541a983523b2c2748c5900c2258c31f85d91dbe0c742158aff01ca0a540db8c868ca71f2c15387b089d313a4329839f176a3b0c576839f19ba259465181ff0352001c69585d905ed34ae1cf896519460fc42a38cdd1789194e27481a91a562d241bc829916b63b0c32985dd0a863ba45768ee707ed3ba60858b1c9dcf020403c8cdd008237840254653835234ac5a483791d860a644a2843907ee1274576808100f2194a695c1a91a563b0c295803d007e0e4c7638e189a5706a40038ee70b4a32a42d18a151a56002c357823d04662e02773c1a91d960d5c2748edf063a3b962a383f71d9a0dfc7708ed1036606d46db8ee39b362bb2770ccc10a8d3b7e14c854489d313a41cf896507e2328c7618ac70dda3b7609a821e9db703fc0354ed98332152a76bc6c1048e1aba274c4e91d8614ac1c983291d9f3b341fb4945817a031c329ca6d008113a627481a91d96147c1a98ecf128a2d2414c83f70ca63b5625686108ca710e406c8beb0ca53b3e27481a91d963b2418e83f70c1e251476785d91dae127476a4ed79d6e3b565638ed38e461c3a4c9c7f70fce1fac6e389929d9f2e2c23f8ecf158d25160d48ecb09d23b241fb8ecd06fe0c74720847f1da6169467d8c73128a26c2769c5471d9e3304768819518593b4602081a500ee0132767c08100f2010458186d70d821aa44a2cdc712893b3621a8b9d08793b2e5ad85310b3e1512764c32b053200f401f84351d8f10f454c8b57801e) (q (ReplayFast.packedGroup 6 0x2c4658887e095131f7c3ea844b0f9d27b63ec82a50fdd177603485dc932703fc07b8436930f2c4c40e490d9e1619122eec05311922d22082c99f0fb901a607d84ef000e01a4293810506461bfc4c385dd132627b42a38ee1121a10e45448dd10dfe27b47724a898cee37124f6c5a519522e0411e8b349327177407d8105171601a42778ed08bbb261c07d81050dfe0c8c5c580690a32149c2778007052e37444c985dd128a3a6a2eec5dd0bb236e421c80f515120bea4c9c5270a3201440b68297169219f44c9854313da3a6e76a843893db031c093804a930f03ec08286ff06462e2c034852709de001c4f689871ba23b8c74d867d1325261e37f8ed10cee366c4c385471dc2243421c8dc59b8a1a240db81ff1dd7131c17d49878b4a32a44c34ed18dfe3a6c2a38ee11dd6371c486843907ee3b444d88c73054a104a486c90d150e06546d44eeb8dfe33ec76883f69d3716342d289b118e627bc67d49ed81f6041419180690c1e0a5c2928878932734a42a34711932627bc3ef89ed0fa90a5e24e8439128a03bc2ec85db09a9041607d80690a4a393c46b85450a96168c5a48cc080d303ec2778297020a01a428e8d8085e7127421d80ef09a901a65c58105052e03ec277800700d214cc32d83230dfe0bcc388867917720fdc06f8041137307ec17b47118e223a644dc843885e71c441794bb380fa0fda179c2f300120fdc78680771da201042a181d7038d0bce1798f10976301f467647518cf6133a388ceeb0c2101a603486ff86fe2eca034c00701f613bc5c58297020a14a437f87510cf20c7c3888069097210245d880091e1a10cc0358e210082037c5dc4e21832a31760f881c697630bcc585c6af047a1b7a388c05300a23c142e2871105f603d421c4751971604144dc8edf00d303ec5c580690c211bfe07d8529052e13bc10d8ac680d30c7c775835309de10e42068069004a0bce6608e88820b0a5c5c580fb09de001c179860d0a66196c37f8323161619e45dc82f703ea07ec0208a5d020a2c6c3a84b0b8a663b7c7898f15161632f45d5ccc1024d2c2e012802704651bfe37f82f31cb521a61bf8bb08e7b2c2c3f946ff8c1a2e2c33d82f301f6001c32d83231dbe3c4c1f083f709b2317403980a5046632f401342f3852e2e2c07d84ef06ae0c8429486ff161a14a418f84ef1b360c8470982f3092e3a6a179c35717560c7c19084ef1d6e183c268811105e601040e381950332399c43446ff961a19ec267849704363a8a14bc0fb0e7a0a5c37f851b0a3a29d47108e4f169206a2710c32315111bfe39e8b8b01f613bc78b865b06463c74710887914a60fdc77584a900e61bfa710c43508720dfc7828e2100453c7676f83470c223c6e24b8e0c8cb7393c19288d70a8a152c786803d001e196c02985c49e2f0a5c39e80fb0a520c7c544ccdd15890a5e07d84ef1bbe0a5c544851b064a141c2a381b70082020410f4a899bbe1cf45c580fb09de2a2419282971bbe18447758f1700f2087a78bc02316361bfa788c04d17692a266ef8b8b0cf61cf407d84ef06a60c84544886b1dd6383425482970dfe10240048f0d086601ac0388cd49c1b10e4706840c9dd7014c78284ad08712a265c58eb71373125c308473d8c1a1cf45c580fb09de001c7758f190a663c446a189b90c1e3c5c1bf8545151210d24dcc05300a23c142e284390a8e03fc0db89b904653c66294831f19ba2bb2775c73d171603ec2778eeb0a663c446a18edf1e263c5e37f8f15801205645ca81f5011e342a789cedf093a3c1421c4f1199ba087c1c98ecc9dd72e2c39e80fb064214a418f8cdd1c26183c294831f19ba3a6a76fc37f093210d237fce89198206dc37f4e898a8e285474485c4975712745d5473d8c1a0a5c6ef8b8b01f613bc76f8eeb064a14cc10f8ecd01ca01e41bf829b036e3c0c39e4eeb86422c3276fc2971bbe2e2c33d80fb09de3b7c192821f1d9a039403f837f07c2157a76fc29709de001c1ab8eb709b2127424c80e10536157c0db821f0a8e029450a82329d9310e421e84af119106c62e781b10b9528be4f98a2e9c3b02f40204b8b971612c407d8bc31c3a1814028805309de1ae421c839301de031c4a2804b0a86181c3278d8f0a520f8426a88789c3b12c40298e1c978712c402986b908720e4c46485a112892e2e5c58bc3093610e474ccdfb0d293a5600480c11c6f3bf40204c5984de1f2a616c5a10cc52f0e07d8eb117152ed64d8823b1701297606d8a5c9717047424d84350872393c6fd835b06ae3adc268866f01ae04545f580b296af03945e1490d8076030437fc04d034906a672788d71e1a002a08bc8c91dce12bc33140fb822e31640d480fb00a62d24464837916b618fc47683570c6e1bfc33f849d0d4610e237fc11718b203ec5a48299085618dc02988c906f212c43278b8a81f7045c62c81a90dfe24345ab863f1c82126434a8ecd01ca0de45ad804106b606f40e081b701f614bc6438a15030903ee08b8c5916ae18fc37f890d1c821a54766837915fe126407d8e9918592d5e37f811718b20cac14c803d007e10f45ab80cc921b1bfc08b8c59035224342968bb5063a18dc7208d9d0ca219fa5e2c06500492ed662c8ec8921b1bfc08b8c5914ea3a54720860b0c0a12e237fc11718b206a40038e85121a126c24c8497119210f47668c4f0656) (ReplayFast.packedGroup 6 0x2c0af8d8497070eb41018069126e001c71a8bf5061614bc3978bdd02621ab45c18e6f086a2d2425489a29707181c274472f809a013c0258a6c875b080c03480071c6a2fd41858ebf1a960eb435681291b69104e3f882470f190eb603480071c6a2fd4101832b1d7e104c194852b1bce352c01e872f163a09d408983ac8e5f2e0c57d8ebf17ea36cc6de84350932398c0058d8502be369c20888250f06209c39787b89b4f20543c088170e5e1eda6a5cbdd1cc5104e03480071c6a2bec10189371ae2379c5fa852f0826390c5ee81310b7a02244d14afb8192127421b49a39b0a054c5dd4413893610d2204c81508222092179c86510b2218c3c987f710be38fc2c789a2840713bc03480071c6a24dc101851b064a0e6449e8605151e13bc57d867b0a3a01a45fa84cf05e612642048dbb0c1a14346a58d850d82013420982a70dbd36166ec800a9a971b5c6ec8cfa88133c34740420389de01a40038e3517ea24dc20485250a4e0c9401f8399127a36146d38e4910f210d425482030b8e2abc02642038cfa34a410185fb1a960132724cbf517ba3b5a6d3c069000e38d42048bf509de14946c28ebf086a126424e8da700160674093815f0c21383640184171049361657084349a97074c0934b838936361221dc5a11a951026034893709de001c71a8bf51c9214cc1928a1f007a0e6410d843b1c1a21ac3078435087a10245c1825519aa02d40be8127002d3c665ee804f1e15383633d8e0d099e11fc24c8e451e163c5e0bd8dbb0c893c2e2a28f0d0b8910ee0348e490c0e21ac0038e3509de086c1318937093610ec12a854b1bd23c2c52b8f1590363c4e20e88089e17201c40c840f105139262778e489c6b0e4c14c8bd909de096412d8659019616fc0cd81971c69264e4c9809e9c870134027804b1775275618087d692cf3b3469788c910ff014c6fd40fb9e1a1bfc4ea406981f613bc034887f08c2259c294845b15da22e4148821a90ff03ec43f80690a36259c22b851b1c0938b600a897d0da921fe034839f01f613bc43f85250a4e259c1f8845710f23c2c7218aec92eb098c4ba487f90fe01a422080fb09de001c71689670a660fc465184570cf221e478581fb05ee098c7548f1194e618b2785c21f1e0b183c4384e2d873e13bc19085291e0a38b46cd8ae69c5b0d5c1a9839f0cf62b1c716821f081a039c032847d010a029426b4e8794e618b474387e10f2e00e43e54f059d463b967118d9b1a553b8e3e78ec788221f42711c247035134ae3f28c5988221f9a43fc0fb10fe3ac408e49ed9d0e31643cb487f80d203ec22b89670c0e0d5c2948457093627b4304887f171731145174a078c5a18a450385530fba23fc3f94b3d80962ed24f6c44104c618246cf862d0c32235e3bd823d0f6106a659e878280d303ec5c580690c6e18fc0d485190a3a235c33f828b15d906a65c581a901f601a431b863f11ae27b41918aff11da19fc505c527158d27b631189ed1c9e0c9401e8a0b0a4e2b2c43c843508fe183c7634a0b8c4619fc1788a0b189f05ec48b84349417207420f843d1d9a1dd45f580b091af06a407d80690c6e18fc4f6867511ae34bc62784351192014c6fd842a91af13bc727832514160d1e766821e83530d1c07d851d0a322e2c03486370c7e27b40d4867f1b3a0e4c32dc5070a8906a631f86370cea06a41918aff158d06a653a8e4f064a235c0d4803d0732003c24e8d2a868f03ec5c580690c7e27b427780071c46149c32d8323068d3b562c989ee868f18dc31f88ed0cfe3c4c37f83471e362bfc43886ff1a8610ac03e807315f23c0c0204ed18c3e2d3c39e86449c4718dc31f89ed09de14cc2ec8a7f0a8e393c0db8a8701ca10aa4f6c529063e2bfc2eec8ed158d08364f7879880d303ec03485dd041a149429389ed1da2388c562872314a53b464f680fb041a149c28c852500d22e2c6dc8e4f1bf23b1c23f84349d8f3b1c4f38e258f1a08f43e149ed8c1e17740348e2513d93b1623f84d29a873b1421284190ff50a963e682a50fc527b607d820d0a4a21e407d820d0a4a0c941cc8e4f1716149c2ee806909de001c4f68d43158e19dc26784990cee3b440fc82f69da3002c0048da6869319241a48dc293db087c6fd8437093227b457c81f91b6e28545578bc504652be64d2892d046527b66fc8af8869316644f6420d8bba01a45c580fb069238941064b139016278e2108846841b2c4c1068e4f13c63afe24b843493c72fbc4f18e4f0869383633d8497099d2c4e7128b13041a0c941cc8e0d0a3a36644358a2f0226278c2684e0d841a391470689e388fe04164f181050fb53836277820d1c9e10dc6c0cdfb19552c4e1068b1307ee335403f887096270c946ef887e841b13bc294820d1626342478c8d809a130d5c1a9849709a210340888beb08712c4e2948ac5041a14a46dc8df916260d4c27784391c1a21ba106c51b0a520c846dc831f1bf213bc6848d9b04193a6e4ac8a2e9b731e4c11e87c89a130c8433d886b1d6e34f46fc8b1388fe284a1a4c60f1716177403480fb000e2c4c6dc851d1c4a393c1928399007a36640bd83490b7a37e4322847f086e0f0c5f5843d1a1236a26e2c7dd00b61eaa6dccb131d7d316e62d87aa96272e2c03480fb09de0d5c190851b0a520c7c5898d9b1d452c4e6fc867b10d6133c23f8d771a79))) (q (ReplayFast.packedGroup 6 0x90c36945a782960ca437f81830cb601a4003853306422b842adcf0b09d310cc12d43298306052c03480070652149427383931c9e139c21982610336010407283f689cf10f412a854a8653060c0a5865b00d2001c299835706420c7c65a86ff15c23c2c21983ad0dfe09840cd81a1008209e46a780e101ca19ec26c8a3f1db612e20c1c14b0cb601a4003830b086a10e466b86d507260dfc0cd832903063b0c12c819b019222dc0e08e890192156c53643298406052c0348cd70336001c277818304b210d41bf84390192335c0cd8547142a22dc13b8f031e0e2fb4360418380d2052c66b819b000e09640a5806919ae080c797414b89d23c8c2d38069000e2f0c57a843d1692139c0a5852b065218fc0018255179e17642f8889d0306002a44ec15303c9139e0348bc315ea2d242748f23000e052c29584e704b20674794800a89cf13a40a58ec3073200fc2d3852b09ce36ec101806917862bd421e80c3169211fc32d8f23000e0c2c12a829f0402143c44e84a90016054c4a6489d8a1e36ec6aa88788297139c2d3820300d22f0c57a843d01862d2432d8f23000e14c40a5825914921b840cb8d85113a01020a5cac715ea10f40618b49001e09dc0a58041063a021c6a5860f1955352e308886b0932352a4a6c94d03c935564a68db6978713a40348f230b4e080c0038e191e6a14ac79849979aaa00dc4bc89c089d3196c2d3852d09ce01a47918203000e13a457a843d1692030c4cb863f000e01a4101865b0b4e3c8c273852d09d22bd45a4843d0186265c2de852f04aa35e424c8497001618440a98e351a95265e1858dbb1ada37cc1318259032e0674020800b113b0c746bf44e98a5e3cd40cb825904ee3c1c0aa887089cf3c8c2d38069000e3b2406484e909ce14ac5ad889d001616bc0ce815303ee0792273c4e900d23c8c2d3865b0406001c29883571786265c76480c3061637542d7819d04b2309414f81f309cd30962d7866d1be12f0e03480071e6a065c6128bc289d301a479185a70cb6080c003852f0a5a0d6c3038ec901923684257800b02a6030c274831d008204bc0f781849b433cd43048f2a950f2fd478e45a780d2080c2778f231b42149c29285a7179e18fc1418285150e3cd47278b490306352c56245a78cb613bc7918da10a4e2f0c29280690406001c7968af5087a2d24793819704b206f413b8da70c22352c1d983c10932169a6d3cebf0952374433e8da69e4f030c543893b1956183c7938d4a9e7338bc40e4f2d9e623cd25e1c06917863cb4257849b0ca23cde6e88da69e5b10d479a88c9032e01546c74da180d23c8c32d8203000e3cb42778da10a523c9479a8af516923cdc7948d849e6f32f40a986110952269279ac43508720e4c799c0c300813c960cb8f1f04b232f479242a78f860a9c3f84da189de14cc190831f1b422bd421e80c300823cc60cb82591e5f09dc5634da18a660d6c007843508722324061805500823c7c0b682310c1e36845174f2d80d23c8c277865b0406001c764860701923cb421a84af0936361400581530a660c844354f2d9d92030c304839300823cae0cb82591e4b09dc4384f2380d2358457a8bf5000e080c78ec6d3004a009c11c82330dbd3c6e06482609d97147c2908eca8dab01a47908cd68cb71b5478e8f1b0a462d6c32d46d59e3a01a4792851f1c322d6c5a482030a422fd436a8327007e052c7918f2989523c9e24c887893831ea411c87c28dab0c2c36986bf0daa1abc26e89c09e4b3c740348203000e3c9469780c90196387c79385231c3238140ab849900163c8c0ce817f1cc53c9e69780c30a6a0c74020819704b2070478f81631589387e1858e1e9e4b3c74034820306160cac1948299007e148c5fa8b49086a052c70f8d7f1e4736140b0800a9e430a0c31f4f1f832e049a78ec51d1e37080c76bc60d15893a060bc81e49c6b05fc0f24c9999321f126ecc677099d37263f782a70f81355e50c87f8875b068c130420380d2001c10183ad073e0fc46518a4d97b2293432c4d558f7e1fb41538dc8970735dc5494afb84ea2dfa358c7ed0aaa1fc21d6c069126e080c00383f70e46020403c86b1075a294c185831d17b2010412c825b032e066c0c980c90db6013c54a46b184061c8c0348937000e0eb43588afb0a3e2d6c75f8d4295f7001c0348203126e1ac41fb83ad00f22bec5ad85351c322d2424c8b831aae1b0a5c1c13102ae361257dc3f7075a01e4040830b063a2f6402082590336065c70f46b187ee0eb403c872315f61ac45ad8531005e38645a48ebf09322e0c6aa86c2970704c4005815303ee0612358c3f715f601e40408723063a14ac5ec804104b2065c358824b0d5d2bee1d68079010214b418e8bd9008209640cd81971c86126c6b043ad89de0c8c5ed420380d2080c1cf896504172f64277821a84070eb4547820306520eb4195803f00d224dc0038e3517ea2bec5c18dd9041609d412c8e81009a069a740c27504b2048c49e420b8a46147c185820b0cf63adc24c8e1f001605840ce8e638a0e07926eccebf09d12e0e03480071c6a2bec75f8bf514ea2f745e08e54875b080c03489370652001c71a8bf506160eb45c1852b17922f744358435169212a4005819d04b209d46ec841312f239263c882470fe937663c48db5848e1fb26d3c00b1b0a2abc0e985fa9a97) (q (ReplayFast.packedGroup 6 0x21be0fc82fa82970a7c12c40a982960c1405484348047008c437493f9976134212ac1c719be17cc26a40a982960c1400880a904aa10f45a48e0e8d27106c3c34535847a1eda287c7ff146a1fe212ac50f0936052c25582548a1f052c182843d0152004454c80d7007a0ca47668b4908fe001c18586930a1e14d433d893f06ae0c4c26c8d6b148e148c6b74a479bf236f420d8add0fa924fe33d852d1c0a12641f084d88a6b004454c80d70076008c009893f0a5e14d40a283130c16088c751493f97721264523800c8a1f001c0a580a9060a0ca4349843d00222a6406b803b1692008c766801315c2143c2958145127d143e003814b01520c145a48329087a00440118a9901ae1a4c570803d065a143c290860d1d81143e6fc847f06160d242874ae1977219dc24c82fb03f20032349c011060a10f454c80d71692008c23f831506361a4c570860b1c8a2e0e306810495c337e423f85331e5200345238ae106920f22570cdf908fe125c1a48d98948f07d417a4693862a0044182843d1532035c5a4802308fe14642938f29001a13a46de86559bf20d261a4864489d307e417a40a982960c1421e80c301521a4c5a4800709d212bc0068605196214b4297831100820a0c0f786410caa196a274c0a902960c14274843d01861a4c1888a470c7e09ec2968937159f18344384a498c7e0c5c6594a4782960c140548937169213a418b8a4704f635fc5e78f050971291e31f80a889d3052c182843d018613a40544693863213a6659863e8153052c05484ab093609564358147862621e2054c14b060a0ca421e8b4908fe36ec054814704aa18342078dcc84ab030c2748a471afe0034003869304aa32e4188853502b607d473146938616030c2748a471afe00346b580070e5e0104188853503ea1a4c24b895e948f030c274830b1ada365c6dd8a4f01860c5c0208313000e3ca4006872f83260962349c67905ed13a66dd847f000e13bc18d851d063218340208ac517b224f412c8193001a12645f7840f8c921a4c4cf8c988307368c40c4165832631720a3c0a902960c14194847f0616060c0a58305065202a42de843d01862d240038315063214cc7948041001a07bc32d819303ca2f6465c815910e102a60a5830506522d2421e8007015217642f881470a42103c12a84e904ea19f424c800d03ca059444144e9860a10f428f85f10bb2030c274803f053e19dc70244e9860a10f412a8b49197219f424c8a490019103e0a385210a3e14640618013000e3b5c12c840f007e2b3a207c04103263ca400641478be2176406180070616051c12a84e90e5e2f6413a8311062e19f47948497001a37a40f2840f029a25e46a3472f8616143c2f885d9000e1cbc65c8311062e291a397c67d158e21c424c800d02b20792274c52706322f643974147800e0c2c2748147152609642748ae106220c5c2988b830cfa125c6f4840f12be20343fc8c231029103e4008823081e204a5c1c6770c7a1ffe20d841d0ffd2b860208193036a003424c8d9b0cf9051e27485f10bb2001c18581470a563ca4006865b00820c5c5498a479b7611fc6f486451b2225e470a465b83263a040e3414789d2004c298814706220c4c0208cdf032635fc00644e989de0c5418c8f29008200340c98cde8153052c1828329087a030c5a4800701521484274865b04ea1834441c883132708ec11e877c8cb709644c981d10cb5264e0098993034d13a605485210a3e052c182843d16920ca427480c3000e291c794800d0b562b8401f83991be20a7a570c0a902960c145a4843d01860ca4274851f0a42001c5238f29001a16ac12a8041037a292628681e4948f004c0a38a4900820e6452385ab0bf62a1e0e88258948f004c5234a49932607cc32d81c69327264c00640a982960c1421e8b49065213a4061800701522924188804117b209640c981b3113a0032524cdbb08fe001c18585311e5200340fb865b04b22f6428783991d7502a60a58305087a2d2427480c3000e02a4188852b00821cbc0098147132600340c981f3038d264e44e894d83660962054c0a902960c1421e8b49065213a46dd847f061614c45498f29001a37440fb8eba913b0ecc1e085fa8153052c182843d169213a4061847f0026126424b800d01520c442958041028e064c0f981c70e5f32e456340a982960c141948dbb087a030c0098011000e0c2c29881f70cb6096464e850f015221c46aa8399197102a60fb815903ca176c1198185132602a426c46938fe21a4c3e1465b832607746f2804089d3030c27783150a4e0c640208f29001a064c0f981c717b23cba273c41110390ca65a486ff1e1a00320c1cdbb1705052e0a580690406001c0c18a490cb60ca4273800700d2052c0c18a8706161bfc2748bf51e16151432a86410e5d13a6003806909d2060a273c00700d2052c0c18a870406253444e800700d2052c0c1820309cd2a1e5ee84330759139e273839309ce10cc130819b008209e4563489d829601a41018007112222744a6cec307262a1a44ec183029601a4101800711390ca60c1814b0cb6080c03480070dfe0ca42938529129a29262738393147f139c21983ad04c2066c0d0804101ca3c7476d8e5e929b156c2d3c4ab093621e2194c4ef0306052c0348203000e0ca42d3889d03462924093489d89d22fd45a48ca70dab) (ReplayFast.packedGroup 6 0xc0c00984ef08820c942998f0b0356059c6f58ee311fe34ac0fd81c707cb098c7884325807201a418280f5002202a401b8303000e149c21f80dd019a03bc1cf847d0082059c101867703fe0bf2101ce231a55059e06e8beb081900e60548007040622e434680070152080c45c8b73086200e41928203006e0d5c1a980a911720a0c07a839f000e231c12c83c30326059a192c203015222e401c845b09d200dc07a839f000e393c19283e5060610fc0648283118e17be4738258840700e401b80a9073e001c2f783150a52181c1018ac710d632e422e80410cde09640d982f68bdf00e427484ef006e03d4054839f000e393c299843f01ba010423e8ddb0c0e2f6c2f7866f197226e22f7cd6509970904695420b9bc6209a01cc4e909de00dc07a80a9073e001c01c88b908ce116c1418ab10cfe0594105835306ae12fc2de84cb02cf0c544ef85ef0a520c54277860f10ce059c78f420b9c9e0c941f28ddb060616f421f83c30192003201cc0a9073e001c01c804101862f5201cc4e901ea02a4003820b06a60d5c25f85bd0072132e26083c28073001c05484e904160c5425f8dbb040600ec01b84ef01ea0e7c22089df099637ac01c81650bdf141c0648bc30095141e0058e54899736ec29483150c1e219c6cf81970a0d082e01b80a9073e00ec23e84e901ea11040038e4f064a14cc6ed85bd16e636ec10580c9099617bc01c8dea8bdf001c05480f5006e0e7c01d847d1c9e0c9427485331bb616f45b980c90996082c78244cb860600ec1cf8cb9146a07ec00683c30996133626682fa807318b43148c15007209bc5fc44e989de00dc07a80a9073e14947278325060610fc06e80c90082082c2748283156217bc2ec88e719bd00e642f87a900721fc2044c43f019219540448a59001913a601b85251c9e02a407a843f01ba149c00384e9158d02261ea80888cab17cc0f98d9289d30e7c23e8041028f19dc0ff8cb905ed00de054845708c20e7c003830b028e195430380370a5a0c4c03484e91d5900de0a380a9006e0c4c3038e3a864f16b433185ef078500de0a380070c1202a41cf86550c0e118422b8ca307e2118c185806904060c9c7618bd506b60d5c01b8431019235146ed88af023202bc38748af984a39a454a4655828e02a422b8eb089d3328c32a8dda828f02a422b8461194603d41cf80070616051c45788a50a5a14bc1ab831300d213a42de86ad16e639bc06584310192103472183c3125a065c0a98f06915f051c0548457194603d400384ef06420c6c03482031e4a2dcc065886710f112fe2608dda828f02a465183f108c603d41cf8007028e12fc45288af060a0c4c21f8e750a6203244bc8f05027619624c7c805084221024bcc1fd19720bdc12c85ef0bb2239e0c98d92915f051c07a80a9073e12fc30784611946001c185806904063b0c5ea80cb0862219c6ed81971526096465c8996897f051c054845708c2328c07a839f000e13bc293831b00d2183c32a843f019603244338197024e12fc0b6867d00aa3cda433c029004a103232ac43117a9051e0548457028e1954054839f04063b0c56344e99946066c27446558152115c0a380a908ae328c1cf800700d232e412d82590196065c385450793160962274cca30a9613062188b72897f07fc65c81c6828b21643c9885f115e1f2207ac0f5015205145f684bf08b6141c18584c11ad6106c41e8843131e2102260c3150a1d12fe07a84bf000e02a4217814511722fb42608bb909d2141c1cf8655065a147c4b1862308fe0d2469e4655897e14640a2896317da03d400380a9085e22e42608bb909d2188c23f8349097e141c69e44e98506219a260c0a9028a116c283886a897f02a40a2845b11722fb425784b10cca374400685af187d051628380f5015210bc23f839f000e12fc23e80e9028a21ac2558bef04b62e0c78b8bee828b02a41cf8507097e11f407480e700762fb400984c1065a14ac0a28e7c898312fc26080f509562fb45dc80a9073e141c23e80e901c610bc23f80070a32096c27486551a79130e401841d10291306283886b097f141c07a830b092e12fc58480a90882125c24d8507097e37ac1cf845d0082130c2608bed15c2001c18a88e712f2147474f8e231a5607c466e82fa92f33b8c29988ff03de0bf469544bf81520e7c22e8041097e13045f68ae101ea0c2c0f985fb0b1a25e424d8dbb08fe1914549497997da2b8405484c1097e0e7c22e804103e617ec0ee80f5093636ec24b8507088213bc60881c691cf02a41cf845d11ce0102283c0f517da02a4220830b06360c4c230845712f2141c43c4979984602a422b846119460fc45f68313063603d423f839f08820c2c64c860712f2183c5498ca70a4232ae55a823d1d69329e6fc85310276088c66e834892f30c2c307860b1cf63aa460f823912f21f0a64cc0a917da317622b8146984702a465188e7885e001c5b945078c0e239a07acbed015210b47868ae1177221ac5f680a9085a3c34434800d0962222c07a85071e1503d65f680a9085a3c34434800d096211844568ca3036a06cc0db819b07e203d4220800714fe0bec1118e871af92fb6054842f073e001c5ea80689787065c1304bb9895212b40064ae1893212740064add9c7a1fc254cc7bd08961eda523c25903a20bda51ac4ef0632059665c81650081)))) (q (q (ReplayFast.packedGroup 6 0x3a5c6df837906fe01044cb800897270e041848545077e3c2a0a3cbdd0346049c1bf854703c21712054c069015221940a38a590f5e001c27c813f0a6636e43078d3d0aba2cda57cc03f17b5051e054806910ca29643d7800709f204fc0a08139028e14ca52cc85f10b2218c2c784df1c7e13fc2e583510486202c2948792815301a46dd8b090152001c27c806914b12a16220862894b305ec6dd8a8515f1051e0a38a589707328c1fd41478196051c45b4a5994b210e421a80c300820dd41c88029002e0d8257cc13f0a6604e4573889302822e0c21c84350186032402083750d5e013411e8af90dbd2e0e573853314b3051c2188ca311ce21ac43389b986720c22054c06902f636ec5478a850151257650388b7087210d406180c900820dd41b88867009a25e236dc439086a030c1ba8040815302a42948dbb00d216f40038b8314b204cc0bf81791372098412c81e50196030c064826300823c744ae86da93732b9c4dc8439087e0e545ea49b9834e013406189b90082328c642495d86ea25724dcc0c30082069c0268375137210d25c1c0a9000e04f427c495d971a10d236dc85710ba21844048b710db628641bd895d10552c2623f8d7695cf032c45b8b7304b610fc65188e701d20e5423e40a980d202a4547c47f1e2d02a60348a35000e02a406484f90dc2098251ac17b1b762a12054ca59000e01a454786e104b2098406d80a900822a540a181210dc214cc2de8a350016079417782ed1526270a54acca307e52a4e47384d2946b001c1e68371146a328c5b34a8f8dc205ec6dd81c1150a0962449c893009d296600384f8949b133c17884d0946b0f341b883a51aea239c19e886a81131b840448142932f03f44cb4a07994626e6473850e932f039c0354979801600340048cf3082e1b0a4a4c5a51725239e22c8e0a918f0dfc2d1854480d314940038069115d21be15a886e915f297c452c35b10f1138e0d4895f04861e72034c0690a4a149c003849715ce17bc27147118f22092c3b944e38a4a01a424b850e80d3138c292806910f1196e00780cb116e01e40a3845f0cab050432c450d828213e2034c4e30a4a01a4003850d0bdf221c529450d8c1e149c56244e996e6328a271c0690983001c1adc45707e50c9e0ec823280d301a4292850e82cf0dec0064147887e0e545ec80f584b6097c0ed81a680d301a4293800702ce051c6ec83db197203d47998438828f01a445b8527000e3afc21c80c3028e2b9a14fc113127d05ae344804082cf01a4293800702ce22dc27c84350872030c5638141027201041ba8e230d81059e03488b7000e3afc21c80c31e0a051e27c8141027201041ba88668153070414f406988b211740208527000e01a465c80a901eb184427c82b302821d52054c527000e116465c845d0082183c27c813702821b840a3825f056a032c2188b0b01520c22034c0070a4e116422e8069008102a61a180388113070412e406989f205045634007806e18140034039801a032421f40078152001c230845b151e00da003c03701ea02a41cf8007007202240348011060a10fc06e80cd008203bc3058167111622b4765858d036e06cc0b584570cf20bec30687111b9905ae6f38baf1e1e135a0b3c39f0c163174185832d0a3e2c22044c089006e02a41cf860b08ae001c65183f1149a183443c85231589022601c80a9073e00dc07a844106160a64196851f0c162ebc6f5845d0082376c5498d9713d500e605480070072328c18d8069098202a401c8037063601a4651851909de03d4220843f1bb6032c2868f1f1c5a1b6a01cc0370a32147428d84ef01520e7c01c860b1dca3a7a01cc60d0c16080c49e8ac4806f00dc054808908b6047401b8039053202a41cf80f50112119c0b3845b114a39d44354167806e00e414c80a9073e0cac07a8089087e22e46f388a5000e0a0c6ed80c902ce14bc2de83c3001a07bc32d4167806e00e414c80a9073e0cac07a8089087e032445c82831bce229400386390bb217ba044c037007202a41cf832b0022379c14c80f508822ebc21f845d0112181c0b380cd01de135c33784e882cf001c054839f006e00e419580f5175e2294044860708ba010414c843f061603246ed84e3064e19ac00685af0cc50226054839f006e00e419580f5175e117414c843f00220cb41ad8de7114a02245f580cd1cea03bc26b81671d3619ea0b3c52b0cee080a044c0a9073e00dc01c80f5175e1174020829908820c2c6ed808902ce365c6f589eb1525059e0448037007203d45d78de702ce35045174167806e02a41cf8039065a14ac07a8baf08ba01040038ac717b209640da821a811302a41cf803700720a6419580f5175e11740208ddb087e03241968de7114a001c307840d011214bc2de83c3001a07bc32d827d197221c2044c43f136a004c295816b0112176468e80a5149a2b1201cc03900d202a40b3845b062a21e4054803900d20c140b3846701ea0c0c73a4325953e2c420d5c7db0fc21f643e589490f61059e01c8069060a004401b80f501520e7c2208007087e0374066804108fa014c02880ef02ce181c19281ab115a06dc0d984e90cde0bea274cdeb1a5623fc77141ab9bf21704331866f140e37aa0a7c783104a209c3dc814f1405059e01c8069060a03d421f801101520374066805100a60e7c0208037062a) (q (ReplayFast.packedGroup 6 0x3d42b9806902be258c29285271cb62f7c22985398f8208ec3f74453953e1d2c712417581ea258c505415f8ae6116c35940f582be03d4294880b1b9e183c22940f588a6057c07a833102ea2b8c307882d081e2fb427c8141027231d41bc80410ea2139a0bac79310ca218c42c885f0b1e280c0ba8da488a70cc40af80f5081e114c29c83ab1bf914e643287e10c32218c42c885f1c7e163c26f8e5d027e14e41b58a5512fa098c2208ecd0445114e0af8db888a3114c22886868eb7125c20646e188461dca0afc8af0dc20cc4207815f0a520eac3078e0d12be229440c88171aae20320afc75b115e1b8407a8dc70662103c299860f17de15745178deb147e2fb427c815f028204e46df8c6f18ea395c2a3415f972613e40af813904662f0e0478024947f157420482091aee2f0c51f4bef90d6221c3874bc3855a0aac21384bd0aba082c2a983a9178610044e44bc38e721c0424a4a3f9052361c208855d10311d6e07a875b0a5228fa3adc0f50dc222bc207877b0496183c3ae87d1110e10443e746e1915e03d46e38331081e1b842948bc30eb6235a5f6c4ed0ad622fa3adcab90eb62fbc11e8bed0b261e2a3adc40f110e109c4ec86470c8a273c37787290f6e0aac156875b074e2fe4276856b15ee3374608c07b04452fe627c8f0b02820de46914bef8f8a164c3e04bed847a1e3a5e1c4271412235c55c8887178521ee43d823d0f1e154c3c64bc382f635dc10489d905560ab437787290f8a21ec3db83a90eb7106c20884948dc322bc07a8331081e14cc37083ab827e0eac27c46e18dc205ec4ec84bf8f6a12fc212875a8dc31f3420e84250f9e221c3ae415f97421b840af8e8c947f103c3e6841d1d720d6c3e748af81ea0cc451f840f0a5222bc07a8331147e103c2948b838c1e2d9e5478421083a29641f9845716131e8c55ac2390f792a3e3cd82390f6929663ce82390f6d28fe2998ac515da15743078ea2946b104441648a39a821dd23a8c08117051b860928ba08dab090c125875886630cc42928527081e1b54292840f0c1e22ba36acab9097e08f43bf8ab5083a1e04262c4570e4512fe3da841d1a21103e27580368663149c2928ac506621e6c20b8b3886632b14121877f082e2c8a07ac06909da03d42b58af70ada103c19880c309c6183c25f840f098a38e2271ccb919fd13166be80c30a9e184c52782f2897f118c473886a881f030c5ec8e7905e50cc603480f515ee15b42b58331079314a45624331818621c465c8a0705e710f42a0825e81eb03d403484ed09d60cc41e4860f081e14a45ed83a3073a12fc49e82f2897f15741fd807f0e1d0bce6dd82f310d62c243a8440f8c1e36ec6cc84c5117d0f2619880f500d213b427583c90a5224f46dd84bf0b0e0e5c1d18db9086a11fc20743c9866203d403484eb0a66287c25f8587072e0e8c1e484e308690f266cc8ebf0791138e23f8dbb081d12fe01f8ce8866301a419886d501ea14a427182b308fa161c1d183971b7610d423f8d77097d138e6dd8db9146a138c23ec27711450cc66dd80f500d20cc407a86e108fa270e3d6899784721f1a23eca8f08f91b8607a80690dc2161c1cb8935874610d23aac44112f91b8603480f51b7613ac2a786e107e6110422b8ebd02f62a144048861131a2112370c0f50a661b5431e8f1300d206e436a80f508fa09dc0bd8a6b04b11b566dd80f500d22b1c29488710663183c6cc833109c7161c262c3970746313a198c1b9038a0cc225fc86508fb29643d743319b76183c12c8d990542082207ac06909da158429385250aee15d42c185e30bce030c1988cb9097e131432c889b01ea291404082b508f9131665c80c305ee040415a84c5194610f458d800d07091316287849709c512fe65c80c30872038c17f433181860cc45638bd90cb203d4522825f0102067423ec00b0932143a198c0c3158e39e421c4237994610e20bcc809066220aa054c5ad0bf501a600380a900d213e423e8179046e2e4c25f88b9167e0a14020837917ea3c6225fc1c11d2e12fc59f42378a4e1764370854682f308dc31b4143883a2072034c14300d202a400384f908fa1ebc0bc85291b32183c6ee4179828602a400384f908fa2b8a0a3c2c7058a002a0a1c0a9000e13e423e806902f6050c099813d02f222e431b8d790c7e0a140208147098a0a8412989350871131678e88b71a0e125c3088233011e28ba0a3c6db06ea13145b341438152001c27c847d00d214cc0a18137117218dc6bc8675158d050e27c847d0dc2050c0e0863f15622ff422d867f028e1b5435741478dc2050c0e08bfd1126051c15b82b50019156e13081e50192002a23ec937028222e20a3c14303821d52054c00700d202a40a3847d17261b5c065899710d23c2c1bc855b1b7e040467d455b8ab62f6412d414797ba068c0a3837906fe151c09b80410b8a030c6df83ac88fb02a40348007138613e40a08139172611f423f88691e160de4216843317b2113c522825b1cbe2dc415086131cc911f65c9899719ae3c64027804b009a239c65183791aa211f24e1c0a900d2270c4348f0b0702156c1508dbf0202002c62b455b90d23c2c1c0842d06f228fc2ad49c380d202a40038b93132e3c641bf84f9178604dc0998cd71946239c4e14bc38da6012c0268867048625e429486ae932f032c57388b7087e) (ReplayFast.packedGroup 6 0x200420e88128da70de45ee46c186f2039c020467d81be14ac62786c10cfa1b0e4018421107d19f623f8bf90336326423f8bf903fa066c01f8c570d86032c5738bfd087e09dc0e0837f0cfa0f7c2fd8cc3195230dc163807302de342a361c6d108421b0a360c47f18ae115c4778edf116e335c0648c3f190a1b4c36084571dbe321461f86d303fa19dc13b82ff05ee044c1598ab2989f037c2958c4f0a1d30de5738c370011317662a83790a95315e1c088c7129200e262acc550081313e06f852b0986001c23f80df0a56313c6118a2b08fe066c0fe88ad18ba31bc45b8c57193304bc58181270b1a05343994c859292002a637c19b115a11046374c5d9972317431e4c6f9e2a184c63787e513961e72637c98b18bb071c5fe812f083a1b0a627c007189e28ae1ed8a2a989f313c0bf8bda987f09f40fe8c3e98af1b4c360c2410d81313e5ec8c23187f066c09d81c685e72f641794c2391ce335a60ac0cb15ce23f413084ad03420022608cbdd1122166e1bc8cb88667166c19984fe97f3328c66b4b9383323782260c381137106a600383f282e705a41198ac481bf05cc0d484c10ace178c2f289fd1946037c5768b3b99462a7e04083f681bf136406f8694898306a400384c1153e1e1c576888708461d5a54fc1a909822a7c562824316752d8665c8a54953f001c54f4b35910e2b1a591cbd914a92c6e2b2837907b20c7422f83a4953f221c5f785dd8c1e2ae20d4c06902e614c40d485dd153e2c6a558c00916692a7e2ee8ab1048e258c3f2468d94aa1a346ac469395fe18fa2eec56308b619c41ee824f0c822b542ee41a9835201a40b98531153e1e043c886930c262c8c3be867707ba2b545b04b2385be264c3bc860f1c452a7e54f8b23047a2c343db4b23953e2ac611e841b15d621aa54fc1a900d205cc29883dd15aa091c11e824b153e127424c8b2317262ac25efccdd05f12e4e33b83dd16c319142c6816b08ba044458e4a9f87ba2b5454f8ab082d727f40b54b239b8e184c3fa8b710cee32e42d281f9056a30ac17d4a5584b609640618a5496371a4c3c0434f8c3e0d3a56ac565000e28aa0d4c0690a622b543c086930f0211fc1ee81a9083e183c3ab87791a82264a56acad510d608f4575841b15bb20443db84850c1e203256ac47f00d205cc29883dd048e08f41258ab10cee2a7c22c84ce95631f945b08411195d2a7e1ee8677153e350426b85a30b4a042c58a4a9f87ba19dc54f85670d112a7e0208111152529560cd8040945715941bc84590749268645c8cd692c3116c338806088270de41d2417392c205cc4d0878d0826092c52a876e94130c2c4d48036934326843c64737836a1cda4d0c20b047a183c3e1455b832e0b142ad417392c205cc3c582470fde08f412587c10eda183c52a8408849f116c338824e82e7186c4b08599145605cc3228991132a1d2c113840116461de20b9c5990c36091c11e824b02e6258c3d9875f0c8a183c3f38411090a1f9426287ea82e727d44c8899502e610044d0882b0c1e2822515c0690f122584515824704961fb43b58a5596fe221c66e8a3f874200da515c8131322336c6d84a0b8cee25ee0898d1c92c325844b18ac692c325844bd497d88ae2e124b0c961158a36ec2cc860f132a19142008ad492f71e3412187a892c31e2c12187a68d531e94343ccd91025143619c8028852734043b184250ff107a633b8a0709a6133c088818187b601020bac7cd083a1f3a0afc8bf1bbe086a07ac24704921d5a047c3791b3901a607a806912fa023c07a806912c219d44238aed0a520416210880a80d3023c07a840f0fee04142b4806909f2057c7194105811e03d420781050a52202c0ba813f09f200742bf87510285051603c83fa820b023c082886310b2217c2c787f70f2607a40ba8145145604144bd853282eb023c71c4105811e04120afc293141504162938dbc811f103c07a81050ad213e40af8b9302ea143409f8133027a060463a88b906f22cfc6ce804101ca038406d887107f61c7c343861f0d52370404780ac8e3f2c84120873c8d0f1c7c322450d881e03d4082856909f2057c0ba850d0d0e0a2c505c14111722cfa343c00515d914362b4850d158e0a4e0e0856902722bfc1bc8c74820b03d4207829312fa1a1c082497d8516086c2768141117218fa082c29301ea04142be84ed117d04160af8533052604144bdc0f50a1a2bfc23286370cfe157445248af8f9e27bc3f248a58c1e080a149c10501ea0a4c45289610cea14a472d48a5852614a4082815f0c1e35941208adc841b08343cb429381ea2b1c4b0867515d9041607a840f020a0a4c343c13f12f615f445f450d8c7e2ac422d867e852704140af817501ea103c286801d09da0a4c6088ab8835705ec0d5450d82f6143431f828b0355143628688b8820b057c0bd817501ea103c56285290d0e00742bf84670356258433a810508fe143c1fd80d9046d1ace3ee89d90f891a1e07a815f02ea2b14294817b0b7618dc0d58675081e0fcc294850e8357273c0d545bb88b61184287417581ea01a42be84ed17b605d2142c49d087105d607a8069003a0a1423380c302be15a42bf817504be096c0ed82c70b762c6c005417582ea186c4e041758e3e35da0afc0f5081e15cc034817502be13e40a08139117231d459f837915fd114e12387f082bf))) (q (ReplayFast.packedGroup 6 0x1dd2186c06315da328c42384230eea221c03f829f992200da0a2c8a300c60c344c780690cee115c4be8531028a1ebc122829f0ee9051633b897d08ae279c66e828907b613540858961002238640a249e799321764088845710a2216426d8a09028a258606688ee9147018c40e8e1700c620744c7806912c2228c40e49618a56107440548a38a620f74451430d80c6263c034885110b2136c5ac896113ce2b8c186852b103a202c58986d11b9d2c06122877493cf22dc4f38c0119721b5c551c5650da50c364328851153a2b8c295830d101525860318865131e01a42208961103a328c58082770ace066c62b8aa304bd2586031898f12c209dc4738e1692c3018c4b04b5980c621944c7806904ea2d6457d877516f2279c54e885110b22ee626d8b8393a6086a5bcc4570846211a5acc98f00c62074208841f105a1dd469d8e1692c301a470b844110ca2584580c509153a18a2451c41f11452b5649b85e317992a8e21880cb1db21b5a4f3c8b718021b5c0d1889104be03e406189fd0cf9263e034806310a2216426d8dbd0a5638e44058ad50285258622e88e713fa25840cd85a30b4a33ec064825e92c3066c62b8b0317fa1b5a46dc1011601076e0ed825a8f9b0c741ad46c3808217be0db88ba8b7707e42d28c2a869311844bb80610c6e248c4fb80db1a590bce2bd828d0c810a9609488da849f088c0b7800f0109037e09d818480c70a9403180df049e11fc29582f30c4617bc47b834885e714ac2f78461179a178c0d4424f854a0bcc03480df0a56018c2dd86c30f9a107420b850f101a093c4afc60f14b11b0e06f852b00c61b0c06f852b054a0bcc03480630b761f3674283f28d871fe4287824f1706257a179c06300d2037c29585bb05e60cb65ae843485e714ac287867117990a9603180df0ac6001c29589610a1e05d623083f280c7037c295817500c60a947068dbb05e6105c66642f393ce2012152c06302ea037c2958069054a01a436886c300d236ec36886450b32263a152cdbb16b236ec17986ad054a200c42988150aaa0c32179ce1b0c890a9632285991bd1018e031806901be14ac1528801190a2004368841710450a9619682f302ea0a9406f852b08423ae44df8e5b0f790cb61798dc702ea0a9403180df08ae0cb2368c4571d7e2d6c1ad432d8c920a84322858d0a56105c21286d10fa22d3c4df87e7065a21d2368c60f092e2a8c14f8a1285e70bcc1528ea705e60a94031817501be14ac30986450c9216341508a65084221e460a86d10702153437281a117722fe2179c06300d2037c295845707e600dc5ad8b7913f90a96031817501be14ac40482f3187e2c24309852b0f9a191432489bf0b1a0a84152832d0f6930fe295880309b62b5650481e885e7037c295806305e62b5443c8b838c1e2a3a56ac52b140e1e6c1208a8f0fc61ffe1598b6085e70a5c65182f30aca06a2179cca31646315402082570ea20bcc01b432d840214ac503867705fa0bdc088810b022601040b5802f03820f540c281591349018e03480df00c614ac287852b140e0cb466c406381be14ac28787ff00c6371c0ba80df140e19241508a2b083a1f3c5a787e48fff018c6e3817501be14ac3e687ff140e2d3c32487e3054228ae100867719ba0bda503c3db15a91ffe3ff87f880c7037c29580630bdf143c24b8a5e80c7037c14b8062897f17942b38a2b13f90a5e2b38c3e82eb11fc03480df0a5605d414b8801082e10842128823107a1dac22b829f098a3c1214bc175052e01a435680df141214ac0f483f308ae2e0c43c41e986b617ba0bac29700d211fc06f852b03d2178c2f385e50a1e133c473845903720714196817514be143c1498cb30c1e21c425f823b04b20a8471841e9852e11fc06f852b000e336c52f850f03d2183c43884bf047625763f1841d0fc9018e2958a5f0a1e0a4c0f48a071d7e24fc307895d00c621c4098840d014a087a66dccdb02eb143c66c81fd007e297c0ba82930c1e12fc11d82a91c6219dc66e8cb299b7336457cc13b15f10a5e14b89fd0ace17942f1847f00d2037c2958cdb194608dc21a80d916b60fea66dc47f1456143a544c6290e922a22515c8e709aa035c21c4297852e001c23f8a2b07eb328c11b843506f216fc1fa4a2b852e001c23f80df0a56143c1498a07127e28ac08780408cfb231c33e800a98df004c67a467d8b4a3b822ecc67711e50a5e23f867d0bb20a5c06f852b18de2c2265dc7d513121e8a584ce5b151e10845844c6f852e001c29585ee852f00fc22b88ef18020a5c71345d981be14ac2878c6f000e037c29585d919b132a60978199038d176623f8c0103fa04ec6548c4f160617642ed84ce995310e476f80c7001232a477d4c6f8cfa037c295844118de32ec78a4cd99706297a65dc44103fa14ac7438f110cee098c1498cb382260bfa658c3810dc9329e4338071043d31be06f852b0cfa371c78a813b03fa00ec23f898b18de071c1c08195118e29fc21f8a31001a176c07784d698df04ec0fe8dc708fe262c0e38199032a313c637843f06fe018c0048a5f0132103264cc677021623ca637c0670441313e00b8027030919f623f80df0a5619f42b38bf91846143a33ec47f00d2037c295867d1002313c6378c85884220f2637cbf9007e315c22b8297116e3b7c64286be989f01a433e80df0a56) (q (ReplayFast.packedGroup 6 0x98c1398033056633fc1c4825905ea06cc2df42af80c601a429681ab0abe14bc15787750832107c416881d092e1aa2157c06300d214b40d5855f10ca14bc2628d3d055e156c53942af90c621444328559022618a41578441027613441eb8d228abf1fdc33d8e390476157c3e4881d0e87183c51a42af8c56098c10d41ab80c601a41578743109a212442785930c2606ac6b98644835701a43a18495055e01a43a1883d0356106c38d83a710251d0e15780630e8635ec3a68301061a1054422474d907e1054412429f8e4601fc443829f19451d0e03181ab055e1d0c3a687cd0f5a08e457247cd86021f323a1c7431136268c41f84230ed9268e180898f8dc2211244dc84308461dc23a1c3a713cd1ace1808842874f221c3918d1f16fd0abe0318069055e2134424884f0b26184c32282af00d2018c297852d03560e9c35987a50982044c23f88230822204c22b8bcc8d670abc03480630a5e14b40d583a710461acc20c876a8d67131457143a7909e184c424884d0b2619141d38494898309143b544958c1e39ea1d3c4970d5221244268593109e29a415083a7092a183c5374495892e09d44c7825b15ce27dc11143a794d203b415083ff0e121d0c25e8427022600ac30780b50f7e29bc04a8c0704ea096c24a89a3074e24b2157c1ab00c601a4296852f055e215c30986b30982209444d87a70812106411c84570eda1f04089802b016a024c322858d02f63b7c59586cc91370abc03480630a5e14b40d586b309822094204841908ae1c8c3b644c18f9a125c42b86130d52205420f876d09821912359c47f0d662094204841908ae2f443b646b38d661f363d387478472320a359c3ff08fe215c42a86a9102a107c3b681130056183c05a87c1012a13043868747097a109c6038a6913b20a8407687d9092a09d41d3889b13461b32260c02b022602d404a858d098205ea354c7cd0d6513062628113005602dc05a807100f613045e281310d522fac47e84390d9a3c0c47349a383ea044c01580b705ea0ad46fd42af8356018c034852d0a5e0abc43085931756268c1868deb0832115c3b98723022600ac3d680b504721f1c049802b0226115c39186450c96338c6e382a11dbe24b40fa8159030a0bd464e812f19722eee18e8a949347125c430859313452eae03182af035601a4296852f08fe2eac22b8bbb0f5a09143b98bd182262f36268835706b52eee3e684c50d661dcc20c830c975711fc03182af10c2164c0d580690a5e37ac4d1c60f0f8e08e44d187ac96f3054c68249a38c1e1f1c4ec87df0ab7263c49e42af8356018c034852d0a5e0c0430982af1346191422b858d02f6156c76f8497093a0c3420c8771098a044c01580b517e624b4595c2bb02b207d40f2869d0309268e18084db08fe156c3e689a3061a100427f455b88ae16340bd8edf180223bc21a837913460c3420c8771022600ac05b80b501b216fc07b892d178a2fac6a281fb02a6156a4d1c6b30e9b1eac11c8b508d67115c6cd835b131e3422157c613060206ac03180690a5a14bc45182af0306107c3b881130056183c05b80b50f8a08e43d5864500f6125c4d142af80c6228c18081ab00d214b429784110306107c3b881130056183c4ac87c5012a08e43d58b2b0f8a11fc389874d097a109c53486b3054203b4157827505ea12540fd81f5074e239c36d8bba96570c04451841f0ee200ac08980b70306183c3e282390f5601ec23f895913470254045858d02f6268c260c4c107022de46a6854c9347044c015860f12b202dc3e28091178a04c435487dd1b5630cc47e814d17551aa6469837f134508b60d181268357018c034852d0a5e06ac5e6822d109a212442787ed0b26184c3228d73048208ec38d87a516561efa116c22d0fde20fc11d8423082a09043e0876d104a2cac3d3422d8d521fd411686a9108a1fd411d8423082a1f1c5e887728d530c043f988430d520c04211823b082a1dc43e28bd1861a2cae03f802b16552f360d5806300d22f324f3c9e71b192f366c689e7107a106c40949e7914637bc18088978836210a0d5c0630cf601a429681ab0abe225c4f38b590fd9279e4f38d7c8abf115c262869507e602041ab855e96b309043d249e786021fcc354c2410f5506ae03180690356125c2048db3179a228a0d5c06300d206ac354889790aa212442b87a70fde184c44b46a98356018c03486a91146018c7828bcc835706ac40a87ef047610443e0860f104906ae031867b00d214b44f381ab109e1fb43eb88ff15c611045ac88228357018c45181ab179b104418641ab80c6228c4f3867b00d214b45ac845d16f2107c0d54b5989a6133c1aa875b17a210e20d5c8e700d2018c296867b12c614bc5ac860f162606aa5bcc353053239d25acc75d0ebe3b543b84b138276130465388bf001e3b645818f031cad2b8e208881293cf018c33d80690a5a279c29749f7818602124f3c96317b6263e09d813111ce1b6c45b8e4292c711641eb84ce91472064180881a861b20a4180882a8287050c405414593ee18da031c063061a14ac40589e300c60c34295880b028a125c6e7430d80c605143c9898f1146211c576830d1595228e24c849d0cee33ec0fc824b047a1dd43e481131a6505164c7896300c6051442388a30a560412451c063028a211c4518aed061b0c3439189618846) (ReplayFast.packedGroup 6 0x1e944af808f114204342b8856f0d0e1914325861f05421a343eb468788fe35cc4d989a114dd023e03480630a5e14b40d58035068e13043d286870f4a257c424884d0b26023c322861f1af21f5a047c47f011e10d2343c4610d0d13060d5806900c614b429787cd14c50d1e42484c110961a3c3b58347048a1e921a3c89b05160d1a44dc2490fd91a3e50887ed16b22844015845b11562654197889b13ea1d2c23f82a11cb22f8c34784349137116c003869307ae0d82260c89b0f4a130444d87a51422257e12087ec9137226c00288ab0fda09243b5474788b60b5a1b5c7471d7d0a9e23083fb1af236741bc8ecc806b06ac153803512be0dac4e2881107ee25b41f94a95968e0fda4e2c1ab054e00d44af836b138a090455982450ebe19d43078a2f0d2a0d6c4998966938b2d8c44b869506b625b65a38d2e86d706ac1538035138a0dac387860f15650dae0d582a7006a0dac45089c5048209143af896d0cea125c55e8a2e938b1d6444b800504921e624afc46108b620421b5c035054e06ac03480630a5a001c56e895f06d60fcc408c811161e1d8a1b5c17b06b62d8c5758b8317460f5c1d2836b152a09ec31189c50ede107c40b4ba391da2a525c1c6410cea2a52575caeb10312d8e3ce841f0eb12c3e20d876895d7107c3b848118846107c4084add92be06ac0318add1b3a0de407d4add806a0a9c4ecc9d9152b0914120875e93b31e641248758936b2efc1f183b50a89257e0d5845b08c200d41538897048a2acc5878762912f1e8c211875890a7066c5fe474786d627120ecc1d9024a05ba38fc61f0c8900d603480630a5e14b40d5871f14220a9c01a87a7112e1d1c429861b1b1235da44bca110e9a284401588970ade2284233810d016e02d403e80d91705225e508883f000e225c1f98d8a912f11846c5403580d2018c297852d03560a9c38f8897006a257c26d8a11136a2a54435495f89b6284457589d908362a544af49b580d2018c297852d03561c7c50889b493b3118420d895f8b2618f440b87cf13ea276456e403580d2018c29681ab0e3e257c476803508ca0de400383a5079a3c2a4afc06900c614bc29681ab0e3e2844015895f16c615bc450810d016e02d403e80d910d62e0e47e83e3087a10e414c8ba296c7257c31f81aa92bf01a4031852f0a5a06ac38f8a1108c221ac03480630a5e14b40d5871f14220a9c4af841b15d71e8c11c8aea95e3032c027489780c601a4297852d03561c7c26d8a11112e20642308a9594120fca508c02b08b619d4089895909a62d8c24c849d17e634d4496471f80c62e0c5d58069054e1c7c0d58bd1038a284402083a115e22a546194bd180c62e0c33f82a7035630fc31b4af195e230fc1f94b8397062f425d5c06303560a9c5d5867f0c7630fe2308af118670904615c7e508361faa5d5cbab170701a4031852d0356116c29782a70e3e00ac5c18be506b60c7418988710b0a387c0e181bf177705540c24bab8356116c31f471f83561c7c5dd8bab1142038407283f700d2018c296852f00560a9c26589b310e12eae0318bab0cfe1c7c31b81aa982b07040de8184975706ac5e88bab11412f46153800706b62caa5ddc71f0356018c5dd867f0c752eee38f81ab15c62eae5928b83854e2cae78284ca964b01f434a44cb89962c4e3ce8ae588221e7a571c8a10c7d1c7e15381ab00d2018c296852f08c222e422d8ae316260a0c0de802b030a2b9438f8b250fde27bc3ec4b1380c606ac22d867f08ce2b4a572c84308362062571c0630356116c33f88b908ce07045694a6386a619fc455889a854f06ac03480630a5e0a9c1458a6313ee18fc10d854f0d5a274a4d1c28b13ee268a202ca110056086c09d8041073a0e841cb8361080a10d2531c1ab054e0a2c03480630a5e27dc31f88a10ae22cec14583471252298c26d8d8c94c70a2c4fb863f0a9e274a51fc0c314c631523e6c28b0f9a27de23288b9133704ec6cd43478cea266a153c1ab00c60a9c1a3867f13cf26d431b863b15fe0e845f749b588c221aa1a3c1ab00d2018c29683470d2a0d6c040889b0d5a28221a3c1ab054e01a4031852d0a5e28bc455889b0d5a26d457f8a3f15fe0f5c140802b08b60d844f383a50a9e274c1a349e786e20dd41a549b588b6268e31f854f1705226e22d88a1000e226c31f48ab80f6043c533489b88b62f1c57f863308270f5c20947cd8c7e087403d88a0854f06ac03480630a5a14bc153875b855e06ac031867f00d214b4297802b0eb60d4c16b86370c7612b4508828115fe04644558ecd016d1d6e23288b915fe3bda3a9c3e306c10d4e6358bc6854f116c24b8439054e13141ad83530eb6183c4da42a788b63afc14c82a7055f183c66a42a7892e116c21c8ebf0c1e0abc1c482a70c460a0449b80c304360e5c36ec13b00810a9e0bd836b138a0a9c10443898fe608ec3e242af892e116c21c8ebf06f22bfc58985bf043906ae0d582af0712156e2ad86a99bfa183c59b455f8dca2fe22adc847083620741d38960871306ac3fb8e3303560abc423896103560abc423841b053e2072157c1ab10ca018c431806910a214bc2968427097a157c15787af1bfa09143ba81130056183c05b80b5105a024c208881d08ae0e246dd8a731dbe0acc67d81f505ea32e413b8bba8713156436e87530e9209c431586290fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268e16082c303c91ae60298e410882117c73985b706fe1bea00ac0350d7219bc00a89a18c12181c4cccd2b132b08ec4b6c7b7126b10443dc48e1917606dc14d48d98fda08ec3df48c38e0e02d45f982cf12591c1e07980fd01691b3609882228d73005401a86090c0e2ebc332468f86f2230a00ac063002a1604003835b00c600542c08007006a181c304866597de0ba6382823918cd0056031852d002a23bc22b817d01de2f320bec4571c81005601a86071cda00d4031852f0a5a1994340801502f906a60fd82f482fb181c0be85b903ca0ba435c853d03510ba60be85b903ca328c22f81fb07c61c3c0158107016e0bd41f881c5036e0d84456834a83cb0034745417d82fa07946008439169203bc05e8379008225140fd81c505e907962208ca308be1b941c082e90a9e18a430c81e507190ba6605826303f601446548547009624c46fb8cbb1dfe1c1c0f2c4150fa105f6720844119461b941c0834b02fa00dc2a786290c02186450487d682fb117c1f18ca303f60ba42a781b90386366c34781e502fa0d82174c6e507023b842a38efd1262002462740158d020b0416182e9001a002436689a500161afc00b801509b637fc69b4665806a018c29689350c0e0f4433788d90cca1604003852f1bd6238421a83b712bf3104517493584aa236603186650b02001c296852f006a181c02983470c120f7c3a686811b2e160465181fb00a621b438783f911b200ac49a8073025206141788893024a071a49acc4d0e1d0d1e22b834711dd199603180350b6e0dfc33289350df519961bf80350b6e15121a4c66506910cc62d782c10cc5018e1988062925f0b34573804a918f10e426a889b81de035c6d4475186e201022f2c395087d178e2d085610bb736fc2afc547126213e2202c37f0abd0cb64fe88c682d7181c01a4063806a018c196849b02d6181c52f83dd17150cb60b58255823a00d20b5c03500c619b40b5849b065905ae0b580350c0e1c3c14f84be82d700d4303852b10f1018e01a860704aa36cc03180350bc6176c0b5889b080a095430385e50a621d4422089b71bd5179601a82550c0e14ac52f4063806a095430380630415176e01a8255023910164a188b915a9095644d816b0bc600d4202849b08ae23bc4be8723086a03240618531022a13542f285db0722198c5ec804104ae04ec12a4405806a05ac1a4840491371a1c01a44e9885e13a23a3c3fb0dda087c09a8ca28bc700d40b585e31136126c3a3489b806a05ac2f183490239214e02980550b5a0b4c33147cd9b5200344cc468d82ce0e122f1c16b00c600d46fc85e30d1a14ac3a8844105ca1d6e3048d9e8ea3126c5c2468d806a181c52f80350bc6126c0b5832d88ae25f419645e3806a047401a84058c0e018c2f3852b080a178c56345e79d5e00d22f1c70f006e0e8403f8c910b11101638788790a562cd20b5c16b006a178c003866b054d05ae01a866b158e14ac5844063806a1684031816b0bc6179c2f2856313fa1594346871b080a0ae45b0471b89361174260c11109a9101601a81ab0c0e153c20284af09821a3c160871b10d51a3e3478b708e372d5c1fb468f98e61d2439344c188c621aa202c60710d6118c202443b859629940264405887202f4720416b8d1a101434684c1000e018c0b583f287bf10e41a3cdfb07f505ae01a866d087616840d5867d11ee110422b8463194605ac1ef852b07a60d1c2168f0118e62dc44c48726868f06ac304866305820cd41a3468d806a018c343c60910e10f7e34384af07bd10ee01e803f08751a1e2d0866318e2231c597432987020ca2260c4c10a5600d4325c60714bd13060318035097f18245624405806a168415c84050a8a10ec1bc827914a910167558034868f0024585406380c60d1c4fe8463153d0dae01d8750868f001c031803506b60a9e3038bee83570b0c258866280c700d4031811c80d302440124063806a168424d866b140e198c25f8dbf0a8e018c15c8cdd1262086a031c66b0b42126c30486070cc631c46df8547070201a4031843880d3251412b82d280c7239c0d985fb07ba297a01ac063006a01a40d5836b108e0d1c153841b103a118420287af09820fdc1f983a112ce37742c282b308f9130601a81ab06d6211c20d881d08c206a2153c03506d6211c0d582a71142119c20d881d17662582153c34706d606ac0318007054e00d41b58aca892b066c42988ad0dad10161a3803500d2214442c84db0356018c4d1852e868f00d41b5884700c606ac3fb867f1c660d1c564436b80d200d403181ab0a5a14bc22d836b142219d44978775048a1eba1b5c069006a018c0d587f7080a38cc3fb845b06d61c8c24a436b90c6216442f858f08b62144260862306d615be51a881c89830a04209449584921dd2209c85f10c6214410d81291339101601a87f71c6606ac03480630a5a00d42028571114214bc5318b3b1e71101622d800708261a4c71c434788c218ec31b828115fe0e841cb808f9d9a0fea01ac1ab00d2018c296852f006a0d1c38d8069006a2124031852f0a5a06ac1a3808f109615bc2608495051627dc202863e898301a401a87ed09822d622b7cd7313e9130603480630a5e14b40d58035068e19fc3ad89e6811f00d403480630a5e14b40d583470e3600d403480630a5e14b40d58347109221342c9802b0982) (ReplayFast.packedGroup 6 0x338e1db835e99af00fc22c8cd699c332a43b9453b89be14ea66fc2631379336e1ea84990bfa07fc17388e709a933660d08a1a999b239c36d4bd597aa10e23ebc7d70fb21f843ee83010fbd331608880ea9977066c57b854a861b0c344124ca98eda1dc4180876a97a32f443f74ca789ee070c2794ca581920a1264cc7c917d21f02605cc0b01922b9c1d6804a981701440298c0a990b218c2ac8850985f1e9c3d787ad185e1e92641c3a30b0d07de0fb8c8182b206320edc1db04bd31c62aa87a898d705240e94c6786ce0d941cc83e298c726941034c13887e304c21c47c38f7e1f0c2a887c488cf119c45c801d14c1315e0eb818c98ab07042274c4d84c6295a551c1a3189a35242d1800b0192097c5518bd8989f01c4046806a989b16940d08d48925f10ec0058dd7125d036606c8814917b162c4db88bc988315d450e4c3f807a00ec2c34bf58076050446a46d797ea1b5a61ccbd917b608740a0807b008130de2b58c54986713e400384f4918b0b34497443b8876032c462492f81920eb402884b1125e302e1c08038887716e40d0843b070215325fec6490c8a0a842c68a64861b0c344114be99dea1f1a06cc0d910392f4e30c861f10c92f4677887ec979b14a464d4bb5977e2a4a0e9c18f0316074c0b74baf843605046914bab818203aa5d1c9310a8d1b1e004800d00161b1a5c5c5611b7d2e0e1ce83e296cf07ec09e8aaa96c70c7c0204b5987ba29c2136c26b04d92d5e01580b29187031c46149b38b9226ca4b7c27f17d1250e3388943141a331236cc6750db225bc4764a6d801a29b2136c61904d928fe51f80409553032c61b4753802e1d4a461c8c31d290b9655482e4948f0ad452340f781ee37d2459c541116516ee2088ca4899313242dd455f893a157a4b3c3f112cd2cee33b8c388e3719bc38d4b3588c62eca21dc5b90875037e0fd80de936713f44d94b2f8af6372a19ac33518010c96126832485e719cc17943318cda0cc21a3c49b068d22161098884961f0154631401b8cea006a585c6431b8d2c263308cfc8d170c143454afd838a2f4a575c56909e92b761cb858495ab050427a4a93876e0d9a53eca6f027e063c0c581f502dd29be09c8bd694c70e7c2794a35890a27d2451cf0d1262152a359c845107a20fc359884681b3228c409408580ce03640424a1187460e6c2ff4a098512260a503c9ef0fa11cae2a8872a93ef2fdc41f49e78e921eba4edcdc510c52756430859310c927160298e8e936f0e8c2c547538052013c3a949b382f6163c42f49a3837606f4110496386f2116421a495f90fa1f8244ccc050fed21f64ea87dc854b0a9410d40278242009a3adc60f0f6d195e32b87ce8ccb31443d745c188b20dc421a44ed91ce231a16bc46105ad103e1ed8cdc86bb103c0d5416b886a320421f411d98023be421c40658d1e1bea00ac035023a00541a3806502d621f212ac13f043d047601a8015068e0472032c065006a0d7412a8e85054d0fd63f8823b0f850d7600a803504aa0b5c334868686af014c008837b019a10fa032c015006a01941a3c45b0cce0b5a032c03500ca005412a864f05ad095600a811d88c20952032c035002a047423084391c82300421a80bd06f222844a24015806a0d1c3ad801506ae018c1a385330aba0fd401a8065081e13b43048607145e3114089835d17e5019601a806306ae0fd46fc8347097e170433786090cc606ac332844100c9199621c84d31bf60b8c10e45c1806a018c00a8357068e14cc276c55d0c0e080a207c05300a217021a3c0150a520fd40318035068e181c6b34347802a14a41fa8df9081e018c01a860916ce04fc1a384f9086a0e5c45f434788820d1a1fac03509da16e41ab801500c619944af83f5081e182430385070abe22b427c81411589157e57b853d08ba2262283c00d0012141a276c357002a13b420780510abe15b445644ed806a0d5c00a866512be103c304896309da2bdc22e8d810871258e27c85450a8e157c1bc8381036a179c473843892bf16dc1bf829f11ce10d2461c5b714f922b64738c610869226605e843690f7043c268466586ae005420786650a52239c0318edf086a10e41bc83e10082035c26843f5881e15741fa85328d7306d445643f587ea199609e8afc868f18a42a784f9027e0d1a2f3cee11d2a01321abc015006a182420786070bce14a41ab45db89be276a1abcbef15890d1e75088991dfd0a7e1bf86e480cb21ec314403795ee176a00ac063006a14b400a8037053e0194169c6071bd5019601a80630a5a005401b829f0a5e0b4c3038347145e258c01586090cca014408485c11526134c26b80b7016a00ec220835706aa01943748025010e04bc10d82631815199650a8bf30226043c2658bb5008216e40ee81d7182a04ec6704347853e16dc1da83bf0b02001c4af42d3806a018c2968015006e0a7c29786070cc60b4c51789630056230c383810f0226246402084cb0276305410d42d3806a005430486630c0e018c2968037053e014c02a83d117160b4a14fc45711de3adc26980ef068d00de01b8845006a181c7354037806a047401a80630d72268c01b85c11ce601442208e40806f00d44d1865d00c6182430386b9002a16e40f28665053e1c3c01b83a1020e0be40e2858a934700d403186090c0e1ae400a866313460a7e66a829f10e1)) (q (ReplayFast.packedGroup 6 0x3352066c039000e03341e4c40506690b5e70e8236819b181c387860702fa020c06680070c0a0c4c01c83c9002a12fa066c17d0106001c18e83130072118416b84390c9e001c2308439010605f418e8039019a00ec59a8a94819b01046bf80cc800f0dd4041817d0c0a12bc2558007097f2ddc01584be800f05f4041830b0642181425580070a9e21b45f0874c879324bc38543b795fa323a041c60717de020a174c84f123e215a041c6070106347c3874173880a2314004408381060ba41f983b700721814230845f02fa0fe41e483350c0e05ca19ac05306fe303a0b9c01507c62fc41af80a700560d2c009833502e50f2601c817d080a24bc4628680876f00e4302845f02fa015421d83e3002a0edc008860706960d7a1dbc03900aa014421d8083002a05f41fc835f00e63444303834a872f014421d80cc85d30fcc174837589561c3a174c45f007205f41fc8073115a16e437942a7807a00ec37d858b070231f20b5c529199d04565598c4b0eb100e60be803908ae126c477855d0cce10d42c0816b1192001c02983d1076e133c26883670cde035c08a80ab0d2905ae1ad803982fa0a9c190803902d60c7417486071c0e3b4a174c96708c20ba2153c2a702d700e41ba8df902fa05ac1908d970c12181c4e18df31a961c1420a82690fa10dd60b580391ab1067609e818682d70fcc01c82a302fa181400a816b177e10c41af83b7060e304a0b5c2a3087e05ac03383f882d700e4151816b087e05f460780ef0c122b1451b8082826f00f41ba804b019900e615180390d46196c302839702fa0c84651845f04fa17941e48137033a1a021cbc2a30d4600e40be83210c12181432d843508720fec0648397007e09f41e481370d190e5e06485bf06e20e5c35f86db827213e235fc6db0dbe013467a8529047a2ac2351c0391ce20a8c0be86a306260c743978d970ea6328c1f88d3b0cb2032c094813509ca1afa3a9c17d063a358469f8f348e5f00e40be86a3063a2f6415184611aaa24dc79a81c30c1221ca351c2a700710f26165872e8073182401c817d079231a2340c00d0ea504de02a817d0642224c6538137032e14a46c745e5859a03245b940398c1200e40b2c6070e1d00e615188c708c21a042c080070c0a1ab41f8817d1b2e117c23181650072181c562802b16ae35145da843e80730a8c2f280388d03182434088c708c20a8c0418ae705723352340c3f900e618144a2860902fa0a8c4638461194600e43518893032e1a0415c88708d03198c12c82770d011a8e1df83b50d4500e6463845f0546181c01c843f17aa304c1668166807310c4064803900161c2a4a2c6050c12231c231845f08c21ab46cb858102cb39ec43884e502520592463c2a3086a2efc0be83f31192181c1db8609118e16040038ac514e21c3a463c6091aaa21c2456c4b1095e34bc00587528d9721843d582690fb90ba634988ad0b090a8e25884af09561b2c17482a308c210bc22f84ab1a92231c03c806b0c12325455248c7854635241748ca302fa231c18989671dba0132463c2e909562fba174c4ab0c120ba2456c69315fe323a368c02b15891a8e1af8361005614ba151c2a3096212bc25586a30d9734bc74546a38d4612ac76946a385961a1c3658cb90d46032c12d46cb921e05f2351c17d095e12c465c819d009a179e18983f28b4f0b042dc866282fb169c6b786051d5e115c477889f180210d41bc817d0b42018c05e8d811b0e15842f38ba282fb35bc2d38eaf08ae300447786050d4605f436580150da2115c3658d6f0c12169c21a83791802227c47783df118e16e445648c79ade115c44f85a7086a0de41f08c010012002c463866f167922b62f38af709e2030401146cb9ade169c21a837917f22c8c2b68d5a82fb1a8c6b785a71d5e115c60088ef0c0a1b2c00a817d0da322b4063856d1ace012a0beceaf0b4e05f4365c5a71d5e35bc22b889f11de10ec0648d7504721c9a351cd6f1d5e115c44f85a7086a0de41f088ef0d46169c75788ef1d323abc3688d6f08ae227c21d897886af2c0c02a837f06ae013c2a4807912621b2a05ecc01086a10e41bc80bd13fa25126c3cc011c320f7a5d1cba309e936066838bf88c9f02f4450864f128935fe23085711e4135ee3348abc9aeb18245c04d738a9206cc2fc4d6f8c0e3abc2d38d6f1ae619bc22b84350572045c1f94d7388ae1a544b383f29adf3abc34384c51a8535b60fe813b031d35ae651844117ea0b9242dc7e304821e6a151c85b07e509963fa87c70f5a1f7c15182649acf04dc27a4d6599ba2dfa6acc9670855355e00e80410c7e070427a4d558cd20b5a6a8c1fd031e070c2fc419d801606746eb82588007000c31d4d4f818e304a6a6c4eb000d199e33382d69a973bbc3ea42658fbe09943fa4d49859613a20f8c27703e20bd24cec10705e904b6096899c9a8f05ac1c28c13007a2faa69dc65904fa06d412f4b7796ee319a697c4af09620032202c4af0b6e1012696c009001a005a631c0e307ed2a5611b8ca315291136021844c98af318c50a8c569a3f01cc1fc4d118702303a685c5b50a990d5e21f843501ba0d5a684c39b07c5341e0cd85670a8d179606585e5116d341628985f899fb0dfc2d988d293bf065c12f45e58bca277a554c1db155133d645b84351ac200a400b8bbf06c533a619d83150dd1) (q (ReplayFast.packedGroup 6 0x1c033849b026e0cd4161835d021606ac17e85e103fe13b209bc067093600340058136866b10443f242658c0e001c105814f046e001c0f983350c0a0994031818284cb053c00382650a0d018e033849b00c60f542d685f50bfa06fc47384d5086a10e406b8750866b019c24d860904ca001c28382e5066a0ae433183bb0eaa10d219acc591c050b96003860913290b5e3be824b0ebd0b4e3048998854f1044679426580ce126c16680c917aa116421c414f8c12181c0038067093607cc1328605002a053c15389990662368a153c80d103216bc33181d5082e17f41ee87f8829f001c10581f300ce126c302800704ca2664160866303c2075c2c6801500a2102415384110b76053a153c007101a1edc50c823d0ff21e040c6802b145d0a8e2a9826d053f10440b2426d8f9e1d243ce426583e6019c24d82cb0cc6077412c82651972116421a8391149909960f9806709360b2c33185af0c1208dc1c4806709360b2c33181dd04b2181c0038c4d041508de11b800705a508de1a3806683e7181c30480670cde07cc0fbc7e704761ee20f9c067000e19bc0f2c4111c0504de0048c13181e002409b8384834b0dfc14f854d066a003c0d241b584d6114413641a78cda30b20becaab024205ba0b9ca6f02dd05963dc82390f3d04763e282390f55045e0da81a681df380c20d88a6813b206420e880680cf0274003860700cd03863e380cd84761fd2063cdfb087102e611d8880815f08ec3e0409d800e233a04ccc050f9d020e17b82fd197233740e280e10539019e406841b1041001e0be800700ce126c335897c80cf001c04185a102fa019c04e8463194627f404c866d015d026604e8ca3000e020c2d0846313fa2c0c658809906921a1c06380b9009623842a38931138d02e6063817d000e020c2d08067013a328c23189fd0172110404c834913622dc447f8c72818f1a1c0be800701061684033809d1946118c4fe80b9160632c404c8b1b069223140b98eb31a5a00a41f8836481730f4c1bf8d72813b020c44f8099013a001c2d080bd0c0e079204cc17d000e020c58d80b908c6026205cc0830876014404e8e40815f07fc2fb409d813a12c425784ab03c90276003817d00ce020c58d85a10ca2027459a8374813b27f402081f30bed02664fe8e368107001c1a4817d00ce0a8c04180af066219b408b832106260c7404c8cdd019a10d421f8463194607fc4ad80b91136027417d40af8c120594151808301de117c0be811707e23acc003834900ce02bc77385af0b5a10fc44d80491ad6367a057c08301de328c0be811707e2001c03380af07a60edc4d185f8815f0a8c04180ef1946117c0be811706260fc4759800700ce304c05780c71dba012a057c3131a8e0fc422f8ca308c604643e680af076e07cc1ac85f8822f020c443816481df020c391816481070a8c0be800700ce0d240418321063a1a1c198866d0132033421a843f08c6328c0ff895b1b52226c70882fc819b19b477388c907a6256c2fa81ff0b110266003866d066205f4190830b06920ae433181170b5a10fc0648e6081070a8c0be800700ce020c06680990cda03bc2d683f308c6328c22f81ff0f9a0b0c303870f0237041c17e40ef800e19b40be81ab07be118c651845f03fe256c3e640b99a9e1f3204cc16507e6328c0be800700ce329c304817d07e6117c23180cd01060a8c00380670132014c3028ac716d2001c1f98349088203346fc82a30c0e0d2c183843f01720b94132409982fa001c3e680991a3e303a066c007019a19b415c83f3194607fc13b82f6819b182430388850e0902661e98ce28107001c15183310d0d019e28f80628073160c4934023805607da003c007093623bc01180670d29008e01c80070936115c0be855d0cce23bc44f8083098a0d6c185802301de1824269866f19a9008e0118098810700e4003849b11de05f42ae866708ae227c011808306160264003849b08ae23bc07784d30cde1a1a04cc60514d9020e1ad8006804701442dc82a7072d001e01c817d01060c8418e8007019a008c03c811b0cb6047411b82d7018e313c03580990e1d0b5e0048e670b6e0d5c651423782fa020c190831d000e008c01c80cd023608dc08ec4bf0b15046e0078461023a046a011c17d01060334003831d0626008c02582d7026a181c3a0870e8047020c00380cd004605f41908039063a0d4c1e48605061629b2011c03902fa0c4c18e835307920c84028843b0b720134770858b038a070c011822107e210e21a9c4610d262bfc450808104390336003817d01060c7401c84ab095e12c40668079001216e4304835317ca2a9403584330182010456084bf838a070c4e34353994610b41db8ac0823701e42308d7b0d262bfc5f2811b17562282066c4b1095e001c0be808306420c2c01c8605019a29b401c817d01060c4c18e8007019a12c425783210b720134770858b038622fa066c65106a5001e30386090106001c302817d097e00e4066865b002a1a042db8b77158a00ac38746818d0212fc04180cd0e1e05f418e8b3517ca01040be831d064200e414f86fb001210c404689ac8d031a04387423791863bf411b468182fa020c01c831d097e001c304805507c61814066865b002a1b445f8465b887605ca327c02b17e117963c885590f1d12fe01c80cd08c235ec5f284058c12) (ReplayFast.packedGroup 6 0x24aa21dc03b08f110ce54c87c686b3261c003835887930a8412c832486b30f241ac880c864b2c44192865287d32adc3e343e7953a21921efc8311072155441a43c986b2288a1e1c7f5088a1f92001c46b00050ede5ec831d110d0d5e4e786530c8d0d4e31d857114190d260a08040868f2f8418583f2853318e431b8283141908ae57e8cd083e7098c4c041ab863a0ff20becb6716c505de0c6818b03f60522013c02b05e208046988aab134a041c01381c10e0e06a2013c02b003208046988aab02ae05dc0838041029205f4013833b062a0d8c0d5811b05fe03f407280ac835717a40d5417d80de07ca0bbc03d007e0f640a4831f0b0634141b1403586ee1512012c02b02fa063200cc025146e00ac059807112b201fc00c8035020e08ac435840d0672219a01ac019004a339c012802b016601fc4ac886a80330064012802b016601fc4ac8035157e14a42958523069212cc4354035804a28dc083802b016601c44ac808d045614340158025146e041c1158959079200d40bb422b82622de4005417780560094059807100fe25645e44035811a004c0068b950c16181c25b803503a6349c36e40df86720cdc046c4b5000e12e200cc08d004a00ac059807106a6006451b8107066e00345ca83390676037c160861081bf009451b802b016601c41a98019020e0cdc0068b9503ea0ce419d828b05ee19a4308408d80560094059807107920d4c00c828b12b20234051cef700810236188836506c214ac1e68b83073618fa012c02b011a028c294835d02ee0e9c04883c904560a2c1a980250672255c10d80a5027605fc02082f50622037c1ab836084570d1c11580df82ee0254048808d01460d741e480cf012e00ac303829903ea077c0c280df02620104012831106ee26e214cc92d05ba0cf413a825f0336068c020802506222a2a115c347014602340bb8529074e0254048852b005616041ef8025076e04c46f38d7105322de4496860701b216f41e1849f04550f7e1e48177012e0e9c04680a306ba14a4015801306720d5c1b0831119ba010409d80df1aba05ba1e4c07b070f043453343579bce0c241c883af070d0d1e0bb8095012200ac1ab83b706720d84692834714ce043414f434780f602941a343b7804a04c45bc892d067a0d841e68d9a86af05dc04a8097012202340158357014a04341db892d053e0c44012813116f10ede02a8ca100260c440b7837581be01021abc177074e028c2948d71011a0254295802b14ce01ec1a38311178a04c45bc892d0c0e0364115849f06ad05de0518177074e0dd405283b70a5614a4046860905a50ede145821b02fe08bc17a4397866e0d821bac3a706ea299a0bbc3a7005605dc5f98375822621aa1aec007006905de05185290a56023401580fd020e03fc533807b068e00fc0bb835506ba21ac5068c4505a50d7607f8d9482ef03f41a3835d178a0c440bb836086bb03f41a380ff0a52004c1ab886a86b30fa41f3881e86af0f5c1b0896509a10d4e098892886930364115c41b0d65028e046802b0146014c04a8093020e29f4024822b00262c5a115c0a3020e299c03d8049012a0234049802b00a62fc40e9813b008205de1eb886a814705dc046802b00fe01c403d80a504ce2f141158365066e0ce449680a3054707d46404267802604c453789510016099c19e8aac84572f141888cdd008207ec115408d8056148c178808d125a0cfc15180710c1a182c051408d8a4600ac690808d01fa041c0258a67067601ec1b3836507320d1e66e81a900810bc60ad81f503190b9619f83cd06c50b4e136841101b108ae153818d05ea08ac0b742a780aa01440fa818d12320bd2151c02b14ce0d9c1b2810d07320a7e66e8d15008109b6186882c84cf0094051824f826205540c54177843a00ac0bb824f031905de533821f02ee04c410e8e830056044c08382f1016600ac133815b0a2a26941e6836684cf08c40b7805503c228b4633840b0696099600880a2849f0bb45334237865e24720f9c08d020e292a0d5c51b09e505ce1da83c109ad053e3d887490f2904de35c8c6e814f029c206406799361e3a00ac51d1935001e00a80670936001c02a85b7026e0692003c01503e6001c033849b0c0e18244cc89630b4e053c32e8173054e0a7c033810b17bd05ce00a81f3000e053c32e80670936181c30489990b4e258c363810b17be29620a7c0670936001c30386091332169c0d58506826f0dfc2db80670936234c611843f19622bc2063c7b7083a1ed2031c51d0d3d0056303800704160994033849b03e604dc302801500c609b412780670936018c30487b9026e18140038265002a170411b86271bf2053c41482a3047a33743c18173018d018e0f981370c0a093c13287d1046e1f9c133806314ae20a2127c26500ce126c0f981370c0a0054169824f04db16b466d8662849f0b4c0f981370c0a08dc132814f05ca104412740c780a6019c24d80c7043905ce313844111ce18540fd81730339093e033849b0c12181400a85c1000e1edc40c8553143209b411e87f919ba1e041e8871b008207ec09d8cb3049e061a172c00708222052169c00705a504de3038137104e001c6f1413783e6053c17286090c0a04dc67988250f721f9c26f835d035616341a388b50f050d1e679806702160b0c484413784ca18140a781f305ca)))) (q (q (ReplayFast.packedGroup 6 0x1ae06088e708721274003849708fe1834259807500d602846918c9b110512ce4e184b30822207432b8c0c896720b43dc88cf0fa1040e4be886915ee030c0038103093a1264004870b1bfa25f4081849d09322bdc061856d11ce002421e856b03b632e438588690ad211fc4c488850f59040e4c1886912fa2bdc2b58103000e11fc2598c0d1bf912ce23f80c3000e138c6068e3882072bdc06182a1174e15a40038983130e153c31589bd0c5e12cc0814995875a33e446949898a823084130498795ee030c2b68986930721a42b48af70ad6260a4c3cca3087a150412f8d531201260e3d680c304721f1c2718d5e92fb2bdc061897d0b3a03a421c497d95ee030c478856d0ad21b1c4be804b15fa039c554486995ee030c2b689830a8210fc2b68af7018615ac5ec81db148a21a40044983986e3172434c8690ad62bdc5ec8983147d25f6363837f087e0374065804113a2012a4bcc11309a125de159827b126618e44b3c3a305f20bdc07181bf0081258e02383a30c71256e0ea8cee929b01fc4ab494590c2185c63b8007106d0ede1db8b7e918324c414188c1141e18da498c63b08ea2b4a497c2b905f124b614482f4923f01fc5c348ff907e2c6442348ef96b623241d7802b1525233e1548c0c89571ef425587b8918f03940e08219052923163f8861b0fed18863d4861b0f5d077e54b862110b905b60ef816c9187014c08584a3192d22de5e887f4916b33843ba46218c4220e22dcc5b70b720022456c46f11d9195e32b881c828b25dc235814516dd227e035804a91370b0c17d47db99a61f6c31288349103044c33b82fe90db1494620478d8c122ae23abc1f905820bf207dc0fb16661e1a368c78d0aaa1e220dec3a315fa1b4207dc777048a1d5c5638ac5022606f433a86770cde1e443c7889b0f26016c3bd860f0f0608141318279197209dc306878b0b2603ec3c2848b182d03ee3c9878f0f160c043c488e714ae1e341bc8af701f5081617a894d150e08120dec75702261ddc440889b05fa0be40f381bd040a2e64436889b0f1e016c3bd827b0c1a1e443c58cd90b2636943c6489b857e0acc3c9805b0ef522063ab811310e6226c4408c7f03fe0bfc17e8afd057a00241ea889d09ad22063ab81131136226444087809133226450648818eae044c44d84410eee1e4444082f9056626243bd48818f221d5c0898873110200241ea889b15fa227c15082bf05c21e4c5af8db6913f098c3c887570226227c17e48818eae226c08982bd11020be417e879104c6227e0de88e71911226e0898873113600240498113163a33aa44dc11307aa136244cc28d1875224e32082e11139220608982bd0a3611bc2bc863690e707e4699486d8c121e4a433c11309b11fe63c7877b18061e323e7c6750c811f363cf8acd090a001c3d746a580f61a923bec4f3063201023aac0750095169625285a48ea311444064483890627d23a6c3490435174e17c82ff03aa08122d2c4a700110ef61de80ff0011168e2d185a5001114fe6308b4885ab16842b1853d0b4a168c00487510e9a03cc07c85d70ba614fc16a475393ce1f8216ac2ff04be0b523a6c2a10b1a0b1c3a68753058e29cc2c682a10c8e1f823a9c2c70542153c2c682bd0e9a22641638a7318111d364328b0b0e991d462c6854f0542098c57e8daf18f618ac3a6c64710c91cbe2a383bb0a951c9e08080088e370e7c1fc470b858a2e9237dc07d01d20fda36fc8071012200418088028dbb097c12c80f905b51b5e6848bf085970b3416580088da3096c23e80dd0081122603b804a889b122422646c7980222dc025459d8346097a155c59d0556191a35fc3ff10ee21ac35ccb7f00fe3374357c31d07f1130633b84c08d470b0c1608008840f081c0288c5682d70c840b5435f86260d7a34fc771083220a234acc7f19e103c607884d08d1b13d4279814106460102340c08108da0fda333ccf70a8a2f041b980088cbb19742878e511d7e203232ec50f1ca2107475f87fa8cb71c543154653856e0962328c5b50011185615b800882ff05fc17f4477808211dc0fd8cb28bf31dd411f87c88bd3182c51745e18f8a08fc3b8404d8a4208040c3404b809601322e0c04f01470e841d183f2809f2aec66e80a2809b013c02680088b7b0e841fd45bb81f20bd22d3c5a70c162cda2d3c60d0f92169c33b85aa8b4f18343e485a7040216ae11d87f68b4f14842cf85fd07ba202c3058dce8b1316ac2d480088a3719d447682f8836706cc10244b9805612e228ac07f16dd1436651872280530ce401445078fee001c3f4408f9946023a168c2d1001113b631d847115a5137e1d083f2898b0fcc1fb83a10b7d0d4e1a98298897f0a0439d44b987ba14ac1b344b5840214ac510435391820d4a00bc3d714a10026005800d0012005c49684b5136208ec12082490dbe1c9c58a860f016633cc03f8e52896b002c0068009002e24b425a86af0972183c5c0823f04722c5439380b312b2006403f850e897300340058009002e24b4679870b0832256458a44b5801600340048017125a092c11e8b150dbe02d430781130e15114630e8450885b00ec0cd8c8684cf0fcc216830880af1a7402b8184812311a451c4029805602540488267005112ce40e844b10c912c61258d230ee912be19486d689571214240849b8f92001c3dd44518916) (q (ReplayFast.packedGroup 6 0x1fc64f8d6d170e31fc39143e987be1ac4313845304760fa20e7c503039e13fa43bc0730165217619c831316d10f7e42e87770c4e0f7c2aa841b08461a2436283a70dc208e41f4c60f07d121761ef84150aa90f9e33b820107cd0f7e31383df012d1f7e63f8b8487bf25ac33b854f04020f9c1ef864c87cf0f7462143df87be109436243df92d619dc313811307be1a241f388691a8200fc0ff83d50fbe2424659851f19ba21dc1f443e7822625ac33b86d10a9e0f9c2d281f90582242442e43e78c4e025c284862707ce25ac33b811308fe24e4484487784721b821efc877022625ac33b8627110a0f7c4c0826311e6025a442c49708221dda43bc96b0cee25ec20e864c90d331fc47c485d984a16bc1ee85310bed1f6e004875387aa02a2368c6d10d62189c306823b07d11b46368896b0fb6153c33b87df040217fc1ee87530c991f7e31380968da3155420a86d08fb7189c4b58521012d1d4e20b86d18c161dda28bc5891232145a054c66d01511afe25684a900111abe0ff8c7e8aab155441e4453882e1dda04bc753012e1b4411e83e908a61abc35f45558aaa2102357c60f0eee1f6c5bf807f050e337467686af10ed1f6e3bb84110d111dde413855510451afe04b86d104861b82344c8170aaa204a326c8050aaa200204bc7911c961e4404b823d07d1025e2298d97012e19dc3078e6c812f365c3a9845310ba18241f380970c1e19340498b7110e6044c736464d8a3e183442b8b050465147e15d82bd0011025e30487770ea6114c04b860f07ce365c42e864d0a3d025e6cb877707a61d4c229854f012e1f6c41586891a461afc6f5846910cd193641580530b120f0442b897b146a211228fc82b1b2e0f4c1f38dbb10ba153c28f85f510ae386c1ae83df091626440a6864d04651f6e1e0897b1cd91dde3078809082e20aa229ce490da236d4368855508a51d4e38886c504961b42370cc710f491b163b785550ed51ad633b8cdd05f20bdc08881ff008119762d286628a3f147c1e985f48cb719bc4bf46578216226a317c52306b9188e28e835c8bdf044c33b8908845724c41158bc6896712cc3ed44ed8fbe0284003871480c316840308471141a17bc276457b8c3e190c3118ac3161615ec3ea862f08c200143e5842b1d9a0de412086930f2d18be00287cb11422c94124875c8af72b0c585861f0c8615ec311456388c2158a2bdc461097a108c767842b0eba0de403e88a10ac736744c2455f857e0bda2aec20107ba14ac25a85ff0ac615cc2bd892312d2130408883c111b60bec0f180088a7f04f450644b3800e188a257c66f10cd125600384ae871f001c24a42ab800e3c2a065c61f055501e60038d3c809701e402540bf817e012a062c0c50095026e04d804a80df01bc025407380e6012a038c0710095021e065804a8023004404340cf8022033a007c00f019d027e007809e86971e14222878082db15a457b834b02da11b41fb8b2900fa2024212877282db05b41a585610ad2218442b8af70a9e0e3c422871706422634404438f8ac215a430389d486970d2c0b6436b883e1dca1a5c56910363c4c2b4860f0f8e08f411c8791179a1eb20b6c56902da09ae41584190ee505b62b48e6d0ad205b457b41a580fa11b419083fc82db20ac6f5807d08da0ff419084171011058640d8617101d036e3d587af0f4e11443cf40d78c8a3b4472640d382221ad203bc98d0f4501d6009834a80d7098c32d405985fe256c17c4033801600cc02c860f00d5016601980070ad2002c08180a10ada2bdc2b5854f00b201d41ae862908822a7c40884331936348c4c940758066002c305806b90d621e41908bee80b315a4005884501a60164019c00b15da15b40358ca30066040c03a813302ae049c2a08ece80eb15b4081806b00ea328c03b8af680d7001c2b4800b0a9e01ac3d787ad0f462fdc3ce406b801615a40358dee81a7106c40d406b800e002c2b481030142153c5444033800e15a42b0800b02062bdc2b5854f00d600cc2a780d3102a215c4fb885881a72b2c6f786790142153c06b89130542034a06bc9ed0c55034e2a7808303ce2e22035c06b108a2cd4370406b80d61f5459a8e9080d71d2459a8896806738ac430400b80662bdc2ae800b164a350a033c8e70a7d016657b856b06d613c445f403380d60d742b48561020615b42b5854f006621843ee8e2900ce091c12587f31a461dc2019c00b00d615a40818af70ada15ac20480070142109c01980070add00ce25e8deb1dc6153c314859313de09ac3a48033071e172a019c59301a6035c3628059082200ca06bc80d0fce1e7c69189f2801715b44738af71d7e125c005843907020306060804a81432f4c53987de801701ac2b688e70206001c57b85690ac2153c75f84971dbe31842a084390016036c06b84d30cf6183c0b0816d027202841e284d082db049c0b68ce505e905860998ef281432b5c4ed875301421f642c985ca8143016c3ca823d0eed01ae03580a106fe15040d2800b02c21834093813902662b120d2c0a10ada3182050c06b0ada239c08180a10966157c24c81a48abf2d2400544b380d616cc2af800a8143067c685406b8ada239c0818af700d601d403bc04b00ee0fda03ac3810636023a035c56d11ce01ac025838119d21972035c56d15ee15a4081856b00d62dec3068bed1589) (ReplayFast.packedGroup 6 0x962118c22b046209440de8b610d8e0de42b2843d020a2b840434251846208ac2a781670c4e0adc67d837f04a615341288257120a1a22129c37f056e08ac16a8b09020a10fc61187ff010d08c6115803310a2068c11888d3071e33ec2d18cfd0782218c082885909b611f415987c9047a1e4c0e9843704a6331c6fe447d845600cc4288167037a096423e8ebf04ea2fe43d789a31a6d0e3e15b8f1a846314f41bf861514c908ae1188c1117ba08ac15b837f19f508c6118881d1c2e0e3c3a488e7010e12542cd868882cf189c539850918f6188c2d381670b562f7424a838f11cd059e3138a730a12188c2d38c7b112a18040b3803310a227f4454889105660ad43e48cfb1dbe33f445f48a98346153c57e88bb1dbe28544e98d8482cf189c63d850914e6188c0b388a9197201e466b48a98c4e31ec284803314e6188c2d389fd112a22a43ff8c2315c2068415a82588fff0e0401f8cb108fa1ffc15a8b090f9233ec21a85b3117f074c46a48a9810e097c0dc88bc8b4f31ec22e85a6871f09dc1c74895893a0adc605474987020ca46ed88e68c47059c56545ab86f232e4020822b11522a341c741678c4e31ec2848a730462059c08289fd08c6169e06182790d11059e0b3880b0c4e31ec2848a730462115c4bf8edf00120ad420b882d19b214f475f416794e6059c3c982430f5e2bec148c24b0ee908c6115823106f20dfc65c88a9001108c65ee88da82cf189c63d850914e6059c42381050a56080458d85a70ffe08c415a802512c108c61488dfc82cf189c63d850914e6115c4bf8edf19f60ad44888b608017002c428874902ce136c311881d13ca0d6a0b3c00b10a2136c313883b18f6059c118881d0c4616aa3a4c54f0ab20f9c43146238822107c41687750c1e00646fe45ab8fee11144c089cb04c6086c3d742318016214426d8167122208c43a0804f09ef1dd412487f68463002c42884db02ce37f43d78911048a38e43ba8113146600ac533823100fa0614117c1fb0081059e0b3881d09ee04a44288dfd1476244427b869d02520fcc38b83f918fe256c0e185ab1c72044c519822f035116ae42886231136012427244f78d0204ec27ac04118fe243a0b3c411105a183c3e4841f0eea37f400c85aa801714a4634881d001604cc09f813d09ea119c20f877500562544020810f005638e46fe8a67016a24ec03780e5012610f4153816689eb14a4634881d1c5e002c09e81330a5200ac4a88041021e13d4279831500de299a27acc69103a20ec222862718f62732005c52918d2207427a854f001622fc2948c6908ce14a427a800b09ee153c40e862b04c62f5c3d788950e921fdc3f08689018605f4717400b8c4e14240058c7a93470d6410a8602892b2f7424a4993875e1a2a4c6c113110226261ea8a770bfa29e457e8bbc930f084c12180fb04721ef43d985ef1565206640c8559102526163ab85a48cc719ac33186a30ea60f540ff82e718fe13524c1c52717cd24c61dc868b09f122e633a8abc8e8b07e433b811311020bf457e8cc28e8700fc01d847a83a7001c08280070e8620b4233835d11ce115c40e841f083a1dd4405860f1bfa00ac09d802903a6004c5564743800e0ffc3a1845709cd1d0e0038b368c470c4c3a283f888cf1d0c00388b90f5e2b6c31180330a9e119c6dd8905950a21923a1c00711721ebc56d86230e8613ca45cc007130a260c0a088b911ce0414482821d12622bf453149839306088a4c2c0e7000e26140a0804111ce0e8c1cf8105120a13ca4c2c21b13072bf46194931843a2f6457e8cdd192630ca46ac23d0f251d0e6a680070426090c6fe87930e862074651846308ae04f446a81048e87001c3a149058a320d72454c0c91151156e290835c820b156c082467f910e0fcc1fc8717005a012c020833912610ede034889e84570ad4786837916c102365a4808d0869041608289e31016211c211841b0eea2074115831d1c721c8c1db8c948457221c71c4105908e041471c867f108e08ac4288ac9064208841fd8081003a2414320422b9c7219fc70b881d0456207427088471c120c2c21188870ee925fe22b8ca492fb01cc1fc496b8026226a4adc1c101ca01024a8c3d7063e0da2498c39b06c124061fb83f300fa228452448db892a376c651448580fe1212467c44f0b89233603983f6917f2fec41d489b8a8e152c1dd8382912f2abc2e242c584b20b1c1628008910b015402884ba8eef183c3e446e180e2227a368c9b310b11b1610e8ecd07020de46d6804a8d63167c2a346898d12076c21c843d07720022344c0c9119919465a08417100d193628f80090352056460a45558516141e02c821a890b087c0a089010439120624084850a0d114e1d68a6519fa0324328429196462a8c1bc856508be10f419480868443283c1488a0f0282114c1104503863613e2229ca0f028211d400e83f109f1102e0208c7f099e0e641f943e982160022024c3e90c9a25ac31380970a5601241f4864d12d61a2420d855507ba107c362802b06d210443bb8b5906720cac01f803d0da200a420580b300ba183c635440b80921a24208840b0eed00a619c833d005600a405980b500e20424098895100110f7e015824f07ba2d641b4830300e22f0c059435f86720d7a024c3df0d620fa4326896b0c4e025c12482410a561b1437080490056))) (q (ReplayFast.packedGroup 6 0x1e44089859b08221e0c2d587930f0a11fc251849f001216b417a81d10b5a1de412c89bf0ef516b630b89388b5719bc25084d28b370064010878108361e1c0d5811308221e0c2cd85ab0f26001c471866f0e860f5c66e85d28b570064010878108221e0c20d87870b361e3c0d587910b56182c22c88e70f16337418087890282086a2d5c01900421e0420d878703561e4430984110f06166c22087850e8607cc31485e50f12086c10e8d2302720e7c1ca89b900e1166e1ee8d410e8a157624f84a3001106ae08980190cea06ac2aa43fd82262c72010c01900fe2bec5bf89570ef6098c66e87910c320c745c683fc803f16b437a8021003e166c377823d047e1b9c00c86e2803f007c2ae870c80431be401085aa8abb1bac11c855c8b5b166c11d86ee8b57105c380459b803e1834386455d8c1a1bba2adcbf51a45008600f860b0e19007e2ad8701003e181c38c401f8aba16ac377801f004208e411e86eb0dce34642cd455d8aba1c4a2d5c55b16a9169e45d81a311c1156e2d384170df2156c00f8021123a31a438445a788221bf22aec01f00422ea22adc01f0042166c2ae855b0dd5157600f80210aba166e48e87088abb104437e84190dc6105c44486f88ab7156c29484170df1156e12186e68a831c5431288388a231f343d145098346066c06280bb06ee0102273c05100a60b1436e44b18a562f9a24ac107186228da23ec2ef031a063c0ab8c9c871f0f5453c84ce85ab11a456c42b78a560f744ff85a5096a0f9c10085ad0012042c32b8afd09a90aae1008a9a853300ac0898a3317e603fc07e886903f6046a142c3e70aba15e447642578b1a12d2129c52918d102fe05f804084a333b403e8694837b19d413d8299037a18ea0dcc1b9098903060898529146600ac5338b670126254402080e501ce0a9c00483d1157e25e2047c08f0e7e0304396823b04a10306047873f01821c9411c82518e5210545a940c1811e030439f422b874627a453440f78a4e249205ec07f0455023e07b8721011e1cb4124823b04821c7439487250c1e1ce420880bd0e6a08ae3a0813b19d9023e07b872104561ce41288731084a107438e87350c1e1ca411c8725011e1c8c3408469053d094607b872104a21ca411c823f0e4a006438e425184561ce407b872104a21c740158b6c84a303dc3908245083e1c9439a8911009d08ae07b872107fe106420884170e3a1cd439880190056044c5198725016e08e403e8729012608ac128825318fe19341e8839684a703dc390802b1466044c05b807d04560fca128c22b178a0554118804101220f5c00b83690a462a82118c1fb1e1108ae18e831300822f140b3c1fb02aa3c2207bc243048e092c392872d0e3a059c39c8411082e105405e87350e621cfc07b8b7e8357226458e4167847a183c394408f883a10940474137809218a207bccdd08d206aa060c41b08461cd41d3871c817b1064208808f8e6a01fc38e4067839607aa005c13700ce37f4307860d105a2cdc42c84170016202a033c137011e02f4194822b00ce03dc09d88a306f2013c02080c100f210e207bc0bd011e019c37f832901ee04141288cfb1e1a0de466e82231c421d5402040f784a6023c09b8067045603dc63a4067826e023c05e813100ce156c1008187024a152c07bc379009e03da033c131020a019c76f816680cf331c143806682cf3b845578cfa826f023c05e83290f2604dc08282430f5e059c2a2854706f20dfc1188b03096108c666e825683bb04a469b4167846204dc04780bd020a1e4c12187af1dbe17140eb81dd06520aac1bc8cdd050a071c5578166850b1e4c09b82430f5e08c404780bd020a3b7c155837919ba17140eb81e306ba0ca415b828510a22b540b34285825208c409b8863050a216215bccdd17260104088892c850b136c69b4231811e02f41948793026e090c3d7810514ea08c42da8009050a019c12881350a22049a142c137020a023c53a82310b6a002424e80bd0a8610d2118c08f14ea1e4c09b82430f5e041405e83290a8a151c1bc8cdd0462095e1288cfb032a059a128cef9050908c658180671981059e02087550182331209bc793017a023c11582430f5e04dc118837902cd08c6258879282cf2d2433e8c74826f08ac3c982430f5e02f407b803f19ba1b1205ec0bd08ae328c22f813702ce0fc47418aec826f02f4651845f08ae119c047822b02ce2bb46cd8747026a04dc025416793361aa205ec0bd01ef207403c841b083a107c423880b14161dd205ec10508ae207420880bc811f059c2a78a85011d02f6416860f0c1622fc3e4408f8a9e08ac3f089e7011e27f407b82310a7a0dfc1288cfb00f202f2128c81d051207e420d88470cee2a02118c08f01ee01e421a40f7953e27f2047c0330c4e041407b8231011e3b7c21e8439117a0e042a0849d092e070c004856f07ee012c60d8610811f08ac0198627020a09442c5837907423afc416808f09cd094611580f7020a06fc1438c911bf6042c2dd423181ee189c082822b1dbe08c412881c304a70a1c10d42518066162c033803d07de37ec0048beb172a1bb2118c0331dbe10f421c88bd0a3e0de414381bf1486020a07bc0330c4e041411587af04861e4c6fe82450eea044c307882d082e202c519802b1dbe024c07b864d117908ae115854f02ce08c40d082b5149e) (q (ReplayFast.packedGroup 6 0x23601f82310e1e21e4015886b0c5e08dc0468abf1521023643c886b0e1e08c401f862f046e05d40038b2901d21c1408c8415011a0e0411a86b303fa0bcc039812f15550bce01d802b0d062ad211ac62f082a00ac1fb8073025e055c30681890f7a07ec11a87ea846f2ca411b808d070a23241838b68846f00ac1d88abf11de10d20bac87910d608c4594870f005608dc317817508560c4c03982f311de023455f843485e7001c01d803f1142066458186370ac60cb435885df17e108de0748705023210542868119082a20bc118803b05e60a344218ae3108218ec33489a7166d08c6220870f10f200ac08c841510d608c411b8ca3141e01044178e6d063a0e6c1e583690a5214ac41e89d7108508de2a8887910d61c3c11880e90e0a046420a81fb046e0f4c41f858f0c5e10ec55a828d02321054417884303f6157c2288b368abf19a42af458f80561b5c02a82a300490f4e0fd802b12e62ad211bc5510e1e21e4015852b046e059c0134237823210542a888790e1e14ac5b3883d00560f4c09482ab029a20fc26d8a3b107e20f411b8b688aa303a43828119082a143612087ea87a714ac0fe818e846301f40718a6681d3046420a870f10d621e4074878703df00ac00c82310e4503a6435870f10f205c407441198e1e21ac43c811903de1c143918021195e0cfe01582318d4a247a0f7c2390f71059e19f83d306cd046608c878302ce32b2074c723090a01fc5bf821f0dda0fe40748135063a01020b3c86b0e1e21e40b386b90e09059e08c82430f05046643c870f10d600ac0f7823110d60fe411888790a1a14a441188210a5620a429188250232207c435870f00fe1c1434281671a1e20aa0b3c02b07e611cc507855102ce25f22a8c8290aa219f4413858f1392172c19783c513f119f62b8867c8aa320a42a78551104e19f64da8361066e31947868008846321e433e870f005621ac18e831300821a0c03f80730e0a0554118868584821f9a341c0b3170e059c5e1450d8cfa21ac38788790a1a195a33ec70f10f221ac03e8c6314cd195e01582a3001205640dd8041063a0da41cd83f28a1b1c3c43c802b10d607be04980b50166041c03f86570fcd04663878879005621ac59a862f03de0a8c08c8009079b024c51b42a380560a8c02083b1062606ec0aa8bc310ed06ee0c581bb03190a8e18e83cd06d107be0ac818d03de1434020411990f218bc435870f166a00ac33e80090546046233ec8790e1e00ac4358b35020e1f9c48f865784821c12318c60910750f7e29583de8c5b183c3dd462399b2197230cc30706863c2a2d5c395146105462d5869702a10eae1d58323009d179647687ce85b3040461341af85b216dc0d742d9938a0b622edc5510fd9174e5c784b68b6711fc06b459b88d60db221dc03f087513ee02583f6885316cc2a643a98c622ecc450438b90461f9c3c1872b104d0db61458b96869301fc12a42d1864613ea167c3491b3506be16782d081db055460a40d58a4a2cb2000c0010c36164c1d486448003267c2e985e501da166c35085ad0c36164c2ed853b137a18a406a81af071610a42a0800106d9179630d89128ba7164c2e681c913211716208860f104d13ee2ba84fa86b704c449e42678eda106441241e98ed6106441140df83d2099c1ad80de8b77214439988588b6b021c21e42b1827224f2047c72315f601fc38d8c94803f007c04782b0889b007c047844c836b023c0da45ad803e023c44745ab803e023c3484043811e007c021459b803e023c3424541811e1a0a286c45f121d141e3c5878906021e3a240c7eb09021f9a276c54109d912be33687568867041c04a80b0869701c403480b0835719b4003827511ea0ae40d58a5d020e033c00781d180e208720d9c1d1036506ae13a892e8283074417a402183562dfc010823d02821ef420d87b68357008411e81410f7a098c13a828b050e1f1c0d5850d0d561eea0d5c021047a0a2c3e3801904ea235c30c814104c610cc31641418226141c0a08b7f012233720a0c507004208f4257867706961edc2cd87bb126a044c2d58cdd0356182c0a08c988b570f5c22c84d08b37166c010823d0f6e12bc33b87c503561f1c1a587c90c26111424587b90b56275c3df45ab8a0e008411e81ab0f8e0d2c3e4861313160506089821b043a050409c80711a460c4419c83d706120e54268459b804208f4257867703561f1c1a587c912da166c3e24507804208f425786770f8a06ac3e3834b0f9211fc2d585068b37305c2c9860b0f8112be010823d03561f1c1a587c90c26044c257847f0b56166c3e28b1d0b5a24e417c45ad888225d22d5c07f16fe0a1c676459b804212bc23f823d06961f240d587c70a0f305c2c987c10c1625b2257c1130032135c4bd83d719ba141a1a5c021047a06ac3e381130032001c337859b095e311426983d719ba2dfc1a544af800e1eec30b866f0226169416082f904c633741eb8b8d095d166e3378113130a25ea1a5c7430ba5008600c80210f02104420d87830f0e044c0d587910b362c743c785ab0f260d2c30584970f16134418083d70f12128e66e8bae86970064010878108361e1c089859b163a06ac3c887850696185c25184d107ae33742d68baf0f1116b63c885e50c51128e00c878500421e0420d878703561e440f9801900421e0420d87870356) (ReplayFast.packedGroup 6 0x15e449188ed08e2044417d84d505db078c08083c100110afe03588390cee023c3d08239048609143dd87850ece17bc089837d0a3e224c11ac6771482179207bc20101ed06f61ee85250be9008e01182ba80b7044c3b340238046016c41b81bd0cee0bb411a82bf098e17b417d423585da016c41b8677004608d4320892302220be2176c05b106e19dc476846f07b615e42fd82ed09b106f633b81bd11da11bc1ed857909aa0bb42fd41bd8cee06f415f89230bda289a15fc3db0cee2cec2f285f3099906f633b82350c821304491405b804601ac41c81bd057e12cc03588390cea016c04787a10472090c12287bb0f0a1d9c089837d1a6a0dd215fc06b000a20e205fc1a1033614240048373161e02fa02dc05b057701ac41c405b80b6023c3d082390f75016e04787a100b608be122876682bb19d4476851b05ee0444117405b8cea1724011808f0f42044c5c882f90a36182413d83cf07ae0e741c8883b0fa61ff402d81f500121514681883502ba20cc3078a19103d008e04787a1004608e4121824510721eec3c287670cea0afc15982bb0a3e044c068837d06ea0ecc269437d8cea11ac2388a0d08de0a3423b437582260df426a4343856a1852047c06b011d0cc633b83d507b6002466e8331058207e477542e3810a33fa047c839125220e436c8675000a23741b681c312d101ae313802306ea0d0c40783850fd201ac3c2824b011e1d9a035c02305c60dd41a1880f070a1fa4027846908660d6c098806b04350b8e171883700460dd41a1880f070a1fa42ac855310620eac41a42e380460dd41a1880f070a1fa41e98767047e092c3dd8785013f013c234823707a619dc56c84cf021610ac171843302aa183c04f8232886723ec27d442d84320fda215c04f04020bdc28f84df11390f4e08982d51ac90e1612382490f0a02f43b3434380460e141a141b591ca010c0da43858822107420f881f0ffa0edc3b343438fd20d0c1e5437586ea1e1411e838d0f750dd64178c6d105e10ac011882f03de0e1219fc33f0e45008e3d08241048608e412287850ece0f4c1ba87bb0fd210b40b383cd004620dc21985230a5220cc41883010c6110ce0b383cd0cad008e2958022879b041c1e6442d905e10ae21087fc86eb0f4c122876704721eec121878504821fa43078375022610ac1be88850cde34d2215c60f103e044c3068833082e1ff40608a0b02ce0244418883700820c040fd865b107510a6089802b0a46059c04881bb00810df623f85a51076191432482a10bde20dc2c9837c87a708e43dd860f07a51056100888087a7207c208880e8797104440f43b78c1e00821c9c41b0846203c5bf8766871b183c074438588461d9a1bec60d10650dd6313860918f50d0e11d862c865b20c40038850860b152c2a389c507762852179c1330a3a30a2078c0ff01e10b861f983f7063a122402041cf89b624740e7815085af0fdc1f9807d0646355a07ac0f505ad0b0e3c280070f2503ce1ea83db0cee28ac66e88f301e6044448c8374840b044c13a82b305f219dc10240a985820b0c00482e115fa02a2177c3dd184a16943ef84d703fe042c3ed42eb8a4a0c841ee82c906d204f401642c998fe2ca2011c2a300460022137ccb5167e14fc575423787b60f5428f86b4846b2cbc506410985ea17ac17c40938212024c05a423180120f5424f8d4083d7004403441d9942e215a0e4c0c504b505d619782e882d304840b4412f85922992092caf305f1046e1cf8d6882330b0c08d40d195a22b0c3f040a7957a35ec45c83a9014e0494507847308c218d4068819b1bb610b444d837d0c16233a053cabd075235ec45c81751af209ec507847308c204640cd80a700e601a412c82eb0161029e189833903120fe44da85d3014e0d82092cabd075235ec45c8d7901a32bb455e80d10c7e0fcc1fb82ef11da0c5c191839300e6152c4518125030e182c29640d1825e35ec45c8abd08ea283c23981190c6a07ec06883f100e606240e48009096e36fc78681a918ca029420641c9812a2674080840d035b182c30c418986862892068c1fb07f210cc06883b706360c14307854b1146182c29681d9030d05d609788b902ea00ac0b388a1031206b2059c07300d202ca0d6cae3121e23b20c4c473023226d40c483f901660c4c034418980e60ce4574417591722bb20b3c07d070d04be2308b351d9e2b8c1bc88ec823311cc5078461033225aa074c0e90e0a090c046c119082a21ac3c3823107e61c3c435808d10f20c74020807d0232105411b8786811b046420a878702ea39b401f81ad10f221ac1188b29107a1c3c01580e90e0a0234417812f1082012426e818903d607240158167004e1fac137855683d72ca40248841007e20f401581eb03fa2ca441e883f04722a6c3de814d0e66182447f41eb89ba07264f28b4c831321041c687870d9e14ac2918843107e23445018da5048207240f586290d36111c2248540825f046420a817510f221ac1188b2901d21c14097852b0a461acc11c86090f7904be046803f0e1e21e4015812f18ca2da44c98366825f21e443582310bce21e4387802b10d6046420a823102ea08d4097807305e504be01d803f025e3b6437289fd037e2d346338b770a260622179c86b046f08c41fb4235965200ac1d88313119a00ec0cc8ed90dca10a44fe85b70d65))))) (q (q (q (ReplayFast.packedGroup 6 0x22615d866b0b4215842a2809b000e34a41ea868b01122e2c00482cd0bc5022615d866b0b42158404d8d2907aa151400383db0706181c0de865d032a0dd452f405f813616842b0805f0a8a02fc00382b90cda260c47a81a7011224c204dc5611d4900ce1eb83628017002c0ef80071b75002e0058c7b0c12031400580230c2e31ec01985b109da16e4166809b109e05b43e380a1019a096c12c80bb0336010418c84f9027e08f43c840cd8016008c30b89c28143002c27680230c2e0282062c00b09da008c30b8c7b006616e416680c501be096a062c00b09da008c30b8c7b006616e416680c501be2242050c0a10f8d026e00584ed18f600cc2dc82cd01c222440e480e1001631ec01980cd09da16e416682590336150c04d40e1801631ec27680230c2e037e05083b4819b138400580230c2e31ec01985b10b1a05d2050c23b04721fd413a87ac8137002c63d803309da16e4166825b0176181c020800b0046185c63d80330b62215c04d817906220c2204dc00b0046185c2708c7b006616c42c682e88067002c011861700661fd463d860904761f1a032c06f113d00ce00580230c2e13b463d80330a8e01942a280bf11ea1eb430489968067002c011861718f600cc0058c7b0c12002c0118617109e13b430087c7013608e411f87ad0ee62bec010827502c20a94404409b8016008c30b80e080f319ac31140658016008c30b84ed18f604bc53287c705720332019c60502d9003633584d48017001c050809b0192003404381a30016153450d805f11660dfc1a1814705b5002e00380a10136003404381a3006610c4005854a8067001c050809b0192168c4a28065084e003404386130066046c08286011dbe00240ee8aae8067032406184670065019604d80070142003404380c90186019403c8033820600ca03cc09b00ca001c05080c90b46003404380c3084e180408d80330a9e14f421a8cf90782114c4e9889680671b4c37f804100123154557400b8066001c050809b0192168c2c6800d010e019457e89b70c2622440e1800b06e608b40a681630b75003606f8007001a109c04d8865085e0ca400587f7048e0b0c03c8e39038a3bda006c613000e028404d82070186019419489fd00261b1c0bb8381019201e401f819b19620f04176800d142a2c8c6858233185e08e464c411b909e184c19640df800e028404d80c900f232c42d18381086a019430981050016115c40e8411105a182c0e98dbc80f30e0400380a101360324061804100f210d46668bf902360e8c347886b0612168c0d64079800e028404d80c30082081c1c08013019210bc19483a1154e00340d08d0b0a9a0d7450a81d700f2184c1a7881b01be05240c38ad680f30e04020832907422a9c00681a10a9a0bb4003886500f2002c06f814a81370984003809b03b2184c1c0843d11e20284274807884c3001c04d81d90c260e0421e88f105da1bcc69e409b800e028404d81db04b6097c2ce819b0d12239c6518261001223f44354261820203f421f86c1113d026e003809b0c2609840058e3884c3001c13080a104ea2f6413f83790b4e1a3c2da409b84c2001c050826b0fea0924120823b0ee61eb43e382c701361b82135c261000e028413b8cb906f2234c1e585b48137001c0508261058e2f0c04d826a858f234c1d6837f028d098600380a108560de41bf85430a7a098412f8dbf06862f6400482c710e110ae21f8007014210ac4ca85b511ce0bb413081a10d7e03a2215c19b04be07142a541d9800e02841c088f1087a0f2c0ec8cb08797239c6518dee83b30f040cd8ddb038a09745c781e30019019600380a1018610c40ec8087040e0f2c51880648797001c05081d9010e10c406483cb001a078c78683a315fa29521e5c007014207640438207109e10c40618601077e1ba4185839f008226a46ed41d98862001c05080c9018621940d188d30a96168c1d18afd006621840208a55109e070c78f814d123233f40ec42078192030c1c0810319763c3402089d1001105de00380a10186021c19489fd00661b1c1c080c9069e206c1e5882b04ca317c73684170e463b7c570880915ae06843178159005615340bb820687970e0475f8407108a1ba4210831310110d3e003886507da106c6f58ebf069d0eee2d78008876b18243e343ab910e0e7c5bf87411a2e2f6464943938fee1cf453487f4824b049417e4385890e11320bfc0070045048e5db8022822f048c08b405982fe01621bec3c1076a13421bac54511160ddc38b804086e716e45cf435397fa35da068ca0f01a10bee227854b0a8e1b741dd82c48577181c074402385761fa411d87bb00460e32170caff191a1d3215dc2bb0f420b8411c862c85c3008c07442bf84ea087215dc023105e0aec145839280b7182c07440238046016c316422f83362832035c12902761394506854f126d008e1e5880f00461fa4120806a81a3179c170408f8bce13ea035c3850f41016e011823b0fd1008e011858d00d611fc02d883b05da023c33a8c790c89023e15f805b1076008c03583c108fe163404788850b861914068835318f5023e047806b004615740eb82fc811f023c3d08113045d016e011806b0b4a075c330866f011e1e84122805b05f901ae04787a100d620e433a8243048a1e143b3811306fa134a15fc023057e0aec2ea85d70cee) (q (ReplayFast.packedGroup 6 0xbc41eb815d0056044c05b895902b605ac64c852901c2062c0998bc482d700ac4ac811317e603fc214896c82b72b1401588710226059417883d7016e0d540dd804100fa054e2088a5880eb2b14438837100b20bc41eb815d07a200ac4ac811302a6002404a815b060601d40b7415b958a00ac438895905e20f44089837100b20f5c0ae8153001202540ad852302ae0d9424a831312d9056e562802b10e2256417883d102260dc402c83d702ba054c004809502de32640b5896c82a700ac028815b02a62fcc64c837f00d10bc608a837100b22b14015887112b2044c1bd8dfd05e20dd402881f502b6054c5f982fd0f8201a433a8be906ff0ce4070437580562564089837501fe15745f943758056044c05b837512f2135c0738675060605bc64c816b00b90c0e089802b0c16055c19d849517e50bc60158113016e256418187c10a46182c17881bb06ce0da45f98379077a03c421480e7073e09fc0ea437b822a21c40f685a518890c0e0158113016e0dcc0fd837917d214a44a8836703160da40208133060601ba1bcc675141a13621b9c18d05fa14a433a8be880b32b140158871022602dc4ac80fd17e6182c3e0837306f2238c1b3836106ea37f4294849f0aba2fa448c81f50cea34e402c4379958a21c41eb83d100121a8c0fa8dfd123201660c681850a52256c5f4867500b10dd6015897906ce0d8407383f10a5200444b24373958a00ac438811312b203f45f9860b0f820ce419e840700d2002448c86a303ea2de46fe818d02660d545f4867509ad0dc608a8ac510e20b2c50584b905b20aaa1b1c67304022df42bc892311da29ea1aec417151d084e109824301f50d3e1228764866f1b44431433183a609aa194c08704c107560e481d500810c86085858881ef19dc07b431581920774130430787aa076426a42ef83a624da176ccdd07b63502142c30716950376436855a80cb221c18d88870e460e7c1428e7901ba04e403242eb863613ca174c51d14c1088619083f30db61c5c110867f007e0a12173c0cf001e01c212fc25f03b6045a16dc051022e058a0efc281120e021410e41ad83be06b400441f18c7218dc0f888ec859b09ac5ce802285932bd4464887f04c106963f985db0fe103566a1848514bd00e606a81a50071035617582c90aee0352163c687058e181c38242c78c120b1a165c1150bde2b12163c607058e1e7c0f685a5158a04543378093082207ec434879c858f1e7c0f685a5022a30f404d83d1188907b6562866f058207d4049cb910229015e4388b43018a21c45638acf0f3209143af805707fe105c3f1852b005612e41ee8bf1077e0cdc5508d51066a0a8c63f887a80af015c3f188710c1e105c3f340578f3209143af8ac710e22b3c06281ed00ae2d0c015809300120b2c163832106690b2e1e883690a520b1e16386090fed0b1e3f787ed12421fca0f6c0c50f3209143af8ac7159e0cbc16382cb16d61a1c0f642cb959e1fbc16383210fda0c2c3cc82450ebe2b1c01580c5065e005c438860f0fce10045f087f30a9e15646be846b197e18fc3fb8cb50e7a1c7c3e542c790e2183c69541ed8fee23a445b406780ce07b2000c55300010b0e05e81ee829319a40a442b7807632ea152c42709750a16213847884ff109c23d400f884e003a067c427019d008e21e802284d710d401142618872008a043c0870045096e1bd8022845b117c011422b88c6008a061c0c3004503260648022840f118401141f188ca008a0efc4ad0045077624e802283b3126401141d7892e008a0eac45d0045074e22d80228393116401141bd88ae008a0d7c37f004506b62548022834f0dc401141a38702008a0cac379004505f61cd822a82f3078c0d741778cee2632069c03d01a50516338814482eb07145e5416d8482261a0b1c65309cd058633a889882b314a40be40278a46009a0a5c66d056d05261458962828f2bf44b3412f8cea0a12091c52916cd046e15a81f0820711cc48740e38ada2b52070c31516d5015e4388ac70f3209143af80c50c1e1f9c0ac802b159e182471c80e1046610443f28253116e015c2358b6f07e601f418984f51e0e2f0a070c2a103aa06341ae812281bf1f8c21087ea819b10dc01140c59e0a03a205dcc23004502862958529185d026e20b879a811310443ce406580d2019203cc1311de5018660284430fa9001e303800701d1017e1d58722800f017c2d0800700461824303808900c2002c04d80790c0a14e405d87cb0fda02843d940bb8c12181c044823b0f72104466a87b710e202be05e888280c319ac030409b8136022430287ef0136182430280ae8137017c304866b0112026c16580610176181c1ee84fd19aa220c05fc52b0c9d02ee30388750016001c011823b0f961fb4050c7e7042226ea04dc66b094a0f5426785a10112182433584a510a6341c5e783d518fe026c07184d68137168400385ab08f5022633580890cbe1a8c04d80a10176332c17740bb8112197c04d8a0b0c0e28ba050c3d5099d026e04d80890c0a1a8c1ea85a10cd6197c02f85310bfa0b9c26b409b81121a8c1ea866b0cbe08043a989fd0222135a044c66b0b42069c32e84c9095d017e2d080070ac2026c2a282bb0cd602244c1805f034e19741dc84a7184a1a2c19886f680bf168415d866b0112017c2b08545037a178c32f86631c9d) (ReplayFast.packedGroup 6 0x3411c8ac5058e1ebc154879707da04540088871004a05740b28093022604340b587a2804b00ac1008583004e00940868279054d05764388ac5022a048c015800d04720b1c3d789c1023a27743d189510db2161a0acc00d04720b1c4e087af02b21af408e4093805628dc04980b70012017407282a682b30b1c3d785731891024e04a8a36802300340088092823307ec0e28cb2812704640f08119022a21c4049815d1589024e049811d001a08e408a81191bfa2b14438801d15ee1eb44e080010f4e14742108a8f0056048c0ac82e5008104666fe8093001a2b144388115047204743d186d90f5a04640b68af71382094c0008a8f0f4e182c0bbc4170f3d05b601d8bb0823321c4562800d04721e8c08a811314b204644e08af70166053e015852907a2299c55f8a5a82332964006823910e21e8c36c81151bfa024c08e8537187e306408c804119060f3c4bc4119822a2b1443881230167107454740a9851e29ea052c1af04d5024e0068ac50a4e15cc2c185750022024c56288710402003408a823902ee1e8a049c00b158a149c438820100aa003408a82390126182c01281e0812721c40868dfd001a1e7c48d894b05421e5c65c82f4802308e4163400d90e22b1408a800d01261f14100852700221f240bf866d023202942a785730aea020c1608009015205dc3de40a988861f1a052c66d04022f9c53b83ba802300445478421014a1f1c562800d01261f1443882010f2a04543de816d0cee220407b82a1197229a42c689830a9e053a052c643158a003404987c50a4e21c410080110f2a045416f8b450ae60d8c53b80a50f7a05b408980a91101029625e8970812700445478e7f00222a3c04987c9082e181c0b24093812602943e38a690b2602cc3e040a590e2024c006801b05e1024e006887101261b640dd409380222a3c73f800b0542172404980a4846b07540fac1af03d7076413540a5822a21c4089800d00222a3c562841d10ea1edc30382511bfa00fc0d48cb9038a0ba44864093822a21c408987c70542004454785c9001a1e54562847f082e10740b287b70c0e37f4128803f035232e40e281b70f620ba43e0800113822cc403ac4d107c20ebc1be854880b309dc13c8694801b004408a8871001a024c02c81bb022601d415082f90cea029464c4075822a21c40dd8113001a004456281eb0cea32cc0fd81f5141a01d20f5c0591bfa002c324809300b232646fe81eb092607b6305816483d7024c08e80591bfa002c3ca8011151e39ec3e382710d762b140b8887105be191c2cb890b00861a642d6855900ce17441e3854104e618aa0ddc0111cfe2a3a02cc011151e39fc02c87c7001a00445478bff083a296202cc093023a003473d8011151e04543ca88710c4e10843de81130cde0be415c805904d21ec2049c011151e04540068871158a08044408e7e801b1e5408a887104c606ec04987c503d61ef40b68113001a37f4054800b0f8e2e34089893908fe24fa054c67711da0a3c13d8923115a0f6c73b8cc30e4e08d2006c11510e2044c0f685a50d460f54054800c812700445478e7f037600442e4852d151e21c419588ed051a09ec45686050f6237f414e8093082e0592049c8710cea04540898011158a0de446184d3079e002423f81f51272024a195c26300b239ea0ddc2631cf606ec08e805900222a3c43888ed065622b473f432b80222a3c08a8871083a10843db87bd07e6044c33a8d38853b189430f849a83770044547811510e22b140dd836311da0f6c73f41bb958a21c41008795022a002c0f587bd02da044c33b898905421a8c6fe81bb1d8a19220f5c01103c3108454741bb82c22bf43e38b5f0bed02ce00880a58c1621d203ac8750aba134a02cc00b14521f1a008c11500b2004402d87c080230044059811500b21ef403a8ac510e2029473d852918d204ca052c4fd0f7a138464c88ed0836040c3db4011822a01643de813303760c2c0528115158a078430587c100b21ef4059811d10e20044086807502d6326401580a7020627041f189ab139106ee0598075022a078430580590f7a21c4008810d02d606ec64c40a5822a2b140f080590f7a0044015833d03d60d841d9840d014a0fe409941eb816601d408a81e10c1601643de8871002204340b58c99061606ee0dd80a70de106ee08a805902661ef20b5c115158a00ac43881230a520564020836907362ca40994011822a016407480b300ea06ec14e8c9902d60454562802b10e228dc05b801100ba0fcc50781a905420caa02ec05d03d50cae059811d00ea37f408a8871014e0bc635e89c080230454562802b016e21c451b80b300ea06ec14e8c991cf61f040b582f10022029c1f887c3068d0046008832a85e30c74188805d00d10a760b58115158a00ac438852902b20a9c0f08a370762344a0f0c11500b203a20ddc11500b2016a0b5c11500b21ef4562887102bb059c09940b390e22b1408a80590a560aac0158201031e0484059415b855614ac10081e1004a16a401340b38f7a00ac074841b0f6e2174059407580ea0452099c41b14b101d615d8059958a00ac438811306e20bc405b805907ae057403a87c90cde024c17c81fb01ca32e414e407585e20f441b88059158a00ac43889590226190c03a81330c1602543e0800903ea0dca099c64300ea0dc4562887100b2))) (q (ReplayFast.packedGroup 6 0x9e089802680bb003411c82c70f5e0aa402e802504c604544388ac50402220400d800d04720b1c3d78011001601dc324405d8036182c08a800d047201743d188710226084456282c70f5e0aa400d879f082e2a3c0158a3317e6022c07f8229029a10a202ec11d001a08e400887ad058e1ebc35b8c07070a26fa008c0a1001a08e44388ac5022a0044012826300b9013633a8cb30c8207ec506401b804a098c562800d04720b1c008811510e2013400d8c2f00d2017652c841b083a10443d18a8f02ca044c33a8a3314ce1904073805c80d3003411c82c7009a006c0508c2e80372b140068239022a21c403a808d008202c4006823900362b140268092803701a44e08075011a01040068239004a098c438801b167e1e8c23a813280d301d40468041158a003411c82c70f5e013408e87a700220454438800100d21eb40508a8f14b20e1c20d80e70bca1e8a046cac5001a08e416387af009a04743d38115011a270400080690f5a02845478a59005614a420d89510f45023603a800d047200941318871011a006c59f87a3141e04ca046cac5001a08e4026808d0127296420d841d0f462a3c2948092811b003411c8ac500ea094c1918a8f07e6108463f87a280eb2b140068239058e1ebc0268b21004a098c008811510e207ec091813d151e071c03489c1033630d2034c00d04720b1c3d7804d023a1e9c00087ad083a028452c404d958a003411c802504c60454438820111021e8c0998ac5004a098c08a8871040222040344025801a08e416387af004a01d4026808d00d22c82046c05b009b2b140068239058e21c400880750b1a0234623811d004a2c7c45c800b0f5a01345148e7a811b003411c8ac5011a14ac54784210f46009408a8075158a003411c82c70f5e02342908c5110e208042c6811311020b5437d86c2811b013473d8075004a003411c8ac5058e1ebc438811d163e2c842918a8f01a622e40058a290f59013603a8ac5001a08e416387af009a149c28e8b20809b009403a800d04722b1416387af002204541758a0100e602345908d0d05d20132046c02500222b1403a858d10e208042fb867700d101d60128ac5001a08e41638171014203ac03a87a3011a1084547860b04a630ba03ac0eb023a00940508ac5001a08e416387ad022a21c408980f900ea2a3c0158a33165239ec61785590c16172c5f983c501e101d60068239004a02843d682c70f5e03e4075811d00160d3448b807481f30b1c62987ae80eb04544388113002213441e285cb0ab2316c73d8251164e0fdc01f8073033201d2075c0250142003411c82c70f5e1eb4438806914d60b2a034cac510e208040068239022a05c43d1808d08422a3c29582ab10ba2aac090806900e62d5a050c87111ee0282059c15b0961028600682390022045443880a1151e10843d181130cea11ac053c3f31a721792050cac5022a05c443880a1011a19d414c40a1822a003411c82c70f5e0044438860b014e040c3d389c11b3a11ac10384830f450096562800d0472004408a887114b200943d6841d151e106c20887a302ca044c5198a6700ba039c01e85e4804b003411c8a5915ca009452c800d0472189c56282c7083a2a3c30580a0804b003411c80b30f46189c0128093822a21c4562800d0472296420e8a8f15ca044c5338a33058e182c02e8093029e30ba059c00d04720b1c3d7861319162962012ca59001a08e45778a5906e202ca008c115001a2b14438854f004a08040548239058e1ebc3d680110f46337c4404011958a21c408a80250022080407581e0815308044918673015103ae015852b0682070c0c740e1822603e42c04025802200344388ac504720b1c01280e1185e182c074860b0056044c5198bf30e0e03fc0758afd035226da075c52309a6134423e83d70352162a070c011001a08e4562811d10e203844e080eb0f46044c07cc675023216141ce837881d7003411c82c70f5e004473d84bd0d7a267c11385110c16285c3d340e1804a2b14006823910e222840b38a59000a2bba037c0c30b3a03ac03781a3004500960068239151e0094069c4210f4500960128ac510e2044c33a8119141a19d41bc80d3073a0102012c00d047200441638a8f185e105c0f64011801a2b1443881150472004457b856d004a02c603e8167009b2a3c2108ced0f4500960068239058e1ebc01280110ac22c8457b8a59158a21c408a810d0166009e0158a67146e0bcc5e2833b01c100460128ac5001a08e416387af022a00442a78871163e31442b985830f5a013452c8027059605743cb82a9181a01de3058510804f04340138527058e1ebc150834300ee145c305850b068a1e7c5db82650162039c166407781fa03e408080b101ce3074130404d8b0601f408680b10df61c5c08484f101fa24640264025958a009452c807704a62a3a03bc02514b2003411c811500ee05642c14077869a2b14006823902d627040128a59022a00442a78871023a01dc089816d0afe15f41f0837882db044c16387af0f5a30fc00087a70a3a1a540fd81c5033a329c17a81570636246407e8073016105ae0128a59001a08e408a8ac510e22bdc0b38a8f02b310840b687a2804b003411c8ac5022a004443883ed004a2bdc086841d151e14a40498ae4804b0564562841d151e14a4012415d8b06043413c8108804b) (q (ReplayFast.packedGroup 6 0xce035860f00d601f4306805700221a7c133803308a20d3a03ec46b000619d408980e1014d01ae006806b000619d403e8ab880d70034001828b018601aa03ec1130aa901d60018a5f145e0384026406b86da000a02bc59b00050046001867508d624cc45c81f10db22d940e28add11da0b342de400380ae004400189988023181c00840578c12004201bc071043d0076306800c802300440018c2b003a106c5868e00803b2c3445340118022007401b84111286047459c4037928601f2019c79f0cca245200ec01112860032008c0110c1e00ca008c075002200cc00e80570c1a00dc71c811d1642083201bc60d0ad22f3407a82e1007a11bc1eb831f0db60e945d08377178608cc0bc803680af183402b8e39023a05ec106405780062f346de8caf066a091c3fc401d802201d400e856900ae0394563401d8022000c2658281097e087410d80f500f6097c09c82db03a2033c00e40578ad214a450e826e8067004403a800d179a220a008c075006601ac00887f70c1e015c66a88831156182c450873d01e2024a008c06b0c1e08ec019806b01ce01d43e48011017202ac30588a10f82024c2c980f18c3a0d5c14089370187030c10d40e780d6183c1c4406b800601ac2b740c382762832055ccd5115602e2035c06b000602ac6958003140e104445740ab800634ac0558cc90006104422a40ab815608ec30687b881571044001823b15bd01ae0018d2b00d601f420882410f3d01f6001807c80d700cc03580e5000622841408249043a01ec07882a103bd01ae14081d305de2b8c2b880c30156076c52281d9001100ce001803300d6039c07f87f681cf12cc0738b070211039e25980e701f21644084c60f06ad039e3ee89ef0c1605ea035c0030ade00cc03580031a56039c0bd89ef1d8d039e0bd8003115d01ae019800301ce03e42c884b30c1a0d5a019c06b0fee00cc07fc23b0eed01ae019806b01d7183c006406b806601ac0d2860f04761f0a035c0330c1605ec035800301d603e640b85c507e903ae35e861b05422f8c30781910a763722035c7f3006608ec5a840338066000c26540338066000c035893705de28342b7800302f634ac1408915048e086c09d878280d70a042098033000634ac356828101d603e44118247043601ac3c140f982f603e41508be30322104440b88130c36232a07cc4111d2503ae2a78281109a2ee442a4033806624dc1778a0d000615bc14080eb01f20a845f18737043503e630e80e712060e2a075c2811ded00ce001856f000634ac03a800301ce00cc1c58411048e1e02019c2810c1a3354291821d0056086c690825f038601c42df833b062200ca073c60d071103961408937045e0bea049c1d30126065434940d781860102068c1dd001103163078a5e8157074c1988195034632d4020832901861672049c1d7066101f608e879c80eb01d403e841d0fc608ec30787b480fb000c3f2823b0eb501d60018a5e803b007417740038126000c062407389b618944fd403b8c120032001c0f90c120514001400f82ee1e6a001c0f90c1e024c07c8003001e11ac1f9831316de38e401d807d00e613d403a860d15c622840cc88c7060a049a03ac00308d603e4049800f01ce38e201dc09301f215ec01d860d0242122c06b403b8af62dbc0498b4701f211ac130860d0b65003e23583f306260c745b788eb196a18fc01d80eb00fa01cc30680d100ea048c00781c3037e0f440ec826b09a20a140558367177614ba01dc3f3063a00ec5a380d08007000c07c846b1a862c9c5b782d707e601cc03e84eb09de32f434a8127036e18fa00ec0c30039000e6a1846b01262dbc1f9807d0616000c07288a115c60a540db811481cb358c011c41710b5000e2358d4307e62d6c5b780f90126000c011860d01fe0ea448080e481ff36640bd8119122a1a12011c46b1a860fcc00180f916b6024c084802308fe07640918cb50c660c5c30680ff1b3235dc46282410c41048e31f81b9058904861a7879e823b090402b41198f3e1ebc3d489a70f5503ae460890f075232da073c0e701d504565ad854a82132d7413540ff832a0fdc072cbdd00e5034665a807516ea18fa01dcb4700760394141874f01a100ee571859d0076034207cc093001903c63b28bb70ee903ae07583f6801f065c4ef8163001d03ae16682c907e5039e07387f10fce269c3f940e781ce209c4148c030fa1039e2458bb7169e370c4d387dc81bf096c0f540d388660102058c76104921f8a049c09301a603d40588473121e11cc01783f30866028c19181550262093c0c2860d0a5a17c466840d3816211cc39140b195fe2dfc10e821b0102010409d80f48127335444185150586037c66a88830a2a0b0c04940a1890208ec255409384763ad2046c3fd0d5e2e4203bc603042a139203ac5850082283c1fb80e50c7d01a60c281870a5600ba02eccc70095013633a804d115a219c1eb88ec804f06a4128401b8226006c1a1802504ee06a2012c11303aa00940ca8cb900de0102012cf0d00120774135401b835e0adc11a400d803607b41ae800d047201743cb8ac500360094131811510e200ac291860b0f3e01d43d181131466009c0348bf31a8a097434e818b02ae0c0c61883650626054a03ac01b001a08e4305870280d300ac305870717e5017602e8a59001a08e400d860b15c9) (ReplayFast.packedGroup 6 0x10c34c806706a20242033c1b100ce173a02bc64304860034112803901d6020a00dc24504260034008803902fe022c02b87750c1e021c00d80c11b31021e0bf8057002200340458213048a1dd4307882d0566011401c800b065a156420b880b02ce021c19b85cd03ce244465c8bac810f06f403981f51222067202bc00d01160914109804500220004180860f00ae02341598417082218f40de825300b22c9c4028cff1122021a046c34f0036209a02bc0390022183c0bf800b0ed6057c42581bd022601cc08d841700ae2444400408b82fe084c022800d011a1f84307882d0822105c40e808b1dda0cb2046c17f048601140068225002200e4000859301d6020c053812f09261244200850509fe29a40e6808c814f084c0068039069e209c08980c10ff61074091880d08fe06f405384d103ea06541f040838b26257c0af81230196020c09384010123141427f808d823e0542045c253101501f670680c104cd01ce18a81f5001101be2d288688037044c00d856d15ee075413c806e808b00e43d58213001a182401c8011001a1eac122877100fa002c0758829082e201c0b3811314ce0f34519802b10aa2134431804500e621f4036c3eb0916022c2018177065e2f1400b80cf09c5011601c886300221eac12287710226003403e800b01d620a420b880714ce01b40b383cd005608e402282b3011a11fc0488cb90352015a046c00d056600e43d582450ee2004403e800b01d620a420b8807079a02260de8139024607d42c68cd90011011601c8863100e215442684db00161eac008818b02b6083c1998045010602240958216811306f40b88855039e05441978d83002e07d432680408107124c156894e80fb0304328405781ae138a01cc01d001a182401c80eb00ae1e7c20c87588073015c075879f002200e4563807d029e026a03ec039158e015c075879f002200340058023017e14ac151846d033100e602b80eb0f3e004403e80890072026a03ec0570f4a002c008810901d61e7c00684170f360ff403e8441183d01f633b807c80af00440758245042604740b9876d0eea0914109811d02e61d9433b8201001a06b404680f700ae16644a0874b0ec20a8404183e6835b0914109811d02e61d9433b800b035a350c23f848b037a2e120d6cd4304ae048a0b9c677040200342f78a830226147c1ea817309b22bf46db414f8a4a0f7405f84b900560efc4a88d510082043c0a741a581c2068e20b80e4817f0f7405f408d8cee149c10080470119067665c804103260b12046c561011906661ee852b005602fc1518abf10f5065e15982588323123c4a74005800a2fea03bc00500ed000e0018dec80cb000c032418f800609fa0c5c0030fad061e001898e830b00144dd417980060e4a0bbc00506a5019e0028066812f000c04b41758006324a0b6c003116905ae001871082cb000c45b416380061b7a0b0c0030785057e001826c82bb00141ab415b80061b2a041c00301050566001830c82af00141044153800632620a4c003185d036600180d8828b000c359413d8006057a09cc0051aed04de0018dee8267000c6cb412f800a24aa096c0050395049e0028594824b00145094123800a1912090c0030cf504660018678822b000c3e3410d80061fd2084c0030f59040e001877281ff000c40d40fb8006218207cc00310ad03c6001884481cf000c43240e580062022070c00310550326001829a8187000c42740b9800a18a2059c0050c5502ae0018790814f06f413540a587ce332c25a8ee90b45023633b85a30bea17dc1ea803a80fb282c1fe808d18fe147c2b381ff113901ae290854f0092167c623403b83f20022005c03b0006002c00e800d0c1e0b4a005c00b00d501362c6854480170294005879d00fa0132005c00b0c96002c053817f088a00140038136814f002c00182c71afa052c109400b801602960758a5e801f000c6f5400b8016003c03ec11d0426282c25c82ab05b217ba007c00b1602003c00283dd13b201f433b83e7040212d42c68a690c8a0a8423f82f7028e2932007c00306d5002e0758ae4800b002c001c0a70006250c0024003800a029c00180ab02260294006821302c20ff40188b6d001d02ae052807c814f029c001838d002202a603a8810814b000c00280a5014e02a40978a5e8153029407440a7800a23dc00140a58006001447b80a50006001433980a70152143c30780b2814f2044052c003000a029c47b80a4814f000c08980a902c22b642f2405780ae1ea2052c005000604bc149404782160af417e400580060014052814911be011c0ba8040808f000c00280a51412011a052c03b0009024e086807b016d01d6010850e80d72c340064011871a0032002c011000a0e3202bc2450edd01363b182450f3900460018011001a0084002850f129a000a019c1ad0065004655c800500222042019c0a504c203240044011800a294c00680030206013a002c0030db2000c00280110066207420f8775083a202c0268793082220b400183b70f5e2144431812d10bd0136001804d000a0382019c003002211ac45c83f306163822008c0030db2000c002806b002200cc30780030cea28bc089855512ee384c2088e468067183c03a401180d6000c33a846b002200cc02b81130c1e23e426c83b30a3e0a94028812480af015c03ec6d501f5)))) (q (q (ReplayFast.packedGroup 6 0x28b4508858902023762050c23f0f69027e027800a8137021c0744097815608f408a408f822a08fc08140878c16005a00fc60d002f005c00f805f80be021c4cc800b015e3352043cdcd0142049202fc05f11063354037802999aa220c014895d0476031a014c00b097214ac014405f80be03ba034c10d0476045202fccd5003a220a00fc017071a007c07a860f00e6080a00fc00b071a005c00f810d0492040c02bc0bd07be031200fc01f0c1e28bc005860f003e0e341ef8a5e803f0e34005860f017e014400f844107ca086a026c00b017a023c34081550262013427a4051801602f46a180bf011e13d400f8155009b07f4034402d821a091c055401d80be002a00bc017003a040c016842501c900b6005801701f20074081824b015634640618201005a0f9c25a854f0b1a136c07b402d802e061c00ec017003a03940168115047a02ac06d842101e100b600b801d0c1e069200ec00b003a0f4c1db800e803b04dc35c800a802f002c060801d00a2005c55c802101cd005e00e804d1a860144026802d003a0304517800b046e005c63f8469050e1ad46cd821d0a3e04d41f883970095005e0058677170a009c0098aa1002e33746d6821c809b002c060801d07a6297c0058087003a03041e980510ade0ff42208057022619dc68e847f13d6153c04b809b072a013460b409b80160f4c66e86b5031e147c03d872f0e6e088a043c00b00a2030433b809f157236e401081130062021c0708880810f002c0fc81ff010e075404d840f1bb1027e00e80c1013e350c060809f003a28bc00581bd004e0fcc1fb831d1b59027e00582370cee044c439808709aa07240ea8cdd03fe2202043c1d901a1014600e80c1013e021c0758d43145e080433b83dd096a14ac052810914220e3c26780510b8d021e00e80c101f603f40438a2e82371db411f87c08213002c66e8a2b0bb239dc0f183e881fb03ec00e8d42810f021c00540fb8016027c00e80c10cee0f4c2f7841505420a2466e81c907b6376423f81dd05ba330c4fe8c0d10b21f843e48359111a217a04fc01d018203ac04f40f78a0205344e98068813f027c51740eb8016030400e801901cf0f4c52f409f813e002a00ec00b018219dc00e860f157236e40108113006202d404a823103f20bfc070c2fd19ba0a840be8ad881bb0a443c9401d8182183c06d85f9003a28f46808677096a0f9c2c6812314d211fc15081471709007600580db040219dc340801f003a01a473b891902160b5402740db8016044c2f7841501b6040416e8cdd07b61d1456c40db80160bb420a40d78eba08fc3d840c1818203a2069c7bd047e1da2066c00b009e1c8c1cf88868183002c30780c11572032e0108caa8183002c05480c1074e294a060c00b004214ac2fc804f07b20c741af83f307f211044ba805c8123024405c40bf80161a0407440bb802a002a05bc09d0aa637a2056c00b0a32326a053c1bd0e45026e00586771102044c0fc81ff060e0be400480fd03ba02b46ec807b0301026634f855903d1015601f804e80a3015402882a4812305842228098811b110405c408b84c602ca044c4b506421762043c5c107cd018603084430fd5020e391800a80fb002c03f8113016e02f401840779112002a036c06d001501ce005807f0e822dfc0e08cec80df02f4005406d8c120082033c00b0cda0aec1e9814b0d02350c017801f003a12840798e9d0435014e5e6800a808b072401e8045032a014c57b8f0a80a7014c0ec83ef01990166005868d09f204fc299403b801619dc11b8abb0b060b3c19184690db60fec1d2804b06de13e428f821905f20bdc085803a80af002c29280dc808f0c8c11683f2808b00fc57b819518e9010e10d800a8073002c59483a3044100ae242800a804f023c005402580162054261841f00421db2011c00b046e19dc023854f0092168c2fd401f801604ec0988c7f01a50076005820107a628ac4a9890907b611a4051842d021625546db8a1500d1006e116890e8017007400586870036002c595401b8072002c00d814901d62b1c3cf82530045006e005811c8023075c05d400b803a002a006c2ad0321002e00d810900160914081400b80360424109801b002203ac005800d01c203040d1400b803603ac07080110226002c006801f0cde196c69a81fb00dd007e07c80c3007203ec073812f0802248200dc00d0036007c3048858803f006c008800d0f4e084c307807d0036004400687a7042609143b6860f104a011401c800b1092009c00f8025082e200a012c60f104a044c01c8a330056299c0b383cd00d9007e159860f0226089416f81bd003e01cc0fa870b02361314012401f837a0c541268559104a05ec2e681270112055c0968493003d009e022801b10921e9c77687d88037004400d82c7007203ac3cf8b1301b60b1c01c8149013606f4594401b808a00340088213048a006c013860f0c1220b41f5804300ce2142021c4db0ab201da013c00d00860acc1228213002203ac02b8059022603040138a5e80b31d9420b876104a628ba013c059004d015e022801b01d6164c01c891502b1010e1228213001a0044021860f00ae1824033c775105a030420b880a80af011400680430c121f8477688508087006c1218213008a0034112801105be164c02b860f02461144246848f069e1f4406080cb0ff6) (q (ReplayFast.packedGroup 6 0x35400540a38e76002a050c4330015027615f800a81370d6c00540978692002a04acb9b0015024e61c800a812323d4005407180e2002a047c68d0015018e031800a81130a7c005408784aa002a041c2970015020657c800a80ff087c005407d8cb2002a03dcbd9001501e64b7800a80eb2f6c005406d9576002a035ca1f0015019e49e800a80c3251c00540578102002a02ac07f0015013e10e800a807b09f4005403784ea002a018c13f001500a6005807f110e094419186548043000c02540138026000c0108882804b029c00540218042004c0398024804f000c101402580062292010c00300260e3444140198006220a009c0130032002c05e80030051007e0eb826a8033002c02b80138026143c00bc0030039004e00580130006009a009c00b00060cfc58640038016003413a801718720ac439d821d007a01c4001817f035623d415c80cf1736041c0d982f48007002c0068275002e1cec57d801301fe00dc00140138016003413a80170e76004c00c8205004200c4089804f15f6297c05a801f016e0014012401f8016025413a873b006230e401e801f15ee199c29940198016004c00c404f8016003413a8017043a0ac40388c39009e044c0e4831501be0d0c00481411735013e0058019801a09d400b873b003100de1028096802f00340098017006e002c13a817f11ea0ae45cd87370366088c17a807b020e0b9a01bc00b002e003457d804f040a00da027c00b0026005c006801995f6046403a800b04ea0acc17b81b3032d005e005800d15f6006413a80170572143c337830e802f002c0068afb0c7a00640098a5f083a182c0434013802e013c0188012809f002c00680170042183c10280e8802f002c0068275082a2bec00c850e8027002c0068afb04ea143c52f81130cee25644378095046100360068017080a005c02a800b00262f341a4804e8027005c0098055801a18244414013802e00340bf801300d201841c488d90ab202440058013002e01a4030838911b2156405e805480c3004c00b8069001a001c024805500c200a6014899880c3002c009801700d2012402a807f19da0fdc68a844113c1015600b8069001a01840bf402783de03ba00bc017004e1e340064027802e003402a860900da009a02ac00b001a1824010807d0016005c00686090195005e0068013002e01540478a3d00ce002c0bf81f30e75019e006817f002601540478017147a11146e980670bc2156405c4067801a019c02a80131ba6023c00b8a3d000e18140a5804902362814050876080cf015400b881080ab002c00c8017009f192c00640178016003400b834904a6181c6a14017801a1814009804f019a046c06b85e11ba6015400b8d1a80ab002c00680670cde128434080550815019e009808f001a05fc68780d2809f019c0064017801a05fc11f8211030a1d92009c609001b0034009801704060034009804b8c1e220a022c7f3048e1e3a01fc02d02ca091c28340178016003400980f50e822dfc0ba80828027004c01f829300162f3400b403f801600340098cd5002e04fc12a8bcd0e7604f42818081005e012c07680c8802f00340098cd5002e183427b8165049205b2009c013001a00fc4cc860b001a00fc6e68325002e0e240bc823b0f82164c0ae403f8c1a002c009803f179a031201fc013002e036430780398822057a00ac41b0289004e00e800d801a0054517800d00261772006c00b002a004c00680378042009e012841d0efe08f43da40258a6a1e0200fc00b0226038c537809306962bdc3be400d801a0054007c60f001d003630680150c1e15bc00b801f004e00941c680150c1e3b8c2048001041601143a884110d92123400681b4804f0054307801703050096251800a803f00540098017004a03742f4801e804b002c00a80270042297c3058024804f1834012c00b002a004c00b80d90036057c30783b71b7210740b1401b8822036200ac00b15760094167803f0d2a004c00a802501d2002c55d82cf14a600e400d40258026005455c80dd002e183400fc16b1952092c2834015874e002a009c025002617a400580130032297c30580248027009400f806f0026182c6a14013801600dc00f806f011e005c2f08025002a374c2ac85f9001627ac059844104c6009c366801300b900de306802580d602240298037004a0a4a01bc0ff083a0392012c06b0112014c52f801f009e01ac0448053006e050c00b8025013a00046f44037801604fc089809b0ad613e41cc839f0632134401b855d033e01e204dc00b19ba1cea044c00b00d6013c00b805f01b2006420e808782c6202a035c04f003e005c037805f001604fc10f808100aa1a52027c00b0c1e01ac0278bcd14bd01ae005804f0e763374144801704a60162027c01f002e01ac0b6804f083e0362027c00b002e007c0358abb009e00fc23484f50a5a00bc127843280d7002c00c860f017a297a00fc0e90c16007a02fc153047e05b202cc3230146016200fc01f14a6002c5e6801f002e0514211816c803f002c1c6801f069202a200fc00b002e006408281450842058a00bc017003e017a00bc00b010e007c00b8ab90042039c04d40178016007c00b85210402026c33b80a5011e01ac01780f30bfa17fc2c481090746042c56c406b815a01ac0458088814b002c33b82010a4217bc20a8cdd07b6) (ReplayFast.packedGroup 5 0x140068ab9006e065c39b8042800b001c00289a1001a000c01b8091010a013a002c007000628bc0058007000628bc0088049001a001c31e80050022000c0078049000e183c05c800d0c7a00dc00184410896034c33b85d903ae007c18a8a47022209840048085034e0222008c00d000e18f40088005001a00540468032802b0ad40d0809480230034003863d0006153c20f801119521dd2008c81107ce0a4a003c007002a0042003c015000e000c00c801702da10640af40198006335200bc007001a02040748c7f00a10056006806d0102001c00180e9002713d46a140078c0e001a008c0030809001e0038003001f183c02f4007800e002e00182ae800f001c001800d00ce04a400586ad0c1e13946e9400b813e159400740078006001c2e48099000e1724001860f0c0e017a003c0490006002c00386070d3d002e001800b0d3e000c30785e0801701242a78003001a020c009800b19aa00541248765082e02c400880e8802b000c3af84190fcd004e001800f055d004663f804c80170124006854f000600dc100809f013a002c18b8377006a0c2430888b119fe008c4f886a6801f003400180370402026c04f809d0016183c4a4831706ee0c240b7818906720d0c017895314fe0632001c011001e000c034400f8022003c0088003002e00b2008c003003600840f28013004a0044002880c80270064001854f0036007400985590036000c46c4013802a000c009803900de0112012c01b004a1044008800303ed009600d8015004a000c701401b8c1a006600c8021004d0006412882d0002209a00cc019002a01bc00d8041005200aa00dc6090052006a015c17f0037005403780110026006a00cc019007a009e0088026803300ac00c403d803200a6008809700a6297a00cc03d0c1200a400c403d8052004c001803f1909006e00d815e80530054001806f005200e42ac88d88073004400981828053005403786090026206401c80118c1e000c44180290022022c05140298006183c441800d00260054008854f005200c4029809300fe13e418c8e4f00e22f7405b40118c1600f430780110042010605c8003088a380a01ec60700263214009860f02a6000c11d8bd08023182c00680030026005400880b900260054307817f02a6000c09081d7001a110400f831509a6133c0878391075e01ec020800903260f2411d8178802305fc2a781330022066c01e82fa804301cc00a401d80c6220a00ac05b01d2008400e801500a6143a00ec0150026025c02a807700ca0fdc299822b088202e42a7808e802b00743038013002a036200ec003003a012a005c05d00150196032800a814b))) (q (ReplayFast.packedGroup 3 0x2c00a4017800a000c00680f50062011c03a4015801a000c01b806b00ce2ae4159860f19fe065c00489af064e045a009c005000600340098ab901ea01e401d8583124e294a000c0011051004e018852700c20b442c1805700f90046006803700060b8c0274009801a005401b800300860acc67f8169135e08ca002c0050006040c004841f01fd002600280030206003c0068011001200140034011800a000c0c3400f84920432003c00302d5001600280030bd20014001800b000a000c3068cd5001e000c006808100da004c003400f8c160012005c60d1571002604d809f08d20282003c05b000b000c00280f50006) (q (ReplayFast.packedGroup 2 0x40c0078001000a00340358006800300040028003001203d466a80050c1e014c0524009800600340358011157100060028003000202ec005400180260014001800d000203d40188053010e01d402b80588003005c00980050006003403580dd1572183c004800102f6245200bc0050006003400b801580d6) (ReplayFast.packedGroup 0 0x10c1200640018005002a0032000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431406 : (runProg 6 (evenMask 217) (s2431406,get4 s2431406 0) p2431406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  intro h52 h58 h60 h64 h122 h123 h173
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R (R (R u60 (R (R (R Z3073 u52 52) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64) u188 188)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u92 := (R u28 Z1375 28)
  have u108 := (R u44 Z2223 44)
  have good : Claims4 f s2431406 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4106,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1207,(R u44 Z2175 44),(R u57 Z2923 57)⟩,⟨Z466,Z1514,Z2383,(R Z3316 u124 124)⟩,⟨(R u71 Z732 71),(R u1 Z1644 1),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3959⟩,⟨Z993,Z1895,Z2800,Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4124,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1320 u89 89) u122 122),(R u60 (R u44 Z2240 44) 60),(R u57 Z3122 57)⟩,⟨Z525,Z1534,Z2414,Z3670⟩,⟨(R u65 Z821 65),Z1733,Z2680,Z3981⟩,⟨Z1045,(R u70 Z1950 70),Z2834,Z4054⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4142,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u60 (R u28 Z1388 28) 60),Z2329,(R Z3210 u122 122)⟩,⟨Z613,Z1569,Z2464,Z3914⟩,⟨Z889,Z1780,Z2736,Z4000⟩,⟨(R u70 Z1100 70),(R u71 Z2004 71),Z2855,Z4071⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4163,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1480 u89 89) u125 125),Z2361,Z3257⟩,⟨(R u70 Z673 70),Z1615,Z2541,Z3942⟩,⟨Z937,(R Z1847 u108 108),Z2780,Z4020⟩,⟨(R u71 Z1155 71),Z2060,Z2895,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,(R u123 Z2215 123),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z473,Z1519,Z2392,Z3373⟩,⟨Z772,(R (R Z1687 u105 105) u113 113),Z2627,Z3965⟩,⟨Z1000,Z1905,Z2804,Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4128,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1348 u59 59) u155 155),Z2278,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z558,Z1547,Z2419,Z3823⟩,⟨Z845,Z1743,Z2689,Z3985⟩,⟨(R Z1055 u69 69),(R u7 Z1967 7),Z2838,Z4058⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4147,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u60 (R u28 Z1394 28) 60),Z2339,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z622,Z1573,Z2471,Z3919⟩,⟨Z896,Z1796,(R Z2750 u125 125),Z4004⟩,⟨(R u7 Z1116 7),Z2028,Z2859,Z4076⟩⟩,⟨⟨(R u65 Z405 65),Z1488,Z2366,Z3294⟩,⟨(R u70 Z679 70),Z1622,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3946⟩,⟨Z947,(R Z1851 u108 108),Z2784,Z4024⟩,⟨Z1181,(R u57 Z2070 57),Z2899,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1229 57),(R u60 (R u44 Z2226 44) 60),(R (R u123 Z3050 123) u124 124)⟩,⟨Z504,Z1525,Z2399,Z3385⟩,⟨Z781,Z1720,(R u123 Z2638 123),Z3970⟩,⟨Z1004,(R u70 Z1935 70),Z2808,Z4046⟩⟩,⟨⟨⟨Z190,Z4133,Z190,Z190⟩,(R u123 Z1368 123),Z2311,Z3198⟩,⟨(R (R Z576 u92 92) u108 108),Z1555,Z2424,Z3904⟩,⟨Z873,Z1754,(R Z2697 u124 124),Z3991⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),Z2843,Z4063⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4152,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1456,Z2346,(R u123 Z3243 123)⟩,⟨(R Z630 u69 69),Z1579,(R Z2483 u108 108),Z3924⟩,⟨Z919,(R u44 Z1804 44),Z2754,Z4012⟩,⟨(R u71 Z1139 71),Z2042,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4080⟩⟩,⟨⟨Z450,Z1499,Z2371,Z3304⟩,⟨(R u71 Z717 71),Z1629,Z2586,Z3950⟩,⟨Z951,Z1880,Z2788,Z4028⟩,⟨Z1191,Z2161,Z2903,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4119,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1312,(R u60 (R u44 Z2233 44) 60),(R u57 Z3112 57)⟩,⟨Z513,Z1530,Z2410,Z3545⟩,⟨Z789,Z1725,Z2674,Z3977⟩,⟨Z1037,(R u70 Z1944 70),Z2817,Z4050⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4138,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u60 (R u28 Z1379 28) 60),(R (R Z2325 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨Z580,Z1564,Z2433,Z3908⟩,⟨Z880,Z1774,(R Z2721 u181 181),Z3995⟩,⟨(R u70 Z1093 70),(R u71 Z1999 71),Z2847,Z4067⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4157,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1476 u89 89) u125 125),Z2357,Z3247⟩,⟨(R u70 Z664 70),Z1584,(R Z2487 u108 108),Z3932⟩,⟨Z929,Z1838,Z2764,Z4016⟩,⟨(R u71 Z1148 71),Z2049,Z2890,Z4084⟩⟩,⟨⟨Z457,Z1510,Z2379,(R Z3311 u124 124)⟩,⟨(R u71 Z726 71),(R Z1636 u92 92),(R (R Z2592 u113 113) u122 122),Z3955⟩,⟨Z981,Z1886,Z2793,Z4033⟩,⟨Z1198,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2908,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1210,(R (R Z2196 u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z468,Z1516,Z2385,Z3320⟩,⟨Z735,(R u65 Z1670 65),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3960⟩,⟨Z996,(R Z1900 u69 69),Z2801,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4125,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1321 u92 92) u122 122),(R u60 (R u44 Z2242 44) 60),(R u57 Z3123 57)⟩,⟨Z526,Z1535,Z2415,Z3689⟩,⟨(R u65 Z824 65),Z1736,Z2683,Z3982⟩,⟨Z1048,(R u70 Z1951 70),Z2835,Z4055⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4143,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u60 (R u28 Z1390 28) 60),Z2332,Z3211⟩,⟨Z616,Z1570,Z2465,Z3916⟩,⟨Z892,Z1783,Z2742,Z4001⟩,⟨(R u70 Z1102 70),Z2005,Z2856,Z4072⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4164,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1481,Z2362,(R Z3261 u125 125)⟩,⟨(R u70 Z674 70),Z1616,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3943⟩,⟨Z939,Z1848,Z2781,Z4021⟩,⟨(R u71 Z1156 71),Z2061,Z2896,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,(R u123 Z2216 123),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z474,Z1520,Z2394,Z3376⟩,⟨Z775,Z1693,(R u123 Z2628 123),Z3966⟩,⟨(R Z1001 u92 92),(R u6 Z1914 6),Z2805,Z4042⟩⟩,⟨⟨⟨Z187,Z4130,Z187,Z187⟩,Z1365,Z2280,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z564,Z1549,Z2420,Z3854⟩,⟨Z854,Z1744,Z2692,Z3986⟩,⟨(R Z1056 u69 69),(R u7 Z1976 7),Z2839,Z4059⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4148,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u60 (R u28 Z1395 28) 60),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z625,Z1575,Z2475,Z3920⟩,⟨Z897,Z1798,(R (R Z2751 u113 113) u125 125),Z4006⟩,⟨(R u7 Z1118 7),Z2033,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4077⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1490,Z2367,Z3298⟩,⟨Z682,Z1623,Z2579,Z3947⟩,⟨Z948,Z1852,Z2785,Z4025⟩,⟨Z1184,(R u57 Z2076 57),Z2900,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1269,(R u44 Z2228 44),(R u57 Z3106 57)⟩,⟨Z506,Z1526,Z2401,Z3386⟩,⟨Z784,Z1721,Z2639,Z3971⟩,⟨Z1032,(R u70 Z1938 70),Z2811,Z4047⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4134,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1369 u89 89) u92 92),Z2317,Z3199⟩,⟨(R (R Z577 u92 92) u108 108),Z1561,Z2425,Z3905⟩,⟨Z875,Z1763,(R Z2698 u124 124),Z3992⟩,⟨(R u70 Z1086 70),(R u71 Z1993 71),Z2844,Z4064⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4153,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1457,Z2348,(R u123 Z3244 123)⟩,⟨Z633,Z1581,(R Z2484 u108 108),Z3926⟩,⟨Z925,Z1828,Z2755,Z4013⟩,⟨(R u71 Z1142 71),Z2043,Z2887,Z4081⟩⟩,⟨⟨Z451,Z1500,Z2372,Z3305⟩,⟨(R u71 Z720 71),Z1633,(R (R Z2588 u113 113) u122 122),Z3952⟩,⟨(R u28 Z953 28),Z1881,Z2790,Z4030⟩,⟨Z1193,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2904,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4121,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u60 (R u44 Z2235 44) 60),(R u57 Z3116 57)⟩,⟨Z516,Z1531,Z2411,Z3546⟩,⟨Z790,Z1727,Z2676,Z3978⟩,⟨Z1039,(R u70 Z1946 70),Z2823,Z4051⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4139,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u60 (R u28 Z1382 28) 60),(R Z2326 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨Z609,Z1565,Z2434,Z3909⟩,⟨Z882,Z1775,(R Z2722 u181 181),Z3996⟩,⟨(R u70 Z1095 70),(R u71 Z2000 71),Z2849,Z4068⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1477 u89 89) u125 125),Z2358,(R u123 Z3254 123)⟩,⟨(R u70 Z667 70),Z1585,(R u57 Z2490 57),Z3936⟩,⟨Z931,Z1841,Z2767,Z4017⟩,⟨(R u71 Z1150 71),Z2051,Z2891,Z4085⟩⟩,⟨⟨Z459,Z1511,Z2380,(R Z3312 u124 124)⟩,⟨(R u71 Z727 71),Z1637,(R Z2593 u122 122),Z3956⟩,⟨Z984,Z1889,Z2794,Z4034⟩,⟨Z1200,(R (R Z2168 u105 105) u122 122),Z2909,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1212,(R u123 Z2213 123),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z469,Z1517,Z2388,Z3328⟩,⟨Z768,(R u65 Z1673 65),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3962⟩,⟨(R Z998 u92 92),(R Z1901 u69 69),Z2802,Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4126,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1322,(R u60 (R u44 Z2243 44) 60),(R u57 Z3124 57)⟩,⟨Z554,Z1538,Z2416,Z3746⟩,⟨(R u65 Z830 65),Z1741,Z2685,Z3983⟩,⟨(R Z1051 u69 69),Z1952,Z2836,Z4056⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4145,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u60 (R u28 Z1391 28) 60),Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z618,Z1571,Z2469,Z3917⟩,⟨Z894,Z1794,(R (R Z2747 u113 113) u125 125),Z4002⟩,⟨(R u70 Z1103 70),Z2011,Z2857,Z4073⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4167,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1482,Z2363,Z3292⟩,⟨(R u70 Z676 70),Z1617,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3944⟩,⟨Z942,(R Z1849 u108 108),Z2782,Z4022⟩,⟨Z1158,Z2063,Z2897,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4113,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1220 57),(R (R Z2218 u105 105) u108 108),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z501,Z1522,Z2396,Z3382⟩,⟨Z777,Z1707,(R u123 Z2629 123),Z3967⟩,⟨(R Z1002 u92 92),(R u6 Z1918 6),Z2806,Z4043⟩⟩,⟨⟨⟨Z188,Z4131,Z188,Z188⟩,(R u123 Z1366 123),Z2304,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z574 u92 92),Z1550,Z2421,Z3866⟩,⟨Z860,Z1745,(R Z2694 u124 124),Z3989⟩,⟨Z1057,(R u7 Z1978 7),Z2840,Z4061⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4149,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1428,Z2343,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z627 u69 69),Z1576,Z2476,Z3922⟩,⟨Z898,Z1799,(R (R Z2752 u113 113) u125 125),Z4007⟩,⟨(R u7 Z1127 7),Z2038,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4078⟩⟩,⟨⟨Z421,Z1491,Z2368,Z3299⟩,⟨(R u7 Z706 7),Z1627,Z2580,Z3948⟩,⟨Z949,(R Z1874 u5 5),Z2786,Z4026⟩,⟨Z1189,Z2117,Z2901,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z1271 28),(R u60 (R u44 Z2229 44) 60),(R u57 Z3110 57)⟩,⟨Z507,Z1528,Z2404,Z3390⟩,⟨Z786,Z1722,(R u123 Z2640 123),Z3972⟩,⟨Z1034,(R u70 Z1940 70),Z2814,Z4048⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4135,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u28 Z1376 28),(R (R Z2323 u105 105) u125 125),Z3200⟩,⟨(R (R Z578 u92 92) u108 108),Z1562,Z2430,Z3906⟩,⟨Z876,Z1768,(R Z2699 u124 124),Z3993⟩,⟨(R u70 Z1089 70),(R u71 Z1994 71),Z2845,Z4065⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4154,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1462,Z2351,Z3245⟩,⟨(R u6 Z653 6),Z1582,Z2485,Z3928⟩,⟨Z926,Z1831,Z2758,Z4014⟩,⟨(R u71 Z1144 71),Z2045,Z2888,Z4082⟩⟩,⟨⟨Z453,Z1508,Z2374,Z3306⟩,⟨(R u71 Z721 71),(R Z1634 u92 92),(R (R Z2589 u113 113) u122 122),Z3953⟩,⟨(R u28 Z956 28),Z1883,Z2791,Z4031⟩,⟨Z1194,(R (R Z2165 u105 105) u108 108),Z2906,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4122,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u60 (R u44 Z2237 44) 60),(R u57 Z3117 57)⟩,⟨Z521,Z1532,Z2412,Z3610⟩,⟨Z791,Z1730,Z2677,Z3979⟩,⟨Z1041,(R u70 Z1947 70),Z2824,Z4052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4140,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u60 (R u28 Z1384 28) 60),(R (R Z2327 u105 105) u125 125),(R Z3208 u125 125)⟩,⟨Z610,Z1566,Z2435,Z3910⟩,⟨Z884,Z1777,Z2729,Z3998⟩,⟨(R u70 Z1097 70),(R u71 Z2002 71),Z2853,Z4069⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4160,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1478 u125 125),Z2359,(R u123 Z3255 123)⟩,⟨(R u70 Z668 70),Z1586,(R u57 Z2493 57),Z3937⟩,⟨Z933,Z1844,Z2768,Z4018⟩,⟨(R u71 Z1152 71),Z2054,Z2892,Z4086⟩⟩,⟨⟨Z460,Z1512,Z2381,(R Z3313 u124 124)⟩,⟨(R u71 Z729 71),(R Z1638 u92 92),Z2594,Z3957⟩,⟨Z987,Z1890,Z2796,Z4035⟩,⟨Z1202,(R (R Z2169 u108 108) u122 122),Z2910,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1213,Z2214,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z472,Z1518,Z2390,Z3372⟩,⟨Z771,(R u65 Z1679 65),(R u123 Z2625 123),Z3964⟩,⟨(R Z999 u92 92),(R Z1902 u69 69),Z2803,Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4127,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1327 28),Z2276,Z3158⟩,⟨Z555,Z1541,Z2418,Z3757⟩,⟨(R (R Z840 u89 89) u113 113),Z1742,Z2686,Z3984⟩,⟨(R Z1053 u69 69),Z1958,Z2837,Z4057⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4146,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u60 (R u28 Z1393 28) 60),Z2337,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z619,Z1572,Z2470,Z3918⟩,⟨Z895,Z1795,(R (R Z2748 u113 113) u125 125),Z4003⟩,⟨Z1105,Z2023,Z2858,Z4075⟩⟩,⟨⟨(R u65 Z399 65),Z1485,Z2365,Z3293⟩,⟨(R u70 Z677 70),Z1621,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3945⟩,⟨Z945,(R Z1850 u108 108),Z2783,Z4023⟩,⟨Z1163,(R u57 Z2067 57),Z2898,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1223 57),(R u44 Z2225 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z503,Z1523,Z2398,Z3384⟩,⟨Z778,Z1710,Z2630,Z3968⟩,⟨(R Z1003 u92 92),(R u6 Z1920 6),Z2807,Z4044⟩⟩,⟨⟨⟨Z189,Z4132,Z189,Z189⟩,(R u123 Z1367 123),Z2306,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z575 u108 108),Z1552,Z2422,Z3902⟩,⟨Z872,Z1746,(R Z2695 u124 124),Z3990⟩,⟨(R u6 Z1065 6),(R u71 Z1988 71),Z2841,Z4062⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4151,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1451 u157 157),Z2345,(R u123 Z3242 123)⟩,⟨(R Z628 u69 69),Z1578,(R Z2482 u108 108),Z3923⟩,⟨Z907,Z1800,Z2753,Z4008⟩,⟨(R u7 Z1129 7),Z2039,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨Z448,Z1494,Z2369,Z3300⟩,⟨(R u71 Z714 71),Z1628,Z2583,Z3949⟩,⟨Z950,Z1879,Z2787,Z4027⟩,⟨Z1190,(R (R Z2142 u58 58) u170 170),Z2902,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4118,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1294 u58 58) u154 154),(R u60 (R u44 Z2231 44) 60),(R u57 Z3111 57)⟩,⟨Z510,Z1529,Z2409,Z3501⟩,⟨Z787,Z1724,(R Z2643 u113 113),Z3976⟩,⟨Z1035,(R u70 Z1941 70),Z2815,Z4049⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4136,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u28 Z1378 28),(R Z2324 u105 105),(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z579 u92 92) u108 108),Z1563,Z2432,Z3907⟩,⟨Z878,Z1773,Z2700,Z3994⟩,⟨(R u70 Z1091 70),(R u71 Z1997 71),Z2846,Z4066⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4156,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1468,Z2356,Z3246⟩,⟨(R u70 Z661 70),Z1583,(R Z2486 u108 108),Z3930⟩,⟨Z928,Z1837,Z2759,Z4015⟩,⟨(R u71 Z1146 71),Z2048,Z2889,Z4083⟩⟩,⟨⟨Z454,Z1509,Z2377,Z3310⟩,⟨(R u71 Z723 71),(R Z1635 u92 92),(R (R Z2591 u113 113) u122 122),Z3954⟩,⟨Z978,Z1884,Z2792,Z4032⟩,⟨Z1196,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2907,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4123,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u60 (R u44 Z2239 44) 60),(R u57 Z3118 57)⟩,⟨Z522,Z1533,Z2413,Z3651⟩,⟨(R u1 Z808 1),Z1731,Z2679,Z3980⟩,⟨Z1043,(R u70 Z1949 70),Z2833,Z4053⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4141,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u60 (R u28 Z1385 28) 60),(R (R Z2328 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z612,Z1567,Z2463,Z3912⟩,⟨Z886,Z1778,Z2730,Z3999⟩,⟨(R u70 Z1099 70),(R u71 Z2003 71),Z2854,Z4070⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4161,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1479 u89 89) u125 125),Z2360,(R u123 Z3256 123)⟩,⟨(R u70 Z670 70),Z1587,(R u57 Z2499 57),Z3938⟩,⟨Z935,(R Z1846 u108 108),Z2771,Z4019⟩,⟨(R u71 Z1153 71),Z2059,Z2893,Z4088⟩⟩,⟨⟨Z463,Z1513,Z2382,(R Z3315 u124 124)⟩,⟨(R u71 Z730 71),(R Z1639 u92 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3958⟩,⟨Z990,Z1892,Z2797,Z4036⟩,⟨Z1204,Z2170,Z2911,Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431406 ok2431406)
