import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 130857723322570) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 3408193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288703129) (lf 128655343566906) (lf 106115288703129) (lf 106115288703129)) (lf 14027448519)) (node (node (lf 1302673) (lf 111225898279995991999184976) (lf 1302673) (lf 1302673)) (node (lf 26940786663433) (lf 3457383) (lf 26940786663433) (lf 26940786663433)) (lf 9298023808193998979228) (lf 5973368855)) (node (node (lf 3691192343) (lf 8657969249) (lf 3691192343) (lf 3691192343)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 97322144410151951708749891) (lf 12839366271999406604316)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 92484965266054652776169490) (lf 15704342545) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035209) (lf 107598382910851810972958756))) (node (node (node (lf 172037) (lf 139104396091627) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 3490121) (lf 1351717) (lf 1351717)) (node (lf 34638576115739) (lf 125357748158536) (lf 34638576115739) (lf 34638576115739)) (lf 62128917192781)) (node (node (lf 1319057) (lf 141303419314353) (lf 1319057) (lf 1319057)) (node (lf 128105521160357) (lf 3441009) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 5973385241)) (node (node (lf 18143619768341) (lf 1157561459784024256) (lf 18143619768341) (lf 18143619768341)) (node (lf 91277957943850287122169894) (lf 12080021511) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 97926681115943859833552900) (lf 778271)) (node (node (lf 12684861595) (lf 3309861) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 7449894983))) (node (node (node (lf 1122313) (lf 9298240007368016167084) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 3473749) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 16644784218) (lf 1548349) (lf 1548349)) (lf 8855446076609906966672)) (node (node (lf 84672462880915) (lf 7852564565) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827831894059) (lf 3359103) (lf 58827831894059) (lf 58827831894059)) (lf 96716463925156082222497824) (lf 136904298930329)) (node (node (lf 119307817394325) (lf 3178761) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446959) (lf 15301640199) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 106390194929469984315408416)) (node (node (lf 10805829787) (lf 3457325) (lf 10805829787) (lf 10805829787)) (node (lf 11437233557518980268054) (lf 131952670539816) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1679437) (lf 62129454227529))) (node (node (node (lf 1286289) (lf 7449960495) (lf 1286289) (lf 1286289)) (node (lf 3154436131) (lf 3318163) (lf 3154436131) (lf 3154436131)) (node (lf 103916399665309) (lf 2064632) (lf 103916399665309) (lf 103916399665309)) (lf 51133264076869)) (node (node (lf 117110136283283) (lf 141304224653501) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703019) (lf 12080021509) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 12765561280206010400794)) (node (node (lf 50031738707987) (lf 3391763) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 12214255633) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 827491)) (node (node (lf 53328528777241) (lf 3408183) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953542169) (lf 105565330604086) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 1080992018976014504)))) (node (node (node (node (lf 1204357) (lf 130857655943338) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 3547567) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280857) (lf 109964048269376) (lf 136901614280857) (lf 136901614280857)) (lf 14966972619)) (node (node (lf 1433735) (lf 111225898279994892218925104) (lf 1433735) (lf 1433735)) (node (lf 57728185999397) (lf 3391851) (lf 57728185999397) (lf 57728185999397)) (lf 35738356244511) (lf 6376022087)) (node (node (lf 3691241495) (lf 141304224751857) (lf 3691241495) (lf 3691241495)) (node (lf 15906349229) (lf 16107044869) (lf 15906349229) (lf 15906349229)) (lf 111063963566275) (lf 6510338139)) (node (node (lf 1946378261) (lf 3440925) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 2031633) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 130307766132933))) (node (node (node (lf 1220741) (lf 130307900350669) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 3260747) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455803985946) (lf 16913072200) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553901350691461298487312)) (node (node (lf 1543675923) (lf 9445818464107210014896) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 3539313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 53332287332425)) (node (node (lf 18143619751945) (lf 3219847) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 123160269373598)) (node (node (lf 846764701413228692) (lf 3309863) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103366241058964) (lf 16644243480) (lf 103366241058964) (lf 103366241058964)) (lf 129206509478091) (lf 1612349146718289958))) (node (node (node (lf 79791760605864921497911300) (lf 9298240007367613317292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6641602578041397330052) (lf 3408215) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504365) (lf 131956428636256) (lf 33539064504365) (lf 33539064504365)) (lf 6107603027)) (node (node (lf 46732801122323) (lf 2031798) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816082665643) (lf 3473791) (lf 102816082665643) (lf 102816082665643)) (lf 96718788228421268019740704) (lf 1117012018828214424)) (node (node (lf 101715631349897) (lf 3178765) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446953) (lf 16107044871) (lf 62126769446953) (lf 62126769446953)) (lf 5302198343) (lf 141302345490641)) (node (node (lf 10671579287) (lf 3211569) (lf 10671579287) (lf 10671579287)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (lf 7315497035) (lf 136905372803301))) (node (node (node (lf 1417373) (lf 909359) (lf 1417373) (lf 1417373)) (node (lf 96218610196643) (lf 3473761) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 102762974726248130400632900)) (node (node (lf 117110136348821) (lf 140754468831420) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703013) (lf 12482723845) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 122060489179290)) (node (node (lf 10404369013426501148690) (lf 3178773) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8855301943827497320592) (lf 12885426193) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754491495030974873608) (lf 876643)) (node (node (lf 87046200935750735069642768) (lf 3522871) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11511056563710617518104) (lf 123157516910646) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 5436465227) (lf 61030211084363)))) (node (node (node (node (lf 1335431) (lf 62129722712109) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 3178821) (lf 6644097059) (lf 6644097059)) (node (lf 136901614182553) (lf 125357211287616) (lf 136901614182553) (lf 136901614182553)) (lf 16040845519)) (node (node (lf 1695919) (lf 132507192074449) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678582280) (lf 3539307) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4362592303) (lf 1540282755513466950)) (node (node (lf 100615985504407) (lf 141304224686273) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719399) (lf 2064389) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 6510338079)) (node (node (lf 4093911069) (lf 3522847) (lf 4093911069) (lf 4093911069)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663051) (lf 129757943210180))) (node (node (node (lf 73735) (lf 139104396091621) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 3490127) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105016045559963) (lf 128657088397396) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573321)) (node (node (lf 1812127763) (lf 9445818463007429755056) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 3473779) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 864796144299262110) (lf 123709622493385)) (node (node (lf 84628054252200188107210760) (lf 3326211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226791) (lf 13422362631) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 4228128799) (lf 3457321) (lf 4228128799) (lf 4228128799)) (node (lf 31339772796951) (lf 102265856147496) (lf 31339772796951) (lf 31339772796951)) (lf 120410416439491) (lf 1612349146315407398))) (node (node (node (lf 7379454313395251101828) (lf 62129856929839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113757855876) (lf 3539287) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11658630518499585654812) (lf 131956697071716) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 680003)) (node (node (lf 46732801187861) (lf 16712016089) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167038635) (lf 1089543) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744829) (lf 51133398278219)) (node (node (lf 7969822186296669536392) (lf 3293453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 91882494649641645356941328) (lf 2064391) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 581699) (lf 123709622460577)) (node (node (lf 14966579351) (lf 3277107) (lf 14966579351) (lf 14966579351)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 6241755205) (lf 136904835899561))) (node (node (node (lf 253969) (lf 131957436268718) (lf 253969) (lf 253969)) (node (lf 783718705347707014) (lf 3391845) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472861) (lf 102762974726246480931749908)) (node (node (lf 7822230220957683957892) (lf 7449862207) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315234853) (lf 13422362629) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 122060489179290)) (node (node (lf 102814874558611) (lf 3162391) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 14227767313) (lf 3959857203) (lf 3959857203)) (lf 128106595147973) (lf 7181459491)) (node (node (lf 123705863954585) (lf 3391803) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297269) (lf 16644489270) (lf 136901614297269) (lf 136901614297269)) (lf 5302214727) (lf 13355938164705535475786)))) (node (node (node (node (lf 1597603) (lf 62129722662957) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399019) (lf 16913006656) (lf 34638710399019) (lf 34638710399019)) (lf 62127843434569)) (node (node (lf 270353) (lf 141303419347153) (lf 270353) (lf 270353)) (node (lf 128105521160359) (lf 3342701) (lf 128105521160359) (lf 128105521160359)) (lf 4228341791) (lf 1540282755110715414)) (node (node (lf 819738705199775878) (lf 141303956119745) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7449468971) (lf 1187975) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 6376087583)) (node (node (lf 6241624093) (lf 3391779) (lf 6241624093) (lf 6241624093)) (node (lf 93091568025196665124454420) (lf 105563317338136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 58829174300739) (lf 1062977070777794724))) (node (node (node (lf 1122439) (lf 139104396091565) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 3342673) (lf 125905424130211) (lf 125905424130211)) (node (lf 104466222637210) (lf 123159932829786) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353741)) (node (node (lf 82814444134824463330082835) (lf 811091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827026571307) (lf 3449251) (lf 58827026571307) (lf 58827026571307)) (lf 35738356260913) (lf 119311307448473)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 106389051217826615441096736)) (node (node (lf 4228112407) (lf 3244331) (lf 4228112407) (lf 4228112407)) (node (lf 30239992635415) (lf 119858042454056) (lf 30239992635415) (lf 30239992635415)) (lf 981897982156300482) (lf 7047258153))) (node (node (node (lf 368645) (lf 7584211023) (lf 368645) (lf 368645)) (node (lf 2751782947) (lf 3490139) (lf 2751782947) (lf 2751782947)) (node (lf 106115557187757) (lf 16644915306) (lf 106115557187757) (lf 106115557187757)) (lf 1744981)) (node (node (lf 99516071190675) (lf 141303956185273) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 10200743941) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171361) (lf 50033349713947)) (node (node (lf 32437673631771) (lf 3244303) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 11274616849) (lf 132503030849705) (lf 132503030849705)) (lf 113263121064070) (lf 1153045214564909216)) (node (node (lf 35736342749209) (lf 3473717) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953558569) (lf 131953475846196) (lf 35737953558569) (lf 35737953558569)) (lf 14027432139) (lf 132506789159081))) (node (node (node (lf 385055) (lf 70926084202605) (lf 385055) (lf 385055)) (node (lf 1384489) (lf 3539301) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 14497259668)) (node (node (lf 30238247673875) (lf 1720445433782452286) (lf 30238247673875) (lf 30238247673875)) (node (lf 11611234469) (lf 14630469637) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 51133398294605)) (node (node (lf 120407194820755) (lf 3424537) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691405347) (lf 15033171985) (lf 3691405347) (lf 3691405347)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 123708011454621) (lf 3277117) (lf 123708011454621) (lf 123708011454621)) (node (lf 101717107875993) (lf 116560715481146) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 131407546245323))))) (node (node (node (node (node (lf 286739) (lf 130857723322538) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 3440961) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136902151184565) (lf 131953878499386) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007)) (node (node (lf 1433745) (lf 111225898279995991999184944) (lf 1433745) (lf 1433745)) (node (lf 31339370061861) (lf 3506535) (lf 31339370061861) (lf 31339370061861)) (lf 1564735) (lf 6376071239)) (node (node (lf 30238650327059) (lf 8657969217) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 12839352759550854397980)) (node (node (lf 981886983952629915) (lf 3195163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 15704662122) (lf 1482805) (lf 1482805)) (lf 128107668906121) (lf 107598678058756990325784612))) (node (node (node (lf 303109) (lf 132507057873101) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 3162443) (lf 29139809902627) (lf 29139809902627)) (node (lf 32439015923739) (lf 128656283091016) (lf 32439015923739) (lf 32439015923739)) (lf 62128917192777)) (node (node (lf 1450129) (lf 132506789224625) (lf 1450129) (lf 1450129)) (node (lf 128104447385737) (lf 3457393) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 6510288969)) (node (node (lf 13745439023113) (lf 3162371) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 10805813397) (lf 3162407) (lf 10805813397) (lf 10805813397)) (node (lf 103366442524836) (lf 125354526933016) (lf 103366442524836) (lf 103366442524836)) (lf 12175328519692063703115) (lf 7449894951))) (node (node (node (lf 40134926082057) (lf 8855504637150434525356) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 3490133) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026805) (lf 16913219674) (lf 35738222026805) (lf 35738222026805)) (lf 8855446076609906933904)) (node (node (lf 1220629) (lf 7852564533) (lf 1220629) (lf 1220629)) (node (lf 58827831861283) (lf 3383707) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268288241712) (lf 136903761928345)) (node (node (lf 101715094446217) (lf 3211529) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 15301927012) (lf 35737416605737) (lf 35737416605737)) (lf 43435608825923) (lf 123710025179345)) (node (node (lf 10805829783) (lf 3522861) (lf 10805829783) (lf 10805829783)) (node (lf 11437260579666835849238) (lf 16644374568) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 62129454227497))) (node (node (node (lf 1417361) (lf 7449960527) (lf 1417361) (lf 1417361)) (node (lf 3691307043) (lf 3375457) (lf 3691307043) (lf 3691307043)) (lf 139100906021045) (lf 48933972254741)) (node (node (lf 99516339658901) (lf 17181941996) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251173) (lf 12080685108) (lf 3020251173) (lf 3020251173)) (lf 141300197630113) (lf 12765570287405265141786)) (node (node (lf 10404224882845128286226) (lf 3424531) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 12215001142) (lf 132504104607913) (lf 132504104607913)) (lf 48933703852103) (lf 7181475939)) (node (node (lf 53330676293661) (lf 3424567) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339638497305) (lf 109963377180726) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 1117020815994978472)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 3391811) (lf 2885984291) (lf 2885984291)) (node (lf 106115288604825) (lf 116561118134336) (lf 106115288604825) (lf 106115288604825)) (lf 16040714443)) (node (node (lf 1695879) (lf 132507192107241) (lf 1695879) (lf 1695879)) (node (lf 89462576903014139050622984) (lf 3441003) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4362592315) (lf 6376022039)) (node (node (lf 84022336846697872777953286) (lf 141304224751841) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8707709976289488486564) (lf 16107217008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 53332690034719)) (node (node (lf 4093878299) (lf 3522845) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834773) (lf 2031761) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 130307766132901))) (node (node (node (lf 1351813) (lf 130307900350637) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 3293515) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584825526706189451290) (lf 119860995244116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 114912858317001)) (node (node (lf 1812111379) (lf 8892402629997261095088) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 3359091) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309471) (lf 53332287332377)) (node (node (lf 48930482233365) (lf 3227907) (lf 48930482233365) (lf 48930482233365)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 123160269275294)) (node (node (lf 1302559) (lf 3375401) (lf 1302559) (lf 1302559)) (node (lf 846777897163456660) (lf 16912678936) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410282221763) (lf 13208364209916231598118))) (node (node (node (lf 110512261243017) (lf 1957999) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 3424599) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504349) (lf 16644833376) (lf 33539064504349) (lf 33539064504349)) (lf 5704933443)) (node (node (lf 29139004497941) (lf 17249018089) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361732267) (lf 3506559) (lf 129204361732267) (lf 129204361732267)) (lf 96718788228420168508112928) (lf 1117015867454455960)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 16107233392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5302198343) (lf 123710025113761)) (node (node (lf 12819095707) (lf 3260721) (lf 12819095707) (lf 12819095707)) (node (lf 12819292327) (lf 105565196386356) (lf 12819292327) (lf 12819292327)) (lf 5436448837) (lf 132506789388489))) (node (node (node (lf 1679517) (lf 132507192090831) (lf 1679517) (lf 1679517)) (node (lf 100616656707747) (lf 3490145) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138589) (lf 102762089264516544363790356)) (node (node (lf 6641530511650192507012) (lf 16980476092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094042157) (lf 12483338298) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 14899962010)) (node (node (lf 87421711769747) (lf 3227925) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497287824) (lf 12886089792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754527523827993837576) (lf 811075)) (node (node (lf 106113677910173) (lf 3178809) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719541) (lf 125356540198966) (lf 106115288719541) (lf 106115288719541)) (lf 5436465223) (lf 61030211084331)))) (node (node (node (node (lf 1597575) (lf 59930565189709) (lf 1597575) (lf 1597575)) (node (lf 3422904355) (lf 3195205) (lf 3422904355) (lf 3422904355)) (node (lf 7084382990303170461848) (lf 128655746220096) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8781650092566125297862)) (node (node (lf 927837191354318982) (lf 132507192074417) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826477860678565896) (lf 3178861) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4362592287) (lf 1540282755513466902)) (node (node (lf 100615985488019) (lf 141304224555201) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228259887) (lf 2064517) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 6510338127)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (node (lf 93091568025198314593337380) (lf 98966247473176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 43435877294147) (lf 129757943210148))) (node (node (node (lf 188423) (lf 132507057823949) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 3178833) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399583387) (lf 131955623329876) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353743)) (node (node (lf 3422740499) (lf 958563) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034107016) (lf 3506547) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 864796144030826654) (lf 136904298930389)) (node (node (lf 84628054252200188107194376) (lf 3350935) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16040452263) (lf 13422878792) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 53332555800657)) (node (node (lf 2080595991) (lf 3522857) (lf 2080595991) (lf 2080595991)) (node (lf 34638441930775) (lf 105564391079976) (lf 34638441930775) (lf 34638441930775)) (lf 129206509461699) (lf 1908841))) (node (node (node (lf 237585) (lf 925807) (lf 237585) (lf 237585)) (node (lf 1368103) (lf 3359067) (lf 1368103) (lf 1368103)) (node (lf 11658617006051033448476) (lf 16644866148) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 679955)) (node (node (lf 83417800140907063963435012) (lf 16712016057) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816082649251) (lf 1187845) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 51133398278171)) (node (node (lf 7969822190145161576584) (lf 3326221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318524526761) (lf 2064519) (lf 97318524526761) (lf 97318524526761)) (lf 647239) (lf 141302345375905)) (node (node (lf 14966841503) (lf 3375413) (lf 14966841503) (lf 14966841503)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (lf 7315497029) (lf 128108474212521))) (node (node (node (lf 385041) (lf 131957436039342) (lf 385041) (lf 385041)) (node (lf 819747502366670982) (lf 3424613) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100905971885) (lf 102762974726248130400518164)) (node (node (lf 7822230220957885309060) (lf 210015311741022) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315365933) (lf 13422862408) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187619) (lf 14228267092) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 1876069)) (node (node (lf 123708011454623) (lf 3440955) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719529) (lf 16912924726) (lf 106115288719529) (lf 106115288719529)) (lf 6375989323) (lf 13355938164705535475754)))) (node (node (node (node (lf 873787397950718084) (lf 13429720636300764741676) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (node (lf 34638710399003) (lf 116561655005256) (lf 34638710399003) (lf 34638710399003)) (lf 62128917192783)) (node (node (lf 401425) (lf 141303419347121) (lf 401425) (lf 401425)) (node (lf 128104447402121) (lf 3285391) (lf 128104447402121) (lf 128104447402121)) (lf 4228309039) (lf 1777753)) (node (node (lf 819742003801809030) (lf 141303419248833) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4228243495) (lf 10201653272) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 6376087631)) (node (node (lf 85837127663781805736280084) (lf 3457315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 93091568025198314593222676) (lf 109961363914776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 58829979639883) (lf 7047241799))) (node (node (node (lf 1237127) (lf 139104127590605) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 3375445) (lf 99517413499043) (lf 99517413499043)) (node (lf 855787295844155546) (lf 125358956118106) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353737)) (node (node (lf 10134659219) (lf 811059) (lf 10134659219) (lf 10134659219)) (node (lf 32438613270563) (lf 3187075) (lf 32438613270563) (lf 32438613270563)) (lf 35738356260897) (lf 136903762026649)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (node (lf 26941189365801) (lf 14630838362) (lf 26941189365801) (lf 26941189365801)) (lf 8412670170696942895236) (lf 106390194929471084095537184)) (node (node (lf 6375596055) (lf 3260715) (lf 6375596055) (lf 6375596055)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 1053955576194228418) (lf 7584161865))) (node (node (node (lf 368669) (lf 7584210991) (lf 368669) (lf 368669)) (node (lf 30239724216359) (lf 3195229) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187741) (lf 16913350762) (lf 106115557187741) (lf 106115557187741)) (lf 48933972369429)) (node (node (lf 117108257235091) (lf 141303956054201) (lf 117108257235091) (lf 117108257235091)) (node (lf 837765199746654370) (lf 10201636888) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728441) (lf 12765570287955625001034)) (node (node (lf 50029859676187) (lf 3260687) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 11275477032) (lf 132504104607919) (lf 132504104607919)) (lf 113263053914246) (lf 1153045214564843680)) (node (node (lf 53328528793625) (lf 3506485) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953558553) (lf 16644472884) (lf 35737953558553) (lf 35737953558553)) (lf 13758980293) (lf 136904835670185))) (node (node (node (lf 647199) (lf 62129856716849) (lf 647199) (lf 647199)) (node (lf 26940786663461) (lf 3359079) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697948) (lf 118761551593620)) (node (node (lf 1677910035) (lf 1720445433782452286) (lf 1677910035) (lf 1677910035)) (node (lf 12684992683) (lf 14630821978) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 120409073901723) (lf 3473689) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405331) (lf 15033573472) (lf 3691405331) (lf 3691405331)) (lf 128107668906181) (lf 64328208785445)) (node (node (lf 123708011454617) (lf 3309885) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614297257) (lf 119859250413626) (lf 136901614297257) (lf 136901614297257)) (lf 7449862223) (lf 131407546245291))))) (node (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 8265006124671490523280) (lf 3473729) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 101716973658265) (lf 16644522042) (lf 101716973658265) (lf 101716973658265)) (lf 16040730831)) (node (node (lf 1695889) (lf 111225898279995991998988336) (lf 1695889) (lf 1695889)) (node (lf 26940786647049) (lf 3539303) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244535) (lf 6376071191)) (node (node (lf 2080563219) (lf 8657838145) (lf 2080563219) (lf 2080563219)) (node (lf 12684992677) (lf 15704342533) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 1826911)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 16107044881) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769540) (lf 107598678076771388835266596))) (node (node (node (lf 565253) (lf 132507057873069) (lf 565253) (lf 565253)) (node (lf 55528088969251) (lf 3195211) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834534455804051498) (lf 131954818023496) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 101553310987325458780586000)) (node (node (lf 1712273) (lf 141303419117745) (lf 1712273) (lf 1712273)) (node (lf 101716705222793) (lf 3482023) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372719) (lf 6510288921)) (node (node (lf 31338296188951) (lf 3187075) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 12684894365) (lf 3211559) (lf 12684894365) (lf 12684894365)) (node (lf 103366442524820) (lf 128653061865496) (lf 103366442524820) (lf 103366442524820)) (lf 113813212455107) (lf 6644359207))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368015970476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 3539285) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222026797) (lf 125359358771296) (lf 35738222026797) (lf 35738222026797)) (lf 8855446076609772716176)) (node (node (lf 29138736029715) (lf 7852433461) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 3408255) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228421268288241696) (lf 1117015867454554312)) (node (node (lf 119307280490633) (lf 3227913) (lf 119307280490633) (lf 119307280490633)) (node (lf 62125695672361) (lf 15704342535) (lf 62125695672361) (lf 62125695672361)) (lf 4899528771) (lf 141302345490649)) (node (node (lf 12819112095) (lf 3522863) (lf 12819112095) (lf 12819112095)) (node (lf 11437260579116744491030) (lf 16912810024) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5167996997) (lf 57731139051561))) (node (node (node (lf 1679505) (lf 7449960495) (lf 1679505) (lf 1679505)) (node (lf 3691372583) (lf 3408225) (lf 3691372583) (lf 3691372583)) (lf 139100906021037) (lf 51132995510293)) (node (node (lf 117108525703317) (lf 140754468831420) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009387) (lf 12214255621) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 122610245001371)) (node (node (lf 10404368998033204142098) (lf 3490067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 12482723857) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729796874309) (lf 6778806339)) (node (node (lf 53330676293657) (lf 3473719) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953443865) (lf 116560447045686) (lf 35737953443865) (lf 35737953443865)) (lf 1062963875027697860) (lf 1117024664621220008)))) (node (node (node (node (lf 1597573) (lf 62129722712165) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 3424579) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184553) (lf 119859653066816) (lf 136902151184553) (lf 136902151184553)) (lf 14966972615)) (node (node (lf 1433759) (lf 141303419363565) (lf 1433759) (lf 1433759)) (node (lf 89464347826477860678582308) (lf 3457387) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211743) (lf 5570617367)) (node (node (lf 87421443301523) (lf 141304224751809) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 2031621) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 6510338127)) (node (node (lf 6241361947) (lf 3408159) (lf 6241361947) (lf 6241361947)) (node (lf 29140480991253) (lf 2064401) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 128108474179749))) (node (node (node (lf 1613957) (lf 139104127639757) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 3342667) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123709085573325)) (node (node (lf 3422724115) (lf 9445818464107209818288) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 3391859) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144299327662) (lf 48933972287513)) (node (node (lf 84628054252200188107210772) (lf 3260675) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226795) (lf 12885426183) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 122610177917086)) (node (node (lf 2214846491) (lf 3408169) (lf 2214846491) (lf 2214846491)) (node (lf 1499191) (lf 98967321215016) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 1612345847780524070))) (node (node (node (lf 6198790635083801870468) (lf 7584211051) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 3473751) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221977645) (lf 16913268832) (lf 35738221977645) (lf 35738221977645)) (lf 5704933395)) (node (node (lf 46731190542357) (lf 17249018073) (lf 46731190542357) (lf 46731190542357)) (node (lf 102815948431523) (lf 3539327) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421873) (lf 1794139)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494582086001678942224) (lf 2031623) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 598087) (lf 141302345490593)) (node (node (lf 14966579355) (lf 3309873) (lf 14966579355) (lf 14966579355)) (node (lf 12819292311) (lf 109963242962996) (lf 12819292311) (lf 12819292311)) (lf 6241787981) (lf 132506789388457))) (node (node (node (lf 1679533) (lf 132507192090799) (lf 1679533) (lf 1679533)) (node (lf 100617059377319) (lf 3514795) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 102762974726248130400632852)) (node (node (lf 7822122132367603810436) (lf 140754468831420) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315267629) (lf 12885426181) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 122060489179290)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827363070096) (lf 13422362641) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 99135754527527676485877768) (lf 811043)) (node (node (lf 123705863954589) (lf 3227961) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107974313) (lf 128655075131446) (lf 101717107974313) (lf 101717107974313)) (lf 6376005711) (lf 59930565173323)))) (node (node (node (node (lf 1335443) (lf 59930565189677) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 3227973) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405433495704) (lf 131954281152576) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209)) (node (node (lf 1187857) (lf 141303419347177) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 3195245) (lf 97318121824421) (lf 97318121824421)) (lf 4228341815) (lf 1540279456575832086)) (node (node (lf 6715326495144419672198) (lf 141303956250849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449485359) (lf 1187847) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 6510338079)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (node (lf 93091568025198314593337364) (lf 100065759117336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 50032947060803) (lf 127558718357668))) (node (node (node (lf 319495) (lf 132507057823917) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 3211601) (lf 95119098552483) (lf 95119098552483)) (node (lf 105015911211163) (lf 16644735060) (lf 105015911211163) (lf 105015911211163)) (lf 123709085556937)) (node (node (lf 3422773267) (lf 958547) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 3539315) (lf 1400875) (lf 1400875)) (lf 860289795624386718) (lf 123709622493337)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 14227767303) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 53332555735073)) (node (node (lf 4228112411) (lf 3162411) (lf 4228112411) (lf 4228112411)) (node (lf 31339772698647) (lf 109962437656616) (lf 31339772698647) (lf 31339772698647)) (lf 129207314800843) (lf 7584161893))) (node (node (node (lf 368657) (lf 7584211023) (lf 368657) (lf 368657)) (node (lf 25841275035683) (lf 3391835) (lf 25841275035683) (lf 25841275035683)) (node (lf 11658630518499183001628) (lf 16913301604) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 6107586627)) (node (node (lf 83418980732527781374738436) (lf 16711884985) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204361715875) (lf 1089553) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744825) (lf 51133398212635)) (node (node (lf 7969822190145161560200) (lf 3162383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783085) (lf 10200743953) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 1153045214564909264)) (node (node (lf 8191210140627843104918) (lf 3391797) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772813353) (lf 125356405981236) (lf 31339772813353) (lf 31339772813353)) (lf 7315628109) (lf 136905372803273))) (node (node (node (lf 647185) (lf 131407344681134) (lf 647185) (lf 647185)) (node (lf 819750800968704134) (lf 3457381) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100905971869) (lf 119311307415701)) (node (node (lf 1237015) (lf 210015311740990) (lf 1237015) (lf 1237015)) (node (lf 90673421238059478307651620) (lf 14227767301) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033730115) (lf 53332555817037)) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 14630469649) (lf 3557187603) (lf 3557187603)) (lf 128107668906183) (lf 64328477483045)) (node (node (lf 106113677893785) (lf 3522875) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719513) (lf 105565599039546) (lf 106115288719513) (lf 106115288719513)) (lf 7449731147) (lf 13355938164705535279146)))) (node (node (node (node (lf 1089541) (lf 13429734148748914294828) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 3424585) (lf 11476983971) (lf 11476983971)) (node (lf 33539064487979) (lf 119860189937736) (lf 33539064487979) (lf 33539064487979)) (lf 53331750395977)) (node (node (lf 663569) (lf 132507057660081) (lf 663569) (lf 663569)) (node (lf 101716705222821) (lf 3375473) (lf 101716705222821) (lf 101716705222821)) (lf 4228309023) (lf 6510288981)) (node (node (lf 819742003734659206) (lf 1157563659344150720) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7449468967) (lf 11274616839) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 6376087583)) (node (node (lf 10805813403) (lf 3178789) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 58829979607107) (lf 7449944103))) (node (node (node (lf 1368199) (lf 139104127590573) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 3391829) (lf 125905692565667) (lf 125905692565667)) (node (lf 103366643761306) (lf 128657491050586) (lf 103366643761306) (lf 103366643761306)) (lf 8265082710607389065360)) (node (node (lf 10403094675) (lf 679987) (lf 10403094675) (lf 10403094675)) (node (lf 58827831877675) (lf 3219847) (lf 58827831877675) (lf 58827831877675)) (lf 35738356228129) (lf 136904298930377)) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416622121) (lf 15033171975) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 106390194929471084095471648)) (node (node (lf 6375858207) (lf 3309867) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835947558) (lf 125355600674856) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053962173263995074) (lf 7584161833))) (node (node (node (lf 630829) (lf 909419) (lf 630829) (lf 630829)) (node (lf 3154452519) (lf 3277149) (lf 3154452519) (lf 3154452519)) (node (lf 139101174472891) (lf 16644964464) (lf 139101174472891) (lf 139101174472891)) (lf 51132995625029)) (node (node (lf 99516339626131) (lf 136904835801273) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053937981860438178) (lf 11274616837) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 12765570287955625000986)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 12080021521) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 53330676293663) (lf 3522869) (lf 53330676293663) (lf 53330676293663)) (node (lf 31339772715033) (lf 16912908340) (lf 31339772715033) (lf 31339772715033)) (lf 15906480331) (lf 1117024664621449416))) (node (node (node (lf 647215) (lf 62129722695729) (lf 647215) (lf 647215)) (node (lf 57727112241189) (lf 3408231) (lf 57727112241189) (lf 57727112241189)) (lf 9298023808194401632412) (lf 14295793812)) (node (node (lf 30238650343447) (lf 210014103650366) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218155) (lf 15033171973) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 53332555767885)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959840803) (lf 15301640209) (lf 3959840803) (lf 3959840803)) (lf 128106595131529) (lf 107598678076773038304280644)) (node (node (lf 7084274890716363292816) (lf 3350935) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614297241) (lf 123157785346106) (lf 136901614297241) (lf 136901614297241)) (lf 100949364644900102929465414) (lf 130307900137643))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 129758144315562) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 3522881) (lf 1335331) (lf 1335331)) (node (lf 136901614280873) (lf 16912957498) (lf 136901614280873) (lf 136901614280873)) (lf 13893198023)) (node (node (lf 1302663) (lf 111225898279995991730552880) (lf 1302663) (lf 1302663)) (node (lf 57727649128485) (lf 3359083) (lf 57727649128485) (lf 57727649128485)) (lf 35738356244527) (lf 5973270551)) (node (node (lf 3691175955) (lf 70926084087873) (lf 3691175955) (lf 3691175955)) (node (lf 15906218149) (lf 15704563818) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 6510338139)) (node (node (lf 2214830107) (lf 3277083) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579221) (lf 16107315312) (lf 31339638579221) (lf 31339638579221)) (lf 7969930299079227113608) (lf 107598678076773038304034852))) (node (node (node (lf 1122437) (lf 139104127639781) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 3244363) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834534455804051482) (lf 16644636744) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 101553901283135817486237712)) (node (node (lf 1204243) (lf 9445818464107210014928) (lf 1204243) (lf 1204243)) (node (lf 128104984289417) (lf 3506545) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372703) (lf 5973286937)) (node (node (lf 48932092846103) (lf 3195139) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 125907571876035) (lf 123160269373646)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 101167217803412) (lf 131951596797976) (lf 101167217803412) (lf 101167217803412)) (lf 120410416455883) (lf 1612349146718289990))) (node (node (node (lf 79791760533807327459983364) (lf 9298226494919463764140) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 3359063) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222026781) (lf 128657893703776) (lf 35738222026781) (lf 35738222026781)) (lf 696403)) (node (node (lf 46730922074131) (lf 2039991) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736874783114616866) (lf 3441023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96718788228421268288176160) (lf 1008925627771322520)) (node (node (lf 119309428007061) (lf 3326217) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446957) (lf 15704580202) (lf 62126769446957) (lf 62126769446957)) (lf 4899528771) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3178801) (lf 14966595743) (lf 14966595743)) (node (lf 12819308727) (lf 100067638165556) (lf 12819308727) (lf 12819308727)) (lf 6241755211) (lf 62129453998121))) (node (node (node (lf 1286277) (lf 909391) (lf 1286277) (lf 1286277)) (node (lf 88858040197222780681601030) (lf 3440993) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021021) (lf 64327672045589)) (node (node (lf 117110136316053) (lf 17181941948) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234859) (lf 12214902838) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 14899962058)) (node (node (lf 10404369013426501156891) (lf 3522835) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8855234388183685070992) (lf 12483436602) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754527527676485877828) (lf 6778806307)) (node (node (lf 87045020344130017658339344) (lf 3506487) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11511025036863824265240) (lf 119858981978166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1695823) (lf 1925227)))) (node (node (node (node (lf 1204359) (lf 62129722712141) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 3457347) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184537) (lf 123158187999296) (lf 136902151184537) (lf 136902151184537)) (lf 16040714439)) (node (node (lf 1695903) (lf 141303419363561) (lf 1695903) (lf 1695903)) (node (lf 89464347826474012186542088) (lf 3506539) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362592311) (lf 6375923735)) (node (node (lf 100615582834835) (lf 141304224686305) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719403) (lf 2031749) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 794719)) (node (node (lf 2214830101) (lf 3490079) (lf 2214830101) (lf 2214830101)) (node (lf 33538930286613) (lf 2064529) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443753096) (lf 130307497435301))) (node (node (node (lf 1105927) (lf 139104127639725) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 3391821) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559979) (lf 125358553464916) (lf 105016045559979) (lf 105016045559979)) (lf 132505178595533)) (node (node (lf 5570207763) (lf 9445818464106941382832) (lf 5570207763) (lf 5570207763)) (node (lf 8560118005452542083208) (lf 3424627) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 864796144299327646) (lf 53332287234073)) (node (node (lf 84628054252196339615170568) (lf 3293443) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040452267) (lf 12886007872) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 1843297)) (node (node (lf 2214846487) (lf 3424553) (lf 2214846487) (lf 2214846487)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (lf 129207314784459) (lf 1612349146718060582))) (node (node (node (lf 7379382255801213173892) (lf 7584211051) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 3490135) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977629) (lf 128658162139236) (lf 35738221977629) (lf 35738221977629)) (lf 745555)) (node (node (lf 46732801155093) (lf 17249018041) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204227498147) (lf 1105925) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 52233044189211)) (node (node (lf 7969822190145161576596) (lf 3260685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91882494649641645491191824) (lf 2031751) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5302181955) (lf 141302345441489)) (node (node (lf 12819095703) (lf 3227955) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552431766) (lf 116560312827956) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315529805) (lf 136904835899593))) (node (node (node (lf 918828892453732484) (lf 131957436268750) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059360931) (lf 3375461) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472877) (lf 102762974708232082422267924)) (node (node (lf 7822230218758660702340) (lf 8657952831) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009381) (lf 12885991488) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 14698496154)) (node (node (lf 120407194837147) (lf 3326229) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421747) (lf 13422960712) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485861384) (lf 7181459523)) (node (node (lf 106113677910169) (lf 3359035) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107974297) (lf 131953610063926) (lf 101717107974297) (lf 101717107974297)) (lf 7449747535) (lf 59930564976683)))) (node (node (node (node (lf 1597587) (lf 62129722662989) (lf 1597587) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 3342661) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1531963) (lf 16644571200) (lf 1531963) (lf 1531963)) (lf 53331750412361)) (node (node (lf 139273) (lf 132507057856721) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 3309933) (lf 128104447402149) (lf 128104447402149)) (lf 4228341807) (lf 1540282755513368598)) (node (node (lf 711652314142883974) (lf 141303956250817) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3154468903) (lf 1105937) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 778331)) (node (node (lf 6241361941) (lf 3277089) (lf 6241361941) (lf 6241361941)) (node (lf 93091568007182266614972436) (lf 102264782405656) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 58829979623499) (lf 129757741613220))) (node (node (node (lf 581639) (lf 139104396091597) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 3244369) (lf 99517145063587) (lf 99517145063587)) (node (lf 104466222637226) (lf 16913170516) (lf 104466222637226) (lf 104466222637226)) (lf 132505178579145)) (node (node (lf 5570256915) (lf 958515) (lf 5570256915) (lf 5570256915)) (node (lf 32438747504683) (lf 3252619) (lf 32438747504683) (lf 32438747504683)) (lf 1581121) (lf 136903762026697)) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 14228185172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7822338331541218279556) (lf 106390194929471084095537232)) (node (node (lf 6375596059) (lf 3195179) (lf 6375596059) (lf 6375596059)) (node (lf 34638307680279) (lf 116559507521576) (lf 34638307680279) (lf 34638307680279)) (lf 129207314768067) (lf 7047258185))) (node (node (node (lf 630801) (lf 7584210991) (lf 630801) (lf 630801)) (node (lf 30239321546787) (lf 3440987) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187765) (lf 131957099724906) (lf 106115557187765) (lf 106115557187765)) (lf 6107586579)) (node (node (lf 86321931657363) (lf 141303956185305) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 1187973) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 52232909840411)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 10201735192) (lf 106114751783081) (lf 106114751783081)) (lf 109964519030918) (lf 1013431976446263456)) (node (node (lf 1318945) (lf 3424565) (lf 1318945) (lf 1318945)) (node (lf 31339772813337) (lf 128654940913716) (lf 31339772813337) (lf 31339772813337)) (lf 100344827939109294114947140) (lf 136905372803241))) (node (node (node (lf 253959) (lf 1974385) (lf 253959) (lf 253959)) (node (lf 819750800901554310) (lf 3506533) (lf 819750800901554310) (lf 819750800901554310)) (lf 7084401006900703232156) (lf 14497259716)) (node (node (lf 17044108140563) (lf 210015311609918) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879686315) (lf 14228168788) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 53332555816989)) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959873587) (lf 14630920282) (lf 3959873587) (lf 3959873587)) (lf 119311039013061) (lf 57731139018789)) (node (node (lf 123705863938201) (lf 3178813) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 6375989319) (lf 13355938164155175485482)))) (node (node (node (node (lf 73733) (lf 132507057873125) (lf 73733) (lf 73733)) (node (lf 93469629776035) (lf 3457353) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064422427) (lf 123158724870216) (lf 33539064422427) (lf 33539064422427)) (lf 62127843418185)) (node (node (lf 1187977) (lf 141303419314385) (lf 1187977) (lf 1187977)) (node (lf 128104984289445) (lf 3408241) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 5973385289)) (node (node (lf 1253401) (lf 1157563658807279808) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 11275395112) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 778319)) (node (node (lf 10537361557) (lf 3227941) (lf 10537361557) (lf 10537361557)) (node (lf 103916265447573) (lf 119856968712216) (lf 103916265447573) (lf 103916265447573)) (lf 12175256455500821782594) (lf 7047012391))) (node (node (node (lf 1630343) (lf 9298240007368016167116) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 3424597) (lf 125906229436579) (lf 125906229436579)) (node (lf 104466155389082) (lf 131956025983066) (lf 104466155389082) (lf 104466155389082)) (lf 8855378520966094717072)) (node (node (lf 10403111059) (lf 1666395640378834994) (lf 10403111059) (lf 10403111059)) (node (lf 58827026554915) (lf 3416479) (lf 58827026554915) (lf 58827026554915)) (lf 35738356162593) (lf 123709622395033)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695688745) (lf 15033491552) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 106390194929471083827036192)) (node (node (lf 86441664369572614550798358) (lf 3326251) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437260579666835947542) (lf 128654135607336) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053962173398212802) (lf 7047028777))) (node (node (node (lf 9887797121271134814212) (lf 7449960527) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3691323431) (lf 3342685) (lf 3691323431) (lf 3691323431)) (node (lf 103916399665325) (lf 16913399920) (lf 103916399665325) (lf 103916399665325)) (lf 46734814781461)) (node (node (lf 117108525670547) (lf 1153058409375531192) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 11275378728) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 12765570287955624935450)) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 12080783412) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 1153045214162190496)) (node (node (lf 35736342732825) (lf 3359031) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953542185) (lf 102266795671606) (lf 35737953542185) (lf 35737953542185)) (lf 14027432133) (lf 1117024664621449384))) (node (node (node (lf 9961593105864873607174) (lf 62129454063665) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31339370061863) (lf 3424615) (lf 31339370061863) (lf 31339370061863)) (lf 9298010295745849426076) (lf 118761551593620)) (node (node (lf 2080579607) (lf 2105473) (lf 2080579607) (lf 2080579607)) (node (lf 11879686309) (lf 15033475168) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 53332555767837)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840787) (lf 15302008932) (lf 3959840787) (lf 3959840787)) (lf 128107668971721) (lf 107598678076773038304280612)) (node (node (lf 8264866511433774596240) (lf 3375425) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288703145) (lf 125356808634426) (lf 106115288703145) (lf 106115288703145)) (lf 14027448523) (lf 131407411765419))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0469e8af115fa2bb46ddc8c715ca123c2a689051b731c3c6b48db199da1a42525cab9149536a645984090046007c46f88c71b661ecc5728af511822c043e887cf15ba2bc412f854d0f5a330c1474d4588121a6c46f8db315ea1a7c6d44c6b919a33e46988db911fe359c56c8c6b1a862bd44608b111602242448687cf161236c45764d439ace36cc56c4c6b91fe22dc20488c71b662b9457a870f11822c445808909121a2c245768853091e23cc6828ac1158e2bc449f89371356278c6da83bd15ba094c6354d319ace2b642048023003e350c5768dbb1a6237043d98d3d118e36cc5728af51a5e28f45208935127226b453a8d7916021f4456e825f051d34f66b38ad90812370435d86c30d822bd45788afd1a7a35126e0c8df0d761b0c3608af515e22bf42a686471a8a1c3c6dfcca10d2136f65618a469b77350c4d34d959b662bd44298d2f193a23ca6a1cd431b7a353269eca3d126a34f46c64d4d9ace2b642048dbf1b5e365457e86c11b662bd46978a3b148224fc49c8ac114ea36ac58489031a9936564828d691b762b0449f8db31b2936fe46f88c70d822b9457e848f120a36ea6decd431a4723fc6b38ad91b5e36ec6d98af51a5e28ec49f8ac11a4536ee35d86c115ea2bf46978c9d1ad1350e6b38ad91b7234c634d840911be231c6d98ae515ea1a7c57887db1a8634c26dcc69b1ace2b646d98af51b6f1a7467c4db58046007c3de8dac9b67039c33c4db195e234146d7c48f1b1936b61a482929b0f337c5374d318f661f3c6c38d309b571ecc3e48da49b53230457887cf1601369e0eb81529b0f361c5804da59af22c026d1c2451b431f343c94d9988ea11cc6cc4d9f8a9a1e9a6cec2450f9a207c3c94d9b92e22aec4c94d578bda355a6ccc83700dd365e22b83a292bf01fc499895e90f723ec264887b0e7d365651d87869b2735fc4794d9194f62b0c50c4d8f9b022c426c6c8c715c935766ae866a9b1728f455f8a649a0b009400f86230f76214c682856e9a8b2b4c01280230042007458888e711c61104236847108de202c570806f118a0e4441d866f13b22c0445c893914ea1e1269eca1b135a0094011801f0f663514147856f15ba188c69e4d8990ce23ca6c3cd651af136160be843e9b0720cc0374d8188da239a4d9c93d136526be55c89ae9aff34045374cf999f22bf26becd1319b935ee38988fa9af300940118cfa9aef14cc3c84d75906622c26b9c83111c9353e41b8d4e99eb33d45414d7190a635be3b087a69adb15346b5c7610f591e1e6978af48f031e0445987869a0b341447a4d2391ee348c3878afc9ad31c3c47b4d6782022b944638b0c9acb35444d64d6391e635866808a629abf0cc40494d5d947e1d0449b8a66993b32745604d5b8a821e9a6accd551401355e2f788f293ef27dc2284d318046007c3d987db1a61355655f89d49a8b009400f87b31a8a15bc6a9c6231611354655f8a709a9f20e4037497d94da25f26a6c85311e9352e42e87b09a9314bc33b4d4793be2b0c4ff4981957626026a2c7d71a87097c56e4d4183a612ca339c8f70bf623d2335c66b116a19ca4c1cabd130534fe22e84389a7b1f5c58445a58b4a142269dc6910bf223ca69cc85911e534de23683eb09d134d623184389a670e843cb4d31851e2b72697c025004234b6323866e936324e44d84d2b917e274c5618aaa9a5314a433b4d27907a01ba692cd0113a533ae012802119d5348e47f891511ea214c58449a7934e2bb2690c02300420dbc1cb83bd1a3f32044e94d1d926a29f268dc70911ed277649e89dc9a3310341b182b09a2f11bc0374d159276290a689c66f1a2329d45528a409a1f0e5c686ca431a1729b44ed4d099436341e55f8a3c9a0b340450c4d03994e2762680cac3158133fe12283a299fb2ae45504cfb8ec21e0a67cc90b1621269e4868b1087372adc4d34391872222dc1cd49ef927e27ba67bc5330b1d33d62b58a2192762882679c82711c933c62a986910bf61e9a677c8fd19db292c55c8ac699d719243374ce988da13ba673c46d11c933964c389bb953626ea671c36f07aa097c1cb87ad19c3274c66fcac314f5337646085190f05336e3b0877e99b3192445f4cd7861e0b1266ac4f50b8a167c28f8cd394462aec5084cd18f2a1e4c2f1883500dd333e3ca87930bc614da666c2d91011332e3b1880d0fe52a1e5618a8699931d8c3fb4cc78bba0bf40374cc58bba1bba661ca7b158626aa660c6e7197f17744714cbd8212041c65a4cbb9742033c5e94cb993ca32de5528a80996b098c1328c7398e6001a659c4350de132c6061866c995f10e4656c1d30dd532ae0be86ea995315043094ca7927229d2652c101077d328e12f83bc994332745234c9f900218443734c9d927e28ea64dc7970f221f441244c85800e08bc6424c9988ce31f264bc80310120c242ee806e992b0cc410f494b80be07a44a58abd1329255e4ab8c9380be24a6494894a992321343d44c8f924a0324646c923000d322e2db880699130344643c007190b017c4918abb1291320e55d892299032b0c4ef4c7f94f61e9a63ec82f105a01ba63dc457087131e624a88f498ef155463ac5b10a1131ce03f8927157a255a638c95700fd31be282880098db0fe40a94c6b848a012c1574c6981ce19ea633c2450f29319662987b518b9318e61a869d1895) (ReplayFast.packedGroup 6 0x236c46e83f1080622bc5b18b6b109604040f2813112ea24fc4ef8a471be222f41bd87f10d26001c2f98707126624c26f8c48f077d33f63598773010a0204032806300c237c43278cfd16ee211c48488e70cfa118c070817f0e561baa6f8c77317061d8c032806319fa211c1d1846316ce37be45f83771bd933f65c789379212238a3bbc7ab16b614645b986bb16ae010c3598b7b0a1e145c3bc87770ef608b45af822504562ab41108b830ec61dcc34d806500c621dc3118843126e231c5b18cfd074637ae5c7846316ce0ddc45f4cfd880633f40f28b6a926f1aec5ab86b316f61a6c58a8ad3012a22f43298007124624944a4805f03c237ac5ab88ff126e37b64638b62926f0f74080813112ea25e449f893713be2a841e0827b111133f61e883f108062d8c5b581010692241c098888919fa25e26f5c8e3171d37a634a8561025d379e0ef80cb0259379600389a5124f2af44934de183c6255e4ab807e9267167c4998a2c9bb304041e047ab94e208845c187630f562e1c406884d0f6a37943be8de11716142c6ec8b6f0a322dcc3598d8f16f537963da82210d36028c04f88c311821dec5c58b5f16e6101c35b86b305522dbc5bd82530a9a188c3d48d910acd37863da8a7104421df45c5850b0f6a37645b7851916e61acc5bd8c7f8a9a188c4408a9d158631fa6ecc0a50146027c042808316321f6c15682b31bb216226efc36f077d1eae1108ddf0f56378446d8b8a9bc71fdc3f985c90b3d3786051809f0566235c5c54ddf8146027c4618b8b16be1f5c6edc40705651eae51e80a50146376c3d5880b11621f5c5c54ddd81960e526edc2210d36028c04f87b30f6e1ddc1598b8b16de101c35b86c316be2dcc5ab8d2d819e34b23d5ca7104422e0c3b1877d0a16376c5b7851916e61eac5c54a81888613123d5c0a50146027c35d87d716ae22bc15682b30a9a212c12983d107f6101c3d58b6316be2a041b78101127227941e04ddb814a028c04f808501062c643ec82ad0b120acc5c58dd987f609dc00c855a9baf1c143754dd59292017a6e9c7050eb537463238dcf819e19b26e6c5190ef9372e1ba8c8c9b93120c21b4dc79a261df2646c925191937162a686909b8722c45c34dc1819e0e526ddc5190efa34443344db7857a0b0c36e86db02ba05842ce8597190d23e6481848b11f1288e55d8a2288f714142ed853c88f311ec03484789aa724446a94d758c7235d268bc4711a2d36d62f085df0f2136966d28daf9076238a6d2cd2711c536560fc87589a6334c46ca8bb50f8630826cac7c70f822ef2698cd3118a13536471883b107a35326c7c901170d35ce3d9802b005a2bcc3e287951605354e4718839106e35360378d4588e2239a6a1c3e3008604ca698cc250f8a2f02691c7b70f722ed2690c7091881341620581fb02a533fe23683a499f30ccc1584cf59162330e19488a698d72a9450f4a758e0e1cea4eac5330cfd269e24a8d6892770c542644787891e23d2342c45d11cd0ed663e88ea8767118c47343b1961a359c56c893b07a2269c1d888c715ca0ecc46f83b515c2230c1ea8b010fa22b721dac8df0f6622cc012801f1b66351457a88c116021f243e78b0915e2214c2a68cf50f4d0ece45a869b0d761b0c3608af515e22bf44628dbb15c2363c57643b187a21e1c3d988c715ca0ed41d983b10d0a2b841ea8add0fa21f6c6358b008d0b359c56c8cc30f6603d45698acf004a008400e8db315ea191c67c8afd0d0a19bc6a68a4115da24e40fd8a7502a627546bc8dc100a11a1634f868515e21f544ea8b0914de214c49f8ac111f933e6323802500421a74387866f147624fc5238aab15821a4445f87a111f9330e3d98025003e1a6c35d86c30d822bd45788afd1aa634ba3c3c3d11ace2b6446f869b0d761b0c360878715ea2bc457e8a3b0c8e1534387893f148e1a424d3c93b161a330c4638ae519f2269c5704cf999f2231c57288cd07a2359c56c8db315ea23045888b01121a2bb41ec8add19fe0914470879299f333e457088c316022c443e8890d15ba0f7c5764cf991ae23fc6a18af511822c445808909121624343e78b0915fa2bb45788daf0d523412661c93b161a330c4638ae5134f0f4c4d34cc391fe2c346b38ad915c223346d98af519862bb448c891715fa2c24387869d1b29330e6db8d2298d72bc43b0854d1af2361c3d649d58f661f3c6d2493b961a359c56c8c6b15c233e449d88b3116e23144618af516022c4435d89d511be231c3d987c90f9e1f445728b0915e22b7412f88531a62330c3d449d59ace2b64011802107fa103c2088ae515da2b7412f848f077a277c49f89ab13a636d41c88b09088235ca49dcc6b15c2359c56c8023004234844638ae506de0e5c4ea89d913b624d449c893b135a29d4521878711be1ecc6bc8b010f9e1f445788d3115b9354e51e8a41126a24e450d8a751aa615ba690c3fd081e10445728aed15ba097c2478d208f0f1a6c35d878699f32c346358ae11ace2b6467c88b5118a230c57a8b0116221aec485890d15fa2bb433b853315e21a8c6dd4d8d9016221267ccb0d19f236344d34dc18fa22c026c6cd8d11fe31ac570802300420dbc1cb89d3127e2b046d5c70f1a79354e6d58d529b532b0c5374d3d891e23da698c023003e097c3df828e98d7359c56c8d31116a31ac6a28da90d86)) (q (ReplayFast.packedGroup 6 0x39364408a7b9c9a29ea77ac64f18553bce45c86949de314c43c84d83887e10dc0d08c96908320d46c1483f907e01b44204eef8efe1e043b2851c9ddb1d8442987a89dd7243461b4a7f957229fc3d44ee98f86383a773c377092a109a772cc7911ea3b8e2458be09dc301ac03488429dbf239c732c6eb0dce0c240d08cbf00dd12be45b88b50202399476b44ad895e02342564edd893a3b6e39088f69db3393c63c4ed782021a9c34a4ed591763b4e74888f49da31ebc767ca7f15723b3656388f49d972eec6248bfd0692122c2614ec98e1a1cfc2f586909d8f01ac03684769d8b1a747054ec3874e0e8c0d380ec999f333c760c02d0f293afe2f0863c9b771d846dd4ebd87b20ddc75dc48507792ab655688be9d7308e43c94d5f807a357a75bc029005a19ea75acbf917ee2ff45fd8e0d8d5219247064eb38f921e62758c30108ed3abe1b8836f17bd3ab646288c3185d336628c8cd90efa329c5584eab83421bba6b2cd65051d255655d89549d5314142dd4ea798821adc60e4ea58f4e361c3be4ea38052069c6a74e19917e38643484d99960636645ea4ea1805200b433e4e9f80fe042c4ad8a9b12e53a761b883929d373a1c3484e9999720ef2684c7b50a32159c68486689d2f24346748b5e9d2b1f547424e59814a027c2a0854d1cb13a4e3da877c99ef1adc67b4a3f957228fa539cab914e525e655c89789d233a445644e398ec21ee471c4a1d957228724f4ca0913d13a4665b87a69d1f102c2724e8d909a2e0a745c22d072d3a2634887a71d0f32dc5264e85814a027c58c80850b1a163c292855a9bff39e45024a1f814602842418a1f1bfe13b2741c0a50146212c456882110ba2e0a50fc0a30142287a740c7b51ae2388c47b4e2b8d4638aa73fce2311e533de3e78cf69cfb213c7278e0299ef029404f8cf69cf72b244438e79954a2a8a73bc7bb1b3d39d62a68e738c46159a738cb8b1a1720c405280a312121f244584a439486342c1ca4e6f891623d26e1c69b1b8539b64068e609cd7214c2a68e699b6223ca733c10107b638442478e659c360efa674c0a30142100c6744e63990228ea71fce3f098539863b1877e9cbf0efc65e83bc92b3256403f4e5d9ac21cea72dc74114d729b45354e598b0e2dba72bc2210efd39560f28e110e76394e6de8a629907001c64189929ca3214c4794e4f91022b065608e4d95862a72725c8731001392607381549c8f2134722c7690f4d390e1b783929c83055c36e4e3f8882202c4724e098a82382271dc0c31c7538f607083a89c77142c33d4da9918608b466d49df9b52277a71cc22d0f0538de405877c9c6b1aac0f2873a9c67033c1cb4e318f661f3c3ed8b7f16b61d84717c25f0f5138b63548e2b8c461cda68ec25f117e1ea468e8aac9c53240c2478d3d1c4f0ef4712cac713c72ae44f14e23958e388655c8a7e9c3f230411683931a06337270ec18f0e75386e5278a6d13cd38665248abf1559385e323854d0a321a4465086689b7f36fc6fc4e15845a0e4267dc22d19f5384e4628dd09c2304043494e059c0a0e52707c3491105383628c86689c17191c3344e0990961e9a703cd1f077d38166de89d29c07213c4794dab920a36aa6c9c763101a213c4808d930efd38066bf877e9bff0fdc5b14dfd92122e3a6fdc44111d537e6323866c9bdf076c39f4ded92162e2a68dc9091715291e2458d1a940f2b34262893d927a281a49fc93f148e370e6f68692926b15343bbc85d0f4d031e5c187630442031c49a897714fa2e2c6fc8dfd1b862d6c1168b5f1bde1ddc1d14def8ec608846e18b5b045a2d7c34d8b671bfe030c6fd8b570d761b0c5b98b6f1182191c28c866f147624fc5558dee9bf72dac5ad8dff01860f946fd8ded820237b26ffc221074d37f646a8b8a9bf71a6c097812d008607945b786bd16f537e65c58df9081a100c5ad822d16bd37e65c182210ec6031c49a8a7d1716370c5ad822d16be365c5628df311fe24645bd8df7122e2e1a6fbc84f1beb1c3c4794df381460284041808109da231c25a4deb86ee0efa6e1c0a3013e0aa415982530f661f5c6488b8699fb188c4404a71920e188c4444a3d87f60aca50fc483092a13ac22e8b6692f721743d449498ca2323249cc485077d031e0638b8a9267202c47547ab8dfe1dee325864d190d1de63b188130a361df2063c7ab16b608b45af8aad14e228f411080c70ef21a6c3bd8b730d6e1acc35d8b6f16f62d5c3e28043171e0e9c06183a308da2dac1f281e5026625ec49c8a1f0a9a15aa492c9df158625d23bdc8c10c8e19bc06183a68ef32e0c3b188db11ba0fc45b189250ef61df43e28b6f0d6e2dcc32387788ef722d43bd4925814a028c405880d1b851dee2048b5708062dac1f88b6307a21a6c080877916e61adc3598b6f16f6010c0f2813112ea24fc523870f0d251de65c187630d36230433780c31bd60ea23bbc463171d031e3d58b5b045a2d7c112822b155a28f41108b830ec61a6c58a8ad3012a018456b877b0eee2dbc35b86bd0d862dcc5bd8b570a36144c32380c70cda1bfc02f8949124a248c00380a701da0e9c1f88b6306f622fa063cb1515a6025406380cd190d1dde3bc877b0a161eac5ad822d16be08945568a8904422e0c3b1869b162a2b4c05280a30a32145c2878b730d661aec5bd8b5700861ddc5c38cfd07a2) (ReplayFast.packedGroup 6 0x1a7c70b4ab58f6a35c200dcb0b00352abe57b8aae955b2bbc5564aab95ce2aaa552cb1315492a6e57f8a9a952b2c3c54a4a6d960e29b2530caf314c1296e5718a5a94b32b6c52c4a5596062952529cadf14a5293e5758a4e94632bec5184ab3893e34fa517cad7145d28ae56a8a2a8073009c01c402f95a200ba4fec01d13f92ac60158f1e81270c8c7b74051804e0142026c0270099013e013804e808f025c0234045812e0112024c0970091011e0188046808b00c4022404980620122009c013012500460088092801f003c049401b9696006a557cb3700352ab6597801a95572c9c00d4aa596a6006a54dcb3f00352a565a7801a94db2d1c00d4a619666006a52dcb230035296658d801a94ab2d0c00d4a53963e006a527cb2b003528c659d801a945f2c6400d4a2b962e006a044c0890035021e043801a807f00fc00d403d807a006a01cc039003500be017801a93fb2b3c00d408b8116006a01dc03b0035017e4fe805e800f27f400349bf93fa26fa4a3c9fd128d25be4fe896e80ff298403f492f94c224ba514ca611455253e54d894e92632a6c498492d953624b2512ca9b1451272e54d89ca93172adc4c5492b956e24aa4f6cab713d9267e55b899e92d72adc4b54945956e2512507cabd1529283655e8a5a94172af451249b7957a26da4dacabb1369268e55d89a292e32aec4b8499b9572266a4c6cab91319257655c895c94132afc55645d7957e175a4c7cabf131d259e55f896681732afc05c49f5957e29524f8cabf13e12666561899893a32b0c529432194120c8217aca0905e906fe50481be833728240cd495b9412256a4e7ca0913e925fe504897e8bfb29b42fe496594da25924a9ca6d12a527165368a58938729b45274501954a14024c4caa51311085e5528216917f2ad445f49c1956622fa4cdcaaf117d266655588be93232ac445f45fd946217f22ebca2f0bad14065078500931f282c280498d941a14021c0c9d10701262e4e783808643271419042f593860bd24c4c9c105e9085e4cd821692cf266410b41bf932206fa4b2c98f037d258e4c681be8337262c0cd49619312066a05cc961017125764b180b892b7259c05c495392ca02e203fc95d00fd253e4ad807e80bf254c02f494d929a017a498c94f00bd001e4988006925f24bc003492d925a001a495c92b000d370e3238dc29a1323046844f778ec6336270fc7c51c3d3a963b08ea49b771edc6dd4cbd806632f265ac0351969385e4608e169247008c4914d999062366274ac6b71d29379e1f08de69a971da46a54f2788223c9a776c7b51dd93c4e2088f129b531ee46d44d95922636523bcc8c10ef10d3e04d834e869b026c1a6435181360d420f3c09903cd07a604c81e881ab008406a434b81360d2a118c023046108ce0118232821700cc0854267806a099a28fc0250a3d33560128cd48a3b009428e4625813a1892023c01f008d011600f80448c5302743144627813a189a024c01f0091034e01080d29e3f0be478f4f75921a3ca27b9c4031b2d3dbe0518f6e9e070ffc7814ce9921a33a275fc0a51d7d190e05286428ab700fc2ad4557807e155a2acc03f0ab114ee016853a80a300e40284645814a191231ec0a50c79190605286408c7f029431f40eb805203aa077c02901dd03b601480ec81e300a4078436781460d9a1b2c0a306c90dae051836a86db028c1b641fd814207f2101c0a10405013601c804c840b0284102404f8072013a66bc2e119ad07fe05081fe822b00ec08a41178076045a08dc03b0235046601d811884eb00f413a411d8076047229bc02d0a6d03ce01480f286d3028c1b4425180560942100c0a1040109ce01e827284ef00f413b4271807a09c229ec02d0a7914e601685388a7f00b429f424f8056093a125c02b04950936015824c849300ac1244efd81423bf2790c0291e413aa62ed8ea888f700b423d4f71846e090416e49238ec21dac3b680070466248c55d899c9edf0bdc1b44f6d8d862e727b5c1e507c213127b4c04b02a53d9e2da86e69ecb1d6c3aa81fb0d913d8e56088f49ec307d42774f5f8c22180c4574f5d915218144584f5b87ae3292546caa515193d6602581549eaf1ff437749d79572275a7aac71718552a2655f8a889ea706742744f518e1e3cc27a7c2c9066d3d3629887989e9720a440085db0f213d260e684389dd73bac61a4f47904620940374f4585a210da4aac95500fd3d0e17e82dc9c8b153472245218ada15bc27985209e830c7c18e83bc9e7f127479ec71511ed3cee0cb839492a3017c53089509e731c5c32786909e6f22e43be4f358ea222c2551c8a90bc222ba534caa3154a29a2799c1c709d93cc61b7810107ae0f0470d86969dd73bac3428c369e5f1d846174927924e001a494c34b00be24a44e44a15956e2852796c2d7086d3cae45e8e1094272af45094f2988ba2392793c7db1e4b1b0c46f4f23901a30c2790c0bd033e03c278fc21b049d3c76025814a9e3718542a0858c9e33087421b4f179582220a78ac73511113c4e02586c302a53c460808b9c9e1f33b47084f0d85f210da785c2630eda1ea2784c85d11e53c1e16c84369e0b149c3c84f03848a365a780c45709d13bfe3bf88830f52088419c825305513be62a08ef89dfb07040ce81fe9df707cc0bd81d49de73bcc3d34ef98c2a161a77bc2b5087d))) (q (q (ReplayFast.packedGroup 6 0x3fca7fac6230ad93fce24a8f851fe62fb220dc41b03ce0f8c74e4ff395ce2d8c7f14abf813a026439f44218842120c55f4ff196ee004c007801114613f0e53586911f861cda7f7c34915853fae28f8fe7800e285a7e1c4fd0cda19a4064855f0b963f9a6cdc9e907792afe7d88d9b1f86318c47b8ac7158a2b2c51f8a4b14d6312c6208c530c9e1a443498c3513ea33ac379866d0db619a439b873b031e02a427c85c5013a00dc55f8761175a3f761b88a089b373ec45fe8bf915d22ca45ff8bc917f61bcc34e88f71b3619245638d0713ea292c7628df90dba144c06880c91fd53f0e7d88fc3185e30ac5e788f70c9e3eca7e4cfd3158d3f0e7d886471f9230e461d8af916722dd45dc8bd111ee1a741168ac51f863f027e4c6471f922c045a08c4517aa1bcc34e837111ee2b1c5628acb147e292c4cd89f514d619a46fc869109fa1b6c39b85c50abe03247f34fc98c8e3f2434e8fdd17a53f263238fc9175a2f4c5708b2116ba23dc3798ac7158a2b2c51f8a4b13ea29ac3348df90d221a4c36d873b0a36144c0c780a9157d3f2647b86471f673f2456244219f663ec42108bfd17f22ba45948b6517fe2f245fd86f30c921a746cd8d0713ea19a46fc86dd0db6144c06880c91fd6270c6de8acb14c623dc479873b036217d418f8fed9f6a058a7f5c6930ec206cc504816306e63ad649589849b372fe45fe869d17f619243798b65165229245328ac50d221a4c39b873b11ee23cc2f581af063e257c4a78a39130e366c36e8a57147e3ad4334855d0a36214c3134d9b835e02c40c38162931320544c444219f62366c5e78bad17a62f545708b2116ba2f4437986490d3a3fac68389f50cd21b7436d851b0a26057c0ae8161157e1a444e18acb11ee23cc24b84210bea31c45048767124d2afe6a885f10ec228241be892b144e25343dc85a1102a2afa7f5cac51fd33ddc7f2c8c7178d366e1b88fb11b3630bc615864f118e3f6c5f24fe391c6239c2388c7c9f73231c5f24d9b86e23ec46cd8b0116822df46228c3b0de6193c34e8fe31a0e27d450486691bf21b7436d84f7019e03240af85c51f723f947f3c51f14221db46464fb9938636f45658a6311ee125c2458fb89fcb1a4434985f10abe1cdc5318d0111ee3ddc24b8e9e9fc72b147f0cf771f8f231c5f54d9b86e23ec47e386491b363eec5628f771fbf231c5d74d9b8c923ec46cd8fdd86e21a744638be91fb71d847eccf771faf28245624d9b8c923ec46cd8fc9158a3ddc7eac8c717d13f4665f85090bc6238a7e6c80b11c5366e32483710de63f345248a650d261cdc39d83b1035e3f441ea83df07c6366c36e8a571fa71d844cd4d9b835e05740b081e71b36042a7e8c761013a08b432483711336270445f8a571a2a277436e86db1bf22c6474e815d0b86033c22481e71f9f24c44cb4fcd8c923f227e5c1e70b4228944cb4fc986e23eea7e3cfb118722ee47e38fc387aa3f0a7e3c647045a1a745ba8b3915f23f045628fc59eee3f0e4638be69f830dc46838d5514120e5c74e87650ece03440648449191a37547dfc6fd0a3619a27dec5a11256289a7ddc76114113ece6318fb1186a2c346258bc3169a314c6208c0518c22f6c379864906e23edc7d98ac7158a2b2c51f899b13ea29ac7dd8df89f6730147db8c1706e21bcc1168b89169a2e2c5878b0d1f263ecc1e883f51752033c1cb8d0d1bf13eee3b287670dba1cec0558189019e32340af899303cd3ece7db83710c921bcc11688f711e6126424b8fb307c63ee45338a65147e292c4cd89f50cda1a443b287670dba02ac2fc8c729f73192437987370e76355c4a7899703ce061c0c786dd0cda28fc52b4fb391ee3ee45338a6513ae27d47d98e9c9f7323dc24b849906e21cdc39d8d5703ae31c42748a0b0882345c74e85c113a627444cc86db0eca1d8c2d04fb789162c6469288f69f6b260c6384fb388361b7258cc44316313ec6387871718713ebe1bb83bc9f5b180c306858c9f572ecc3e18c149f530b646c14fa7961a312c5a68b8918ba2ea439d873703c2076c7d2c6210c36255a7d1c5770af622aa7d0c0e908d60e927cfc1010d2d3e7628286ee9f37071c0ff4f99908201bc7cbc5350f2d3e561978333043d3e4e5f88f7718093e4616c8f4710053e3e7a388009f1b02443048809162e0b6a7c5c60d0c1214227c4c1d102353e1e306855a92f71da44bd4f7b9dc63dea7c2c48b092a2f82771c8f71eee3b8a7c1cf7717de380c5f64f81909a1fc27bfc1cd02fd3df604280810e553dee5fa8d3d17bd3de63b1877c9d8300ac7604f77892a23da7b7c61110e63c7e046872a8e5300ac01483a68e4f1ca404787269c2f022c043872a9b77223c44a8800822f074408b4da59c360f026b8cc4b17521abc6134d3f83a204725a9c84d188d2d3e3e18c5280a3027c0284b4b96962ebc1ed8b9096970f941ec8b94968f2c3c5c5806e9687039433c4b3f973e04045f34b3b86ce0c0c17b8802966f14142948b26964700545914b3398961a945d44b2f80d605fa595c68d07812c9e4008b1710912b3e10d8ace9647038458fc3a7074a0c141254b1b8b6e16bc29c867696330dc41ef822d07252c5e40082fd10112c4e0f283e509952b3e17c824895870ddc24283d904be0ef46a384c2957f08ac66d4abd91823dda55dc8c11b752ae64898da4956f) (ReplayFast.packedGroup 6 0x2f47bf4eab86123a8433c867d0d6e178c29c806f0a0a3aaa840c25f1c5141fe28c8bcca0fb213c63c507b939e2b3283cc7c910a6312283bc22d1f811fb6379864906e21aac3f68dcf044608a451d8d0713a2266453286dd0db61cdc0ae816109fe170c64350758dfe1bf46495073872e22e432f8782a0e3214c63c4d0f844608a43bd47ed819e343c6e7433b89fe2b144fa8acd1b6e1dc42cb859b0fda249c6468dd518e21124114833b05e941be27f8fb70ec61d9c4938007132a28b40f3873d0b8617a42d0506d8c961934646461d8dfa1872835d02717c1320e64181e6a0d3188c35787369b9f1aac6e75067a0c22824832c6571255418e16389bb12d939f640686231cf938ee6a88d550f0638ec1cb425584aa2552830c76f0caa282210bccb706e21da450486570caa417c3d4886112b224ac1618223042d417e12e825918e5417637a861d8c3a1cda82dc7950f220c1c12450599b6a18f282bcbc32036317282ac3490985414e1a48b12a0a3097c4bd504f8cae19540af8c72a09b0d24443504b98ae188c6114fe993361b6c36e90230ed6170c2f4815d0b42288c6ea44218042008c1cb42159f6210843b982151fd230dc6218c4d17ba2d4458886f306e23f0c7bb8bf32093231c6304fc38d3a191c5638acb147e292c7e1899aa08f231c5f94fe99fd22f6c7d88fe9206e31041b8864f20463162822ca6b0e6d410e6db8424a07b214c6b18e2c9fd31dcc7d89037207a2f5c5e78bd317a2191c34e86f31fd22b1c5628acb147e292c4fa8a6b0cda19a434886930db61b7439b873b015213cc2cb815d0abe048428f80d312de285a81ed0371f6240f41b88c2b187a41063239022a07f08843ca503d86e240dc7d8864f20462efc81dd0272073231c5f65037904e238a81ad035185a1a7c60f50358d3a1a8c60d50338c8e39aa818cced11e5404e7358c1e842b10847d89013042a2f74817cbc5205b231c8138bf2a05735a47b59029927a2b32813cf77092a0f5412f90249ffb39ac61442159f6208545d68bd31ffa2f42812ce251f5d3ff63278ffd1796122c6b48ac713c6231c5e3825f06ee0f641de4ffd96be2b8c7f18bd7118e2f1c1bb90228837153474442159f62105c1b88215177630e4327841b181e122c22183df11ee2b1c56689d7127a3a747658221202d106e5bd8aff1fc6408c62342159f62106c34d86a30d4a085460e8ff38a6619da10ac3710cb2193c7fe8ff30916110c6b48ac7158a2b344eb899b13e224f42128427042a05740b0902511be0f442618395061e0b8406a896d13761da416350258f921f3c6128bb520370d241ef84c29fe70dc44638ff3158e278c5d98f8509fa2f827fed02320363ff43e7901d881e237a20dcfb1083513f61ea8ca288370dc432c841b177213f4606848b07be110c6b48fc5958e2b1456689d713e224f45bbc395084e3dac2628187015606b40b280d515f725ac4c244fd96ee2bec7f18c3d1f8a2b1c7109023117213f2753c495077d13f65dc885d09fa40746a587a704be1efc5f38ea707ee237a80ecb770a82153460e8ea7203913f63d987cf0f4e153460e441b86e21964327841b15ba2c748128bb30916110c6b48ac7158a2b344eb8a4b133627c449e86910d2610942138f6b09fa08540af815d02c23234496896912e6035408583d30729409656f8b5b1fc62efc811c76910ba40865048ff7958a23ca20dc64f06e2196420d848b07be110c6b48ac7158a2b344eb8a4b133627c449e8e9d072a1a4434984271ed6008c11180a9006e13f40ae8fda8837106c7fb501f9c222fba20dc76908354076299901c9fef193c7fb8ac714961a442a0854d203e302460985330f9e209c3c8501fa0361adc67b85330f9e407646f858b081e013280dcc2315e62dbc7f14ff79fee23da20dc64f06e2196470c8a09133227045248a65158a274c4e2869311ee23cc1d8841b0442217480b885318ae30545c38b0b1fc5405e41890158f921e4a809cc6117b62f0c7d890172026312c6208acd127a40544f88d5506e219645868b4d2036122c1ef84431ed60e5421384251d3a130c0ae8161041608a419e80d512d226d4646876f058d406e60b87692011402e072867e9fc314b428444219f62108462a8bbd17aa30ec1b8864f18a63f845638acd13ae278c4cd893d2016304424583df08863a74261827b077a3f1a805cb0316fe3f8c7e4c769189d108620b84211f9231845ed8fb12016405e80b8c40a033126424b8956a02f0dc43278a09202b2b14809c8f70916305c808cb8b161e403e8048e03201b354c62e500b9f622f0c7db8c170ec640265878b8b1fc631627e4cfb10cb23f2457c8b3915f62ee45bb8bd118863edc1168371181a3f8c61e87631f8a2b1c4eb89e31336194432988c717ce12541ea83bd077e3a741cb82570202112c7edc0d5125a25b27e4c64f1f922f741b888c71fb62fca7e4c64f1f921d844638bc71fe6401e1bb8fd69f93193c1b888c71f923fce47b88f310ba3fca4c4c22b088a0d0c15e89889e2b239c4718441101620845ec87c306923c542635005918e12b2801c4951fc940060b08c869fff2b1447b4ffd974a2d5c7fdcadb1fc53fe64b5894c883706e455f8037092e23cc2fc894f12aa25b44cb8ff90dba1cec0ae841a9ff30dc437b86f51baa11241cc8e9d01520f8c06a4ff7918e)) (q (ReplayFast.packedGroup 6 0x3e0e4638f82a13b42a46a94fc1901635141b88ac7158a2b2c53989d714d610841cb87b90efe1e0445c87630cc62afc7e08ad118fa2d12478c3e904fa018c1b890bb0e0a23c484e89f311ce42fe220842702ae1baa85dc3e900c6427456390bca16b14643c0407795de353c63e90b480c708b485d8077045a105c85e870500c642fc471406380c2018c23b88e6a17f42e47324ce582ca339416350bd882e3df64638f7a80ef08b485d8f7d09321c5403b50bb91c642de85c90b716fe3a0c4138e8d170d42e6581882710622c1c4278b0aa16f35146a68d5318fa424e628884f189d3df636690930e0a1c4c7be5093959a24f456289f1158e424c83550b59826213c60a506b918e41aa84ec9d7213909f6387827c9efb3df424590b49efb2b1c4eb9099045a1b344718f7d216b2bbc5b58e649efb2b3449e8443098a130c04c83491efa2d044188b48a167231c5f0427d87d223cc56389d7216209f484e849911e62b1c1b88ac513e2278c116807711ce110421381b3077e231c5b190aa80ef088c1168acd127a1e6c03b8071158e275c858909906e210845658a6b158a27c460890b3104e20c44738c13182a11046c98395084e03240d6892b129a1bf4310873ca1672b3449e879b158a27c456389e306e22394463844117c2109c0d983bea16311241148e9c84fb0fa44798ac713ae09f424a90a7143e4274857c22d215b231c85550a9918e2b9a853c8c71f0909f636683e911e62b1c56289f1159a24f484989d721320dc421088e708823a741ca8427045a088c06480cf02ca26144c390ad08e209f458a8b7f1256238c6c98827170509f61168ac713ae42641b88421159239e413e90a72152238a13ec22d04422b1c4eb909906e210840168ad5160624c437e827d0f2d429e85388e2a15b0dc45b48b2d12621bf47e150a98f66353c6a68d311746103c792427d958e275c84c83710842278c11690a904fa231c7d790ab97d62b9c6a650a9959239e48538ad11f85429e4058d4f1a9a2d045be8c51212b220c440833f1f49424e4eb909906e210844f1848b0886130c74e8395084e109419e834304f6088c06481651f5e26144c389bb058e364c4958fb5918e2c926c9c64b0ede266a1f4c70f07d127b60678f6b139735641ca4593859e200a1f4c3e913da2ecc24588f7213e2b3449e8ac513e22b1c4eb844309162c7456e8b590d9a3a743cd89cb0b2527b656f8b5b1aa62f044278fb48857122c2c988f687d32b7c5ad837111e62b1c56289d713e210ac24c83e90892272c2128e9d057a427c5df8fe317650fa656f8b5b212a427c5d98d4d1aa62ef45e087b516b62b7c4798ac7158a27c42158499212a427c5d98d53178235345de8079159239e44f189d715ba2d641b8900f2136109c21281590366424c6ea894d0732364c4da89ed019e0b1c1f4820d078942963238692a12b10ac24c88f3159a24f456f8b5b0f362ecc6a68d53177a2f043da88f3158e275c84c8ac91cf20dc4849909c8f37110c0ee84c4885723cc5648e79158a27c456389d706e21b343cd805b0892238c4e58e9d07320f4406480cf172210ac15e9095177e1ecc413882111be1b0c698442b885610940b28495091626144f683e8a12b202c17082bd11062efc4108bc09397112456f8b5b06e208bc1718bbd084a35342458bb28f3723cc5638a4b06e242543d989cb07a2237c34d864713361e6c34849cb963a2b7c56e8b5b16b21b342c98bb31a9a354c5de85d78f6a2f022c9cac713ae4264566893d158a27c41b8848b08863df42618427084a3a741ca807d0156082c0b28985130e267c49589cb126208cc289834d0dfa164c40b86210bad42564798ac715be2d6c1b89095213e2ecc6a68bbd21471d84850c6471335427e1e98fdea12b23cc56389d72132425484ece9d21371104473509986e2112c84bc0d1072942565648e79158a27c456389d714e62c7456e8b5906e21b348498bb30916110c7be8395084e109403e80c9041605944c28987133e26ec49882330ef20b1a849cb1d15be2b745ad8b591a9a354c5de8bc1044e403c6ea906d13361d8c7dacfe3177d3df6566893d158a27c456389d706e2122c2218427084a0e5426180ab02ca0c3c7da4edf842a3df476f8c60a123004c007803ca11f1fcc2e487f6a11b260c4db82c7085602ac0b25083808615ba76fcedf1869403e40b8621110125ae1b8848b088625aa76fcea117863b7c1ef8b8b182e40247328d4d1aa61c146298c5d045a2d3c6c94edf9786238c7509083201e1c145c58edea117209c754500f91ee122c60b8ea11716403a844c22d0f01420e47384411d421b345638b7713ae305c74e8b8b1a9a08b4629502f88e2345c65f85e30dde420c33e4f7d842a3df4387902e96ef2b3449e8ac513e22b1c4eb83710916110c5bb4fc580be297c3814f7d9efa3f145db496b872a109c2618f6b098a02ac0c3833d01aa25ac4ac4fc58e1e3f12732c8e71cca238a7e2caf716e60dc43669089185e3534605848b08860f7c7e288f6a1132bdc5b9822d1f6e302c6a98c330f86364c7f18c309efb0dc420b8f7d1d57239c47183091d423b7c7558827107601bc0d081a70dde19f4843c6091d513df647388e30612110420b80611efa11dc3758a1f02ae35a4842d07b084d3aae47388e306123a8476f8eab034e01bc65f86ef2107) (ReplayFast.packedGroup 6 0x2b2473c8a4b1c3a43ac39f81af0d2d445e35c86791fe6030c7458c52a22b0f7c5bb51138d4644463118e2b03261cfa875d09521d63cee2ea8fc49c3b2b2c5358ac713ae0dc42258f3b1c3a0e5280bc06321de19643668bc307c62ddc60b8911158e275c8588ddd023e3a845658a6b159239e456289f114e62ccc8889016a21f1254652501798ba42c45c48b4d17162c341b887bd10a6443c84a880b11d6110468b84270b82405a888cc5d023e2e24586807903b63e9c39f86211f89443e62e8b89169a2e2c58686590932125c7d38fc50b8217442ea8d17212a4224475884f18a6209c62c510d8c3e203c440510b82ba1b72884c6dd0b8e1b8a883c1cd0ddd44160f38997929e265a881c73f0b9a1cea880c19f017a03aa87fc37108863dac21389f114013fd601b80311fea2cc21dacea10cee19e437586e70186067c05e817f0a0a176c1ca808f010211041da85ba9e770dc479d50efa1de312a87ec6f3188143ee41388ea9e77112c79d50f9a0ea31c287bc9b7058d43d61118396a1e7209c3cb4ddd86e2112c6ee49ed86e227b2878ccb70f5d43be031870f11e623dc2458c61182e244485f50ed8932125c63850eb8e761cdc0f385cf1f9d3a9e1bb8ea6a1d3176431e50e783ca1312872cb5f001e004c0088a5aa1c7048439d4fcb89fe1cec39b81e70bd2264c7e5877119193f2e334873b0e6e172c7e550e1836602c40b250df8ec21ee43c150dd8022294a86dc0111529381e1d884211c0e2b927fccff901a9436605486530d2526564ca8c7103ce185c39f50d78042007c6b3812ea19b14cc3cc50c98446321a863c65301621a4a817c52d0ced405e1b890b1072a24c4055898702c940460688398a0070dc484c83950192059278ac64d019219b26d8ccb7132134ee3b08e1e91e31c7c69d422b8e3e36c46c442158e2623c2031c417042a018c5af8bdd04562f3c7558bda8507238c473902f1cc908ae5ee8bd3175a2f6c80190cd17aa08ac3dc82831c7f43245e5428396be2b8c4718d531fc6202c5ec8bd7109e23d45638ac914e639e480b8283110508ae34e86470f721c3c47b8ac714e6278c5648e79218e2f2c566893d159629ac5628a8916ba2c845708e3f2022089411590d717b20d2442d884f098613245eb844703ba3c547d28736a1af238c5398b5d16422d7c5708ae3101620846a78bd7030a1d8c3bc877d1336375428990d4a02340448684e3f8c8e2f2c5398e3f17b24044112822b11c629cc5ae8b2116be2b84571880b1042353c5eb81850ec61de43f88dd50efa266c27a90d586fe323271fc3491c7e3ba2808c8e31016208480850d38ec62f5a863cb5f15c6238c6a98fe3202e202c5ec8bd7109e431c44150d190a62f62867cbd7109e2f62866cb5f15c635345e590c92199431e13d90c6a19b2d7c5718d4d11ce11045e58bd30e1e23dc566893d09860d245ec90cb9062238a864c3d91fc9431e7d78fe4a18b282c63850798ece1d94493501796be2b8c6a68bd511c63f8c40590119cc22f5a5a9c70f2149018e10a841700c631345bd8b53185a3aac6254b5397762de457e8b3d0d9a105c8088c0f0916110c1ef8c4b13de2c6474e8c4504422d4c47a8acd127a405c7654b53a0f21e4c413883116a631224f7c3df0886122c1b889d313b635544f78d011a2a2804213842511ea23dc26284c3036e0c642fd81870686255463889931baa260c0f48165019e1a843298df90ba219ba808cb7b15fe0dc46a68c45045a354c4718fe31892202c62387c30ec61dfc53786471331018e0319010a18741d46e790b78c961934493502590a6097c81288f4a15f24ac0d9898502c940465e28c611dbf1c3c81640639dbe018c10a49ed888627b25a3ca431bf1196e4cc8a6f0efd018e0318bc30cb6018c1ef8c1706e22d1c8088ac5201b42745c58b0f0c8e42dc5044fc18a3219ba5a3cb8b161e1c14732465b80c63f0432d8bc28cbf025c04d82928cb7196432d84830932125424b8c6317162c3c857865f0e1e23cc5a3885920192d1e857909d17122d341b88955168e274c3238761133143064cc90b79fc61d8c62c4b4797e22e245868371213242c474e83971baa110406785c117520fd427484e703ea2d1c18188e28cb742748578371216e196c47a8b8b161e354c85fc85318b9196e5638ac513ae0e5c32d8fbaa16f42bc32f8d68863b0c5418e828c8cbf42745c48b4d161a0dc45638ac514e6275c83b83971172197c7e68784a15f08b484e50a995aa02546a68b7ca13b2c3c5c58d4d18a540e685f88e88a23192c28886689f83018c5e1870f0d9a1e8447b89bb8916305a478cd570e6d1e8660b83e9958e275c858909906e21084566893d158a27c424584430f36130c21384251d3a0e5419e820b019205945a68289930a261c49589bb1b260b1a031c3e900c60f541ef90b30e1e0f4420b8df306e20fa414483d511e2238c85b827d14de36f434e86470d221e844cc48f187aa42ba144c70f07aa0f8c471880b07a223cc5638ac914e6275c5258e7911ce11041448399018623c404f80a116ae052c0aa80f50d364292144c3d5045a0a241418883215a2dfc6858b8691e342b413ec80b1a8a1ee43bf8763215231f481c406387d209f403188f10e1e238c85b8fc1143e239c47b8441158e275c74e4fc187d2238c7e08f77213a3e0c85dd0a91fc5)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6c171842a850f1c3c32c807700c601f45e2890d1766122c4848bc1163a2b7447b8ac7158a2b344eb893d202e0a1c5dc8fdf06e2110c24589f1084e05840ae842507a638a474e8395062e08341718cfa850f1964366909f16ed01de03e806300ee0a1c76f433b81ea4292144c6470d210a1e1b8890d12120a241da82870916110c1ef83490986280c50089ff13ae27c468083951d3a42c421388f711ea19cc0c48223036e1c2442d884f16722dd48468c70850f0dc46058c0d15da2da459687090c921bcc2908ac7158a2b2c51f899b13ea29ac6e78e8b0db61b74716859102c2057c604833b20de304c60888270f9e0a1c40345218e1242f21dac371186630fc5a48b09170a305429087090c921bcc2458443158a3edc4f889f518a210946db86db056a315c2c88827100d0a2636683b5158e2b1456689f1127a0a247be870f20d50a264eb837118662d245848c150916110c1ef879b09860e5474e8427084a42c419e80ab04460a2480143b5876a1c3c72843b5982a122c6b4407780fa01dc1da8c430e1240b2690c9d114c5320e1f18ddd2162324a1dac65900fa018c4868909076a320c5638ac5159a275c49e8d211bae3df62458f3b8886406a6ebc90d181a1c248354d2193e20dc461f8b4916123054245844307be131426183951d3a109c21290b103c60cf4055822319f703544b489b5191a41841634c839906122c7d888f69907018c03e890d082e30343848f7c8a4330fc5238c1489fb122c47b43b580c601f4484890d023e0ed4566893d202e2dac60a804d10a62b3449e9017181a1c2460a8b6907c62b1c4eb90b11bba0dc421084fd18121abc3e3852089fb2b3449e9017158a0f8c1b886b709fa1ecc3e78d2089fb2b3449e9017182a2b2473c8ac714e613f467d880b19053486608822d0ec238ea67dc8810c2a163c285853319f5320e566893d202e0f8c56389d71aee30441168dfb1d39285639f905d03b6255a27ecc150f863044299858f0f22162c2f086010c810ed61f18909121a429c1b888f711ea19cc384871516722dd46068c3f0886405c87f885b1406253c4eb89871bba0e54062816480ef01f41b88c8300ee35a456389e3118e13f45f9407799061b3403e865906e2018c486890900ee23d45638ac9159644544eb89e31cf229ac60a8a15076a2e6435d86790186231c5f083d5077a0e5c1ca827b088224cc4414cfba11230421daca1516d22bb4366865906e2105c1f18ddd21620ed435b8c090e1e188c7158f3b11010ed61f1811f0cf219dc1da80c322020e5c1ca86ef045a11043048c11211623aa03bc06300fa2434366865906e233ec4638d69158e44544eb8b6b17322f8435d83d50cf2030c072839500ee37ea67dc06300fa24244868cfb1a1f214c60a4cfb8d9a196488a90ff11ee055c6eb4c8380c601f424a9047121a429a50ac7c70f8627566048c1112d71adc7f947ed8c0e16ea3d0d1070dcd048640f879080fb312c877807d1786318409083df07c61c3c61a8c63182e2d345868acb14d62b144fa8ac7147e0dc43d08c410c921bcc5048e8b0db61b7478a815f1f951e865c58b0f158e292c56286470d222824811854d0ec231646138c53104e43ec68b85310b5e19763cb83e9959e201a143cacf0f25048603e806321de30d45c48b4d161a31845e18acb14d62b144fa8ac713ae0dc485890990242348462086490de61fb450486db0dba16440b0815f067641bc62c8c53104e201c4008acf0f26223c49084b71905048603190ef00fa31843878bc3186a1b343d0891118ba318c1b88ac713ae426409083e921622e245a68b0d159629ac56289f11496191c34890a520ee408c2a98a1518a6316437e907521f63754876844113024384213412197122d345868acb14d62b1c4eb8a3f019e1aac1ca8397088208b40908c53050e408c87d8c58850f343c32e86210e6d0486335866f0dfa343a03ec70f21de2b2473c8ac713ae0dc40318cfb178631846208121175201f41ef8c17122231747d387bd10a6112411483450732221c44180c30c4620646138c530d72275203ecb89169a318432c8acd127a2b144f88ac71c42275c1b890b11f4e244460b848b08861e6c4b58427084a130c74e839500fa05740b08223050e09ec06a897b20c53e9e5c48b4d161a31845648e79158a27d44f8892118ba12dc3de88530c9e408c5048e8b190631643b0876d0ed61bd46298dd512a243ec6468a97103611040b090950932109a641cacb14d62b144fa8ac714123a2c36e8fe90eda1dac0b0815f19061cf2745c6f72215285639d8737035e079c3108fce824331045e18acd127a2b1c4eb837100c60f8c6ee90b1202e305c4888c5d10a631743de811f17122d345868ac91cf22b1c5258ac51666193c3498a0901f603fc3b6876b0242323419f8dd50c42221a290c3e30cb22b2c5358ac7143a275c021862320ba420c4a6850b142a19f429080c31d15048662e83e3023e2e245a68b0d159629ac56389d71f4e3e9437a873f1baa048487a8c8ca02f122c70ec4431ed533ee630806321de19643668bc3222a305c4888c5d202e2ea45648e79158e388453987bd10a6387467d8c270c461534443827f0f5d33ee35c86771fe6142c67d8c529c3b1ef45d48b89169a2c343668659158e275c1b89117184e188c2a686a3158e275c8588acb14d6) (ReplayFast.packedGroup 6 0x31ca816d02711ce08b42208e9c8cbf125438f872106e2125c63c884f204e08b43e188e708823a744ec89d31362320432f9127077e31c4345810720f22662813cb031fc6313a765d05715ce238c47387550bc2345a6cac919118e415c3b98d9507aa42aa6cac919118e415c1b88d95158e275c2108e1f93c61dcc390871f21522c1c8558495077e3ebc019868b020e096c12b89591d96266a6cac919118e415c55cc773160e213c63c90aa85eb24641b88b8716163f8c62b82f50d821acc35e8ba7186630941f18d4d11ce314422087631c3d0bd648c8b0b170e3f8c62b8371082e231c5f7849505ea31443b1885d21de3f5c47a42f58e0a36545858b871571085e1fa821705e93b060218647019e0f8c1b88a3f12f2275c4cd866f025e0e5c6ee90b10a2a13dc07d90c885eb3b0417a4f838eb21d7c301863e9d8341ac1ef90ea9cdb388452586a720ed0bd660a848b08860f7c47b8ac7159a275c4f1893d1d3a130c13d8faf2115085e1fa806321c640b489482171a620bd47c18ac714e60bd4463903b1d8223a61168e6c85eb44a448c8371204e2b1c4eb88e905ea3f8a474c9d706e22bcc581822d11d21b043598adb15ee0f8c71948e9845a2b54568801d13ae29cc46390c115ce445c66e83d511d1409e48c88f71eee287c85d4d0d9a1a19ba10bc91906e244b47c18ac713ae085c17ad0570d821acc5ab8b7321362dda10bcac91cf22b1c4eb912912320dc420b82171a9a3aac58388e711c635cc57b884f0882202c5bb888115b618540fd86c10ebd085e5638e21159a2b24562912d225239e44f88371118e44ac42782f5204e1ef4811876912f6406c5928be315ca2d845f38add20ce09748868217129a413c24c844b084d44b648c9036a253246435e90571a8a231c760822d0f8644a47f18e510ec22b1c539877f101a44ae8138beca253409c5734ec1a04e2faa6a2c9190d7a415c3e78ec11a8a2ae2871cc5f12322c2c5c38fe318ae0dc420b90ef2045422e4638bee87eb0fd45e14f659afe380a700c0c30cdd0fd61fa90bf06e2438a0dbc1b720a90fd61fa908b18ba31841b88063082e380461387c71ec9427665389909ecb2e2c58787050e2e310484e8283186a191c7b286151fc631644278763101a264473c8880a24f00c401a8b41224b08b41475123813a026c4434497892e448642d88f49a4f20ec693511f8cbe08b45be5119814202943ad4b07a1fe2c1c6a64e01984e1f1c88f8c53045a40247018763101a380288ac5150acd43fe88a8827005600b43cb50c1805200b433f8af6a0af0284052875e91d31d943b3911887eb415c845837100c6105c1fa8c6117162c3c382871718820a0c84e8c35045a191c47486bf17520f8c06783972182274a474c22d17162c3c6ca87590eaa07ec31a8ba91a2e0f8c06788e9072e31f44e98c590ec6266287bc03700661a52806c9551282011a7c9c76914110fd68458c5d18c2018c20b90ff175207ec1fa900d15890fd65c58b0f11ee23cc7018f930906212c62c83f509d213b42388c9706462cea806c063082e0dc487b900d1869447e3b9909ca23b189488dc05f14710bd62248229068a0af440882f4a0230dc42259010a2330dc48589099072e323c6ea51178a36205c84450f7a01243dc5628e02a22b33cc2388ab8a1ff018c1f18371082e214c4798ac7158a28fc4eb8a4b2162377487f510b8ec6441e406877ca1ff2e245a68b0d07c643dc61a80cf0d42374432390a5072e19bc50480fb044613dc2e88c86a1ef2e2c58786b120120a0c620864f14121d8c7f98c52a1df2c2c5c386470c9e30cc1418c3ea1170dc4031908b217e438e87790e318b943d637c8668a1df42fc62e8c1721d7122c82a90e7a05223da85fc3df182d415e4dd90bf11ea2b3449e9056a1c726ec5a68b89182e415c22181b7940628044ff89d713e234048588e9d084e06dc21250558886415285ec0cf0cdd429e3588ff2a0af305c2219056a117244c63050838d4641de2a690638f4e22e43484fa5868a222271fcac7159628fc5258a6b1bf2438c852406380ee2f4c0318bdd20c624344848bd90e1e38fa73dce7b11e938fe5d68bcb17a638fc24588f7159239e45d683491f4a1f1c3118853110d3e9624588f7159a24f45d68349099207742618445088e41bc5648e79158e26bc5ae8b2115c2214c3de88870c423e946498943008e0974148506f87ca0794264506380ee2f6a830c8191105406e3b682590f51400e2828fe98bb614e27e7d1010cf93f2e24590e69f4f15342b34945928a2532143c2870acd3b7e31085d311013b2e3b7892a8ce715144f6407d83c6065c39d407780c601f403b86731899265e4cb81e89d23275c1ca467397762de459e8371082e24344848c0f1892122c22183df1d96280c50089ff13ae27c468090b11d3a109c21288f7036f19cc47a8223036e0c64638884f21ed375e2ed86ee99f71e4c3cb87cf0a6d2dde1f18dc095bb219c2a58e911b1127b632886908a43292c34c43b5813a3e92143cdbd143101de03e806300ee2f141438bb70e1e0ed2215c3e113d90ed64868bb30886122c58e8add16b20dc447b8ac7158a27c44fa8425056a0ed45dc86490de6266c36d8db70b222efc40388270ec22ef21dacbb3163a2b745ac86cd213e0dc4221848b11ee2b144f88425159a24f456389d71d3a)) (q (ReplayFast.packedGroup 6 0xb401588d10f2a2c0c2a691998ec238628c3c00b00120034552890d15ce34c457f912d14b24546575849506ee1c3c8a8512d8052009c004840f02aa05440f7811ca13724340058009001a460c52d88c506ee44b456d918713c2355484d5187881e002c004800d092a0ddc013802b077e0ef407a8253230e463c26e82a9232f097c529518f921a239a896c90d00160024006918314b623141bb912d2137426c1ca512d892a0ddc4e98c81194934c60058009001a460c52d890d15d612541bb918f232a465c4628d310d82296408080cf11ce0efc22091909a63002c004800d2306296c8ca88c5231e34c452c912d14122784652512d80160024006876914da44b43b08b029a63103c69851978c8e4656006800b00122abc35990c0a3270efc8c8cd1f072934c601480271a61463e014802707a20f5c56d8b0f231b1b04698518b89ea167a8c4c9e907814546352915091d31f0c47451878052009c207814aa30b117421b5183805200ac23683a8a303115c21b517f909a1da468e517d86520d9a3cdc4890f3535ee42c8d7aa2f71c1c71551798992064426145cd8b9617347055177833213140c9818f1bf106660cc81951bf145d611390b6a2e70d047a0888285eb1c7c17a517186ae0cda8b7c91311cd45b613684a5079d45ae16b8802a2d3123c1de51678c76163a8b2d06d133a08c2686c519118a33741cb88b91a19458e3ad88d70ead45862a68e469c0b231432386a1019e3814708515f8d42399a8aec8211001456e6c5873aa2b31eb407f905ea2af146c2898c8699431a743238e111942373a8aac7691d11454e30486eea2a32b5c006800b001204041df89e713863844852864f155e3aac518514f838e08028a6c9050e1e3dea730c22f1cc1452e415882900dd4526204914781ce0e928a2c06b00d2211a8a1c69522833a1c3d6513f8a9a1efc02187ad1b2336442b6413184be04042a687bf00863b5c5268a51136225fc4f48291026212fc1e1513d8faa163a89dc5510aa631ca89cc47308ea01ba89bc9e9117d44d675588e72267238c23284670bc601ba85ec6470d4242f2898c1750ddd290e32386a1019e290c337512f8c761632895c5030ab544a631d875ea24f1a943868f9ea23329f43d450ef85fa10f2875c439087e0bec24050e388720bec21f50bb83821d5a856c317041a0b12855c439087a0cb47a150a9848a1e4a84fc7c30ec6213c3be909d9dd2354454f48e991861d8c84e88e8a11b22ec1c950778cf2440458d86eea0d7240c47c8ac11dd1419e47188e70612413c03785e10eaa1d7c26c9055838e07f2827c1a70cf140ee2e2851c99b3230466c502da13a1df2813cb7b0022003c54d50258ece0dcc4cd4c85844e32127fdc76706e62822760c03719263b027e0c4011b2d3b062fb81bd837a31c2734c3bf06360f0270fc6510a8a1a52703c0c506ea0e526e0c7d30096162a648c769192136563c5878d0bc9350e0088013007534c60fd8154990726644e9839696ef192436e4ab9817603aa4f7c3611159197e48788e687eb082c17182c685eb21642a48e68844725fc52841b786e2018c20b83f5036e2f145ad8adf1782242c111870505ea1a6c36086b30d7a2e445db8bb5019e191c38b8bb913de35347f18bbd177e14643b1866f1a2a270217ac7051216105c32f82f4941b0d04261465f8e0a242c56f8b5b06e23f8c4638bbf175e213c24a88f5158e278c50683bf07ae197a506c90b118e2ebc38281010cbf2e4412bc1fb0eb1088e1b882231766122c22188f7158e275c12b86c10d662e445db841987c2370212bc2231766427c1118bb30886122c1b888f7158a27c42138425158e275c58e83951d3a030c05582e30cf22edc32389231335088e1b8841712162b7c5ad8fe3177e408c323864f176e3aac5dc42178c8e2eda0dbc3f506e2018c10b825704462d445c68c5f1832122c22183df036d088e38284171216197c20c86bd044627be47188e71d8e0c2423b81a1034a1bb43ad85ff0c7d2766061867884470dc4390871f0e2e303459c8b750916110c1ef9055140628044ff89d713e2340474e83952162109c24b88f504460624638884f2119197e1b8872f16922c245c28c150886106436086b3174e30cc5bb871713dd10664858705082e0bd63ac88e311ce069413ec30908ed095e12b8c5f118e2fcc24a83d52049095e17a82570d7a197c698865f04ae1af435986c10d36246438283710e421c7c38b911908320f8c1ea8ba315b62e741168fe30c8e238c5d2827d0ec6427220cc72f1572213c20c89d913a6276c6538e791362340468a897d11d2448c8938497174630bc6108c71019e37448868a0d1a86064c380441986e2108420c8ac714e626bc4749127223e2e8c6178ec1184110661b88421109e125c47a8c83045a23a474e8a6f08322a1c6654c8396822df45d18c2f184231c46418ec11542443255cd027205a276c68a8ab91ff62e9255ccd951fc62bdc55c8af29b2b30c46118ab98c8e033c7e0465f84ae1b0448c83711b2a0f8c32f83ad092a381c38291191572387c5634d9596ae2b6c6a6465f8ee6246438291192159095e48c88c70cbe0f5448c88c71b2a095a765c7c311d1197e3828eca84af415c38283710e421c7c76584951c0e197c56389d713c60efc7d780330d16041c12d8257133640b43b1876f16fa) (ReplayFast.packedGroup 6 0x124c47d4ea18e1e1cda6e9c51b0a2632126ccc6350bc934c634a85f70d25343612e831d0f510cf6349833d02592c3e4898fe28333191c337822d1616144c1cb839111760dd40cc877f12560bcc4a64b0b844e0dcc1cb4b0387e60f3a57fc10102591f1606787c495ef1af48b34af38fae237a56dc7171c051f1646187c50a32344c56d4aef889a08bc1c84aeb8c9e1c1c3484ae798e21bec6494adf81fe2b7a571c15f091206fa56fc71921492b5e3278ad695b708b468688bb19b92b5e38b869295ab07940964ad19096200a52dcfcd0ef925de38b88f69277193c38386928e53191c504402b8c8e1a52014c6111001002658788c7001100760f9875680170c6c005400d841e08241c9400b8622130a004c00d0016002400e8a94804f0dec3268a08803b0074014802b004e2b8c338c8d5074d0cf60eb8dd2803b009c5718ae7001a002c004801d06ee293c19e8aa486872b1c08089e307850cf6014802b005b118c1d4401d804e2b8c52d8aef15ce00a4006800b001200ac00e8485149e0ea42318aa4803b00340058009154a00b400e8a5b15de0cf44828afe867b00b400e800d0012002c52d8aef067a240c00d433d961e009c5718029005600b400e800d0012002c1d3840714a623fc5738d3104be0ef44f28cb712f629b4095c82111c5019e3508e10805b009c57183d10e5100760138ae314b62bbc014800d00160024015893b13c227944f18d511a0e32dc5018b0f074e0ea420384090882294c52c84c509860cf41a4834303b207940ef8b0b15fe019c6988977005a2c0c3b0801d1d6e2aba00ecad515a200743d687a90bf231c4649851b21be1df411285d5216e19a40958670805b00b401587c90f2925de006800900162b8c014802b07522b5c0168eb715ee23045528b031b323aca49dcae7077a2c3c033c02715c62b9c014800d0016002401583a7080e465a013ca5b15de2b9c56f8aff120a123c49d802700ce2b3449e91a080cf2b9c52d8aef15be36ac57f4027927646d456f8aff0e1e296c5778ae7091e24144bb8adb00ce00a401389e713c6270c5018ea115ee1a7485280f52306053249dcadf15fe1c3c52d8aef15ce123c482897715b60dbc1e98ad515a200a4013801d0d36469c58786bb0d862bdc57988c50c8e2bac4f089e713c6341c6aa89c314d6280c5639177214a468c30e91ad11f603d40848c93029631c40eb893a95d72b9c1b78adf15fe25dc56d8a5b15de469c8da848f120a0f4c0338029004e0efc07a814b03ae08040e08aeb159a24f47604aeb94b62b7c03391a7005225dc56d802715ce0dbc57783d3091e0efc07a814b040207040eb8107077a469457f8b0f0d762bdc32388c50d862bcc34d91b50e1e241456a8ad1001a002c00e8009134e23ec5278f4108723b042208a0313ae292c1c991a30d220824575518383ae460c10051b5a36e07144bb8adb004e00a40e791b4a36f296c56f897715b6019c01480270012080408e91b5829a052c8d3c8d5234d46ce1a491b18c46221a8d0cae715be25dc56d836f14b62bbc1e980670052009c1df80f5234205328d7c44d04520e4a8d6c44d072646ae17484c292b703244ad51a183ae08040e2918383823b0652d8aef15ce0f4c006800b0012131454084411d81251616b843e808b251402250b9933e08ca6cdc8bf04be366a760c439149d35ce19a84b295bf00340058009154a469c52d8aef15ce123c006800b001225dc56d86c11d8210445298adf15ee23141b783d31946242c471880b23420034005800913c227946aa8e79072608b458190b91062460c00d8d731206383a8d4c2dd0879469e006800b00122a528d2c36f07a6123408483bea19308a48645097918a113c84b51a38e3e15243484a8187a612145405195909e23d256fc97715b6196456f4ec18052009c004815102aa37a60e1811c92ef0034005800912ee2a526e8c5131255290e3b489c092ef290c57f800d001600244bb8ea1155d25de57381010d4a296c57781e506de0f4c56a801d118a033c323812d12ee25d46838d55190236f46e88395077e39a485286950dfa1bfc2268ec094872b9c1b78a5b15de0f4c006800b001204046f4890b232a231406786a1234238141ca8a430e0a276c530897d0d7a04b40eb87589487191c35080cf118a290a6f4c00d001600245524a4394860e544e989db1b7a25f46f451a1801a002c0048441154a467e48588e694b70034005800914b62c3c552919d88ba463a492c12f124a0f0288cc25f2231466e12f91878a9a3cc28c1c02d00561f3c3ca5167922e1f5446f4d0d845a1f14686515190c62552896c49d077e06ec47b40fd893a03f41df50c18e1223dc36e848302ae10e2228c451213724c44fc4a5b801a002c0048a5b152934c601680270f66459c6b94aeb8a8a31ca56fc009001a002c55786b52181296e004800b001a2a94573890d2306296c6988aff15be0f5c8a84adf95ce0024005800d154a34c457f8adf0e12460c52d8aeb06ee2b6c896864f0d361b0c35d8af315ee23148cd4adf95ce0024005800d154a34c457f918314b62434575837715ae28c47558af7118a1a7484d83d707aa2b6c56f912d0e1e191c793919ca1370024005800d154a24345738d3115fe2b5c5188eab15ee1a748c18a5b118a2bac1bb91872136033c56d86c30e1e191c8cecaf32337))) (q (q (ReplayFast.packedGroup 6 0x19650f8b6f0ee6346c5b58ce116e638c42a680c716f61a8c387808501021cac3b080a30142020c03288c716c619dc29c85050dce3fc432791991c322d7c1bb840316ce115c2774e858a72005c0754e319a363a645b54a1f99c22dcc68d8b6b018e2dec74a8b871b1e214c5c7890d143e231c5b186b7018e2dec742870f1c62481e71188fa9d3324345c74ce19182346c5b58083010202149278b8f19d2439474c8b870f6a481c1e883f7081a103c5b18b5b16ae097c1b7822d19c1481e68d8b6b171e243405180a1240d3a6604280830102346c5b58b8f19d243944868a1f249e028c0508e99240f13bc22e8df29d330f441fb840d16c62d6c903836f0f723a649244ce19c663384924524f9d062e3a926c2ed05e6132a3a0c5d50b9e1d02925c943008d49263b087a8a48f094410f4d1b9a3649164638b8a96a71a745a952438432092a6fec8c300c5346e0638b7b120a2d8c6fe8b5b1a3648fa920c8191ba948fe24787610f72097c76787a8a46f2b1c52590a49d07214c5c389091d05346e5c78853170e346c7414f63909e3d8c7744e5991a219da6fec0a5014648dc5c38e5910962e2c3eb8dfd115d48f6051809f05660864158523b85660ac410c824ea47324143848d3c9cb32e2c5b1848f018e2dec4828e5911e948d6484812a9cb348dc5c38b63158e292c51f87d70ee6031c5bd8081010a1cac3878761246a1edc5b78e9516e62304323869d1c2239643618b56a46b388452580c716f60294051809f21061e9c3d48b6f0a82094c91a523796c6123c0638b7b120a0294051809f10a62e2c38787b511f62b1c5258e2121062ad47768b6f0a82094c3ed92358b1a2354158487b891e24145288a4b127a299c563887aa467292c5638daaa463298c39f522f8e1e1a946528e1b1f3d031e0638b8ea45b193c38b8dc4966f14b459b4ef38a9a3bca915c8f703721a4a030c0a1013e01840aa8153017603c24f6c34113d948a607f87210d2523c66de8d0111e1489e3e38dad80860f946d65225958e23ca6f6c5ed0bf62202063cded018d415e1108cda9b87123c652493f8b6e1b9a063cb8b20ae1acc5b986470d822d5c35e8b6f11c6202c05280a10eb61c1434d922516fe230428c80c710422e1c3e0893f0ec21df249fc647127e29ba063cb7f0a3223044058b83018e1d8c3c28a6f1b7a370a912cb6f1a16209c5c38b83109e1eec3b491dca447340447b522183b61cea90fc2ed098548760be843ca437051c079521984b224aa88dd11b0c4d485e51a8626a4031c143839200a42b191c20d521388820e42908c1e51cb9373646087c11b99483e3dd8cfca41b05f4377520b9aa22922904c3771b61481e051809f04a6097c5ad840d0fae0ac2902c64f1fae25da1c0c92d0701480e0aa81530176047272cc083010202145b986470d223964285847b0cd21bcc900c6e71fe147fe2c6912b0b1d47f603f91fb9352099a8fcc47118f947de2318436a3eb20343f84b2b917a2caa7f4cc6f1fd147ce5ef9051180147c616c8806a3d30e9c1d181a723d147be1d191ed88be118403751eb874e0e8c3c98795034e178c8f4c30900dd32563fc8307192a360a189c3132241456666f8dbd20c61a4434b8867117219443299158a0c7337c6de9062a3cf101c204804ca3cb116c0ba81a8a3c70dd464351e18d8e01342c44e138d42384a8efc9c515954776353841a9b9b20346e650658caa41927f6c6e30db606d40c68feca3b7239c47184671a9d476663e847511cd475e459880f0b2e1fc28eac67d0f1e0ea2846ca7313ae42343c151d38c761ac43aa51d1922e474427481eb00dd474648b836109cd473e5b18011001e004c55551cd804a008c3c051cb804e0de449551c981c203a40c05153a2a61baa8e3c69d118a03448e08d8b1bf128962d08a25130d29665ab80110026003c52c519986de230c8cc51c586de0f4c1de51c38c421bf475051c183c61bfc39d5135834e03aa846c8b321192b0e1a48907158527b61a3895689e713cc4f64009801244d2899c009226544e600491389a8700246a14d278012349a8a5c0092295419e00490669ccb0024732509180124242141c00905053e660048f989fc700247f14f9180123e427d4c0091f51022600480889c2f002470b4f8f80123e3a043c009010d00ee004803a81170024045403d801200f201fc009007d210600488409b0700246c14f4780123d1a761c0091d85353e0048d4e9a9b00246a64d178012345a6a9c0091aa5331e0048cc699a300246684c9b8012326a037c00900dd325e0048c9698fb002463e4c99801232628dfc0cf03ca2c2c5778133218646f64a18048a37711041cc51b98bc614e28dbc71711e546d635c80eaa34f176c2dc51a186020da28cbc1a102fd410e4f889f52085463e48788e2a30736044868a949d830be416d4a9b834613aa0dec5ed037928165028a94945f0e941d4840704952816004803d118e2aac5178c7d08ea208400d882d105e209c4058087011200e476084b3155a0da4481848f140a0e941d1819f0496239c69a82b11216293c3d987db1536298442986231db1281600484750036295401f8039011610242038a5914a6092c1a487c3075203a429e88e71216236c54d86410b0e41bc5308a051cf229c285bc6471ccd3b0623a918f15293ade26a8d34961f00245874eb38e42) (ReplayFast.packedGroup 6 0x10345798bd911721d845ea87d111be23fc48c8bd30d464a2e3878e6aa513097c3df87ac95e7103448b8af2a50f15343538b67250b3a1c34b45b3803216cc16e528380c216bc037816f0dd54a0611c8f94a29b07248a6527f8eb222643ab527d83a649ee0e586eaa4f305d421e527790ba2f5a93ac7d91d9549ce0259202a4e334044bb526fa15a26d46ea526d8096161a935c80b0c2a229a934c061054a0132933c4111eb143a62ff90e8a4cb12541bb83c4a48b01843a581f91e8e22b291ec2b50fe547d624a91cb94122b1447e4c9580c216dc2d7817502fa01bc64a8088a35f18ec35e8754a32314648bfc54d0f6e3a928b6cbc906ee2f1a8b0c69d0e0e1cda49cc3d31271456e1e983df175d453605f817e9ce71f0428c86a91ce544fe3db87b51849350e030800f1a85445e3b09116a2771d8474951178f4e1ee42eb51118442441612983390555322632582271911427e37390998bfe1764320509183ae3c4a82fcdb11c8d40ee35581e522b62dba56ac0cf07c22b52101c2010406068c0258150a04b069c24050178c8e1a7470c88bf0aa615444f48e5e850f1a7432387b50a9a146431182871b8925f635e87db0b090cf61b786470202033c35083d7194a279c4be89c306793fee8c88ca49f9701840088013001e2a927dbc55b1f1b162c2c685df0a793c5602582b29d97012c1584ec38666020e03080829d831ef48bf41b784f206da74bc8c31f6d04c635381309c6720347194e8d896e453203bc38300ed370e1ed8dc29b9b0dbc6e64df7920237da5bfc81516fd3a0e4618eca90e301840cf806e90df21bc04888709c77230c71d4dd39176472a011c0231ba504c61ec81309cc300dc89d4e339206427a718c383036d381601a905e9bb723047184dcf8d4e44fa650c8c5194137361eb8e049af724147e5442b918a10aa6afc0992209342e3b191f499ef23147194b8f920235ea56fc6a115bd2e2e1ef91ae970f230c8124b838f86445a5bfc8c31cc12dee4618ffa96e7241480b4b6f918a373a30ec6a90c392dae3088f8c8eef1da43bb4b678f7645825b1c7631b992d6e42e88f49617230c58541bd813a06f25abc8c51e292c66462909890f7230c58c412d87e645b2063c4f52075029610d8ec08147162c300858e813f0184008800f00262ab204ac0db018102160308d5e81070044848406596a630da030c09516de01945bf924500c10206124879680c32e2c4638b8b16c62e3c051887b012a2dbc0328b7f018e2dec052809f19ee342c5c3890716d608843c99265170602045ab86c300c21634208854116b60d243de8e8d14f6391a040c06516fe2d8c5b582210f2a142c5b380850106020443d90e5012a2dbc67b8b73118a028c1e980c716f6033c0f28647020219bc0968d8f92fe29125b5cb67018e2dec051806516fe2e3c0428083010221ec872809516de33dc5b988c506de0f4c5b58b57019e079471989db12fa2bfa5b5c06516fe02545b78cf710f61b0c030841116b601945bf8d0b170e028c1a480850106020443d90e506de0f4c3de825f051a26ac640916896cf031c5bd806516fe02547618b6e81472e3c0428083010221ec8728b8b16d6028c0328b7f012a2dbc67b8b73118a342c486868516ce21ec0638b7b1b1e018a051cb8b118e2e2c5b5840d014533a6110850b0f31028e0328b7f012a2dbc3e980a3013e020c158923d04ed287e299867c90f72e2c50f8ddb16b621ec46383d916c521ee43d8b6b19d22e2a43dcb8b2222231c5b1806516fe02545b78cf716e63a0c56392671496031c5bd80a5013e3a5c2c68b8f0d86342c5ab887b170d499e04a8b6f00ca2dfc922c7cf17153a0e5c5924516c6031c5bd8b8f120a1c3c2478e8311f521ee08081e50e1e21ec5a95111812a2dbc0328b7f018e2dec5c58ec399ee1a745b94e8d9016499474688829ce3005411f8ec2812b02545c74e4387a6390a04ac09500ca39c45bf4095970e214c3dd8095018e2dec311850b2222497e387854d0ace418c50c5111818e1a8c5bd4de183ba378258ac7c9122e22c2569c90d11c526566b08ea0867f2b3c21b4095812a01945bf80c716f61e44405925f24ca2e1c5c186230f7621348b08e211542363c440409580ca2dfc3d98b8b0f921f445c38b5b0a9a031c5bd86230d462c5404a8ad312021c3c429906314c62a7450c91110e7e221c440856d0ace0cfc1a483450ba6010c1408c930f5e265465b81b1159223ea932c06516fe209c5c752638d2e33b46b45261802a03aa92fc06516fe20c45c750f990ae43e292ec0f516a5496e06783d707294966296867c9bb701945bf87d10146027c6ed525781ce10141d34ddb848a376a92ac24524a70ffc1d15251891e4712927d1891509480648b901ca137086c1254f5b88c623aa229d09b08a5356e6ad85869e6f0b644014e319a0e35447184deb890a37aa74cc4050d72039c7ac4e95802a3a5274bc6470a82031c5bd8083010202142ad86910a0e480274ac2191d8538c679b86689be70dbc1e04d1b93ea1b6a670c76704121dfa50fcce916d502866f2826680cb2e2c68d8b6b00ca230c74b8b8e80cb287c5b78ce116e6346c5b580c716f638c438786a30a9a019435d80a116ad33a66748b8e8143028c05080830102021446388d516c613b42778df31f3e120c22b8a5121ca27a45afc36f1eb5)) (q (ReplayFast.packedGroup 6 0x24d462d5377989e30842a68776a6eb10048a3533d90ba316248ec36b003224743ea87c90a7524761b580190f6624743e5878d0a6e176c8f8933d0e0a318447588e3085e23fc10f8253269924761b580190a7a11ec29d806d0bbe1f6448e534d9cfe316248ec6ef0dce10c43918611012223ac48e849f119124761b2891d11590dae048934d22a610d41b5936d8f1a4a863e8935486d74d349509153086223ac0ba8435082e0054285936d0c121c8c8f893670af615f43ed852f0cf20dac0375373880e4b629b3cc2926ce317a9b8cb6718414dbe20383a2a6db4d349509153086223ac0ba8435082e006400a850b0dce169c29c806f0af615f43ed867906d70dac11d936b918e4da662a8b51171a2f145f98bdd03730dbc0dc535d8e1e3132269c70f18910dae048808f06160dac26984d7093e3dcc90180eaa5434d34048801925421f3c3c687d10a6e176c9ae536798b631349b2d29116cd4d8e62b935f22ab21748aa53619cfe315a9afc54d18494d76377843526ab231c13a821ea5434d3400c853d08f614ec03685df0ae21f6c9509354a6b7317c62d8c55186e313440688c10efa4d666bf8df69f931d847e452a189061bbc21a935904a23d6c4638c5f18aa2f145f9825f25414d6604883cb843e0f2c13a53579b9a2eaa9aad1f110de184a9a9c70f18954d469a39152a69f35fc3be534da67a1c8c630934b91d6238c22e8920a67b4cf463053498e1e31129a3c431268b23ac630534387460ea420280eca6833d6c630533fa67e2e743528c2ca67f1a743508ba0a67b4cf42d392c6a67b1bb421888eaa677119c03753398aee177c29b533782ea069c21e5335996a0ef286dc00f21b54cce03785af1f1d4cc640188231e8e49e688d9278a65f073c0e4843ea65b0cc4259532b839202fc08e45678a9a191c2b38a21138111fe035806d08fd4ca611683df051d4c9e3e58d76a64b097443087a8a647177c3af505f8ed2417a990c357094a13b2644ccdd16ae19ac64486689b8f23046e3531fa2a63aa4377531d91ce238c4138d270342069c98dd1530dde3aa433e5319915a229c19182f70f9a0d9298bcf8f1e8e3fa298ac5230b121764284531380de4b9c97453118472333a1d5c241075540060ae9000a13b3a0c406909ca61f1bcc5b7530d84da0f3a985c67d027619da984c7450ced4c1e1ab82a8a60b127c21c53038c7e1d7a980c32711594b5647192d50cbd4bfe45788a706060d9297ec99f12994bee91e8436a5f306940fe52f789e216821b4c2b1055e0bfc1b452f580de4bce29a8676a5e30bfc1b352ef8d6a19e258fc3a7074a2c7c6ca92e6a507091c8f487969ac71c949414ca19ac61cf2228cca1020233dc6e686ff0dfa2b541178450a5db191c70c52eb85fa10da8a8c86522a144562e69114a5d3038c1d252e788d611a403752e58bc601ba971c6eb0dce05d42d7806ea5c3278c4cd876b1cbd4b7e384864f0d4a399a7a2c4651e894b761f691e8a0ab1d7c82a8754a0df241c83752db84721e5273fc85d1cfe25ea837c34920dd4b6611b83a2a5af239c47192d5906e44e2969c87b11861d8469552d1809a161a16ac2d500214b3e13587e4a59b349c47552cb913e1d62964c43d0396060222dc45b08b201ba963c8eb258b119c961c46500dd4b0647388e308ce349a95fc59712ad3e5e6938f96a57b243c8ed521f8a9a1c5c60e51ab85e6487a177c2ef23554aee56292b993e23b9a95bc2cd086d47e6435886d001d43f687e8c4a80c301848fc51d180c247428f3c06123cd47a603091e8a3df01848f751e180c247828edc06123b547ae03091ea961f0184587400980c20022899c061226544e603091389a4f01846934b0780c22c1a8a5c061229543fe03090fea0cf01848334e6580c23992755c0611d550a0e03082829f3301847cc4fe380c23f8a7c8c0611f213ea60308fa89f1f01847c7401180c20042007c061001d004e0308012908301844204d8380c2360a7a3c0611e8d3a8e0308ea29a9f01846a74d4d80c2353268bc0611a2d354e0308d52998f01846634cd180c23342026c0610099013e030804e80df01840374c9780c2325a63ec06118f932660308c98a56b192c3268cb4a567193c3838dc4a56306948a352af929a05644ac52ad860a093a955c3e11c0d4aa618383a8a1b7018400990daa54f018412290a90f2a178c8f452a5891e30528f6c25f17d137c645b8df09da722cc42987bb1da5446e03091eca1bb038c20083a480fb1cdc03e911a9e93018463e88029acb018400990dc9a1b018489c88311de1045605d811493ef074c7a445f9891e125460c8f73180d12e66b290de83730f5412f87b90ec2230c116878314de29e466f8c811366277492487ad077a0f04686828d07260e5c2fc81b905d612e40ca895513ed4a8e33c867d0d6214e2950c7050e4631344809206a53f1a8c6e2529d91f6388c924520790a6481c776529b92064a6624788faa52f0184007801314090b6e4038801065e0b6a830c34720c14a560308011001e004c5275293865a0b6a8ecc06123b2238a947c061121a3f8a946c40d251a2f343ed928f11bd4a365798bd90a9a214c3dd928d0f4e01842068af317b229f46a8928f11be1f445ea8bdd25222f4c5878bd716c62f3c33b88e311ce178c68b5291996e2b2442989011be94a3e4868bdca51b) (q (ReplayFast.packedGroup 6 0x4efa9fbcac71c424fd662d8bf320a22f129f9cc37118a2f729e5cbd917922f1c5eb8bcf27962eb28f9d1f317614e8660293a117854fc66038e3117b94fbe2ed85050a6d4f6e4298c02a00b31246238be927862eea256d2e707510f1e9dd84cd0f1a120c25684b101223aa49ed8705200a238c47586ef11fe11040ab938f11960f1c1d388f7158a27c49f6cc0517b60dc421353eb861601ba9f4c42b17554f6e9dd93db09614f8e62c8c2716b615347118776a1af435c56c53dd98622f9460d8b9d250e30ca9ddc08f1d524e4a6e7c3710886109a266c2a1099a49f49ee931f02fa10c40ba88eb27ca1b9c6e784a118c24f8c3958e170c22180c292852900de232c4f793669b9f13349ee82a1263e05f49f286e70e0a10c44758175086a105c93e84830a1641242598d73064e0224292852900de0c2c63088cb1b9e1f8412093bd2775373e7e487d7115a093430a914917e630a45e28bab04be373a9f2cea90a0a022a9eec4cd24fa4f94475931f11c64e3c26886790af6400c373874527ba12c29f2c4cd24fa412425a93db27d2318435993e4a7d349f482493dd09693e7633c938f1f394f9e62d8bf317ba2eac42e8b5f1c4a23f29f2d31f271e19e29f1c7231f954f862a68ea4a7bf31544618bdca7bb024439553db81223aa437353d790ba316a9d3cc2117d6313c9438ba2945f10141d244cd899a11ec9d38a2ea78b30d462c8c2710ba48529bdc6471d1128be51784cd08f64e4c15084830a161ecc630937b27ae1c1482484b327b6004c39193c727894f6e20b850b0a7a14ec03687db04964de29ecc00f00354dee15084cd145e318420b847b27264e4428587d50fae14ec29f801300da1b9c308824b119622b49bd8364a7af11ec37353c384be3242517c4cd08f6120c19a84a1064e1bbc373843111d628ba883cbf107a6305a517d3910a164e5c3828a2f277a1ecc7e493c2945f22b44658c60899b11ec9c993910a1628bc9ec84b127ae2cbc37387050c22133456984830f6630d47e4910727a723fc47144cd92224f4c26688eca7b311ec9c9850b0f664f5c9dc8b2f0dce1c8c63087d527a94f5e23d86ee965f004c0078b2f0a794f5662a8c5b0ec64d6a9d7c54d25d928be51783cb275d133e267875ea7a7244445653af895a231c9d753d1a32e23aa9d7c08d08f628bc47188ff0dce1c14193833501224e44241850b0f664ebc61a8fc9220f4f2447b8ac714e6314c62c910718b94f264608c52a75f22b4487872a945f023423d82a10dde4e3c9dc857b0dce1c149c884830a161ecc9cb93c9200a129463087db275e23fc9e3875f099e07e40bf80170a7a01b45178c0718aa316c61b8c5f17e62f145ee8377279f191c474538f817a4e3a802d00518c14f3662f8c19120e31329e5c3770c8e3b029e4c08d27721f5463053c798be240462653c59f924e5c9e1c8f727832b1c53993ada75a31529dfc063180d4ee629d853f002e2cba9c8c5790bbe14fa9a3c5df115915c6035806d08f90dae2b885030a750a861b5927d00224e449a3939d05414d1e3c693b085434e441b582a124fa004498f843111d63aa4373870502ea105c25484a1064e0cb419a80190906142c9a393b9277623fc9db93bd98be240c60c53bb9f921ecc9b487d718aa316c62f8bdd11ee2034461934ea773006446593b726e61f84297806f04760c2a9dbc7d5115a177c29c5347a7224d1c98f539186d649f4008832d010a4e443c6821ea76b30a462d8c5f17564a1c5f9519b978230945f7919b174d4a1e0809286a767230c3c153aba75631529c8d39d011a0a8400c8015263e05fc9c7806b270e14e2150c36b00324e44150878d276200440bd81d30dd23aa42d782d90a6e200c3e58872a7630cc4923c2d3043d0a869c8836b0032142c29e847b0a7601ac03691f10af615f437381d30022021416984a105421f6c3ea8e331eb6491a719d39718aa316c5e28c5f1c6630629d7cfc9274a23dc5638a73275b1df49d5cc5b101a317a150c1d3002212a425082d3010a1c1400a8c611eb603c410f8251054204740a88c3517b6305c5f88ba90c8e4ea61b7915ea74f23ac21886eea74b2ef46278beb16b6388c828539b98622f946058c2f18662edc427923ea7230dac9cd878d27223aa49ce801103a64e7493d8010a747238c630539f91ee23d442984d2a73b0cd41968802a7234e449cf81d327394e860db8bdaa73f1ba40b7939d80220214196821ea737006429e847b00d64e429ccc7db18c14e5e62a88c1186d4e565d7906f17294e469c8939383a6072c3745391802a05fc3774dfd98aa37f45ee538f833e05fa9c6cbd317b24a449c2538b984e1a8c62553899cfe316a9c3c57b0cf14e165eb8b6717994e0e0a88153034603c29c0cc03182a2f64624842b174d4dfe3238c32a6fb1da461851eda3da2eea9a8c7c926cd24d668b88ea923b0fac1d144b98c8e2fe21b5c36b0122023c25a88c706d6024404784b118c20f2e47584d111c50dae048836b22a610d425c878d0f9a0f2a25cc91d22a610c4475836b0032120c28587b326a21f543eb853900da176c2ef8935044209448a488c7185231545e28bf31756153412f83dd008612bc25c49358dce184438291f10fae454c21888eb082e24d49bdc49f26f33dcc9b449359f921f5c3ea809109061ecc1b288ad11fe23dc5638e211852) (ReplayFast.packedGroup 6 0x8c2581cb0317c929fe1bb8bf0817f318405f8a7f011e1e8475485af200623ac68b857b0af2238c490872521761baaa05c265165f041c7304a7f98c202fc53f8b2f290623ac471940f161e110447f87450e0a1c8c33c80c328d6069c2d7900300de44e42be8301060a0bec3ef8f491d86502c154548394fe14f423d806b00da1bbca41817ea90b301461a8bf1182e2ea4323945786ee457a597ca7f18c202fc3ee8b2f0a5e238c49a8920817702ec01d4b2f88f652143734b03890a302a53fcc61017e0a84a2b8a7f0e463aa43778b030a7a2cbc035806d0fbe453447188eb1226232423b83ed26192c0ea2f874511c529fe63094570e0a02fc15087b30fba1f7c2bd945f0a7a11ec03586ef229a3f2447188ff124223245818253287223cc53f8ac6a91b1c94a38548b82fe0b5430886eca91320041978806a90f214c5f78f771805521629e847b00d601b43778f7f2907005416d548184d2087aa3fcc3717ba34b45d5547d846a087aa3dc08d10e6519aa34c6e70b6a19e4a07946928f3023443954778596200a0bcc179010d51c63768757038205faa2cc241074550f68838bdaa863517ca1e51f98c163aa2138c7250e46004205fc2a104e23184a3894310fb201ac2ed94470dde51ac3d088eb1aa61c140ab8f7f017e04ac2208ec723f2516447f8805056a30147c28ee320f610a2a38c2710fc615ec630812b1aa623ac44794710a5e19e489c81a708ee0bec7a4547598a6230c5ed547397ea123c5ef547188f62002a37d07b084951b616a8802a8cf05bc0bc946700dd51ae373945d0ddd51a6375940f10e202f4a33c593010d51969c783a8a8c73714614516d9d5e45b2a30cc47288235a2138cc61231e09c2a2dc49517c909c6630945728b615ec3ec857d05422324a2f847b0dde14f40358f7f017a00540e6914d0e0a1cac0488271079e0f444718d5311d623fc8a78441029a30146258c17175213f48148d7aa8bf4c7c33c945d839a4e3aa2dcc6128ae1c1415090030a721bbc03588eb1aa6055c7bf914d11c6110476380bd11fe51647bd8ac513e230147738bf0a8b31f8c1f69419052e0f3aa2bc6e7287a11ea595cb2b0f5951566148de91b3e514e71188fca8a3312c5d486ab1869513e24a8bf09bd3301c24a8bf2964705545918de902a151362bd85790ea9512e6038c5b17e6217463c544997fe122c6085447a0061b9aa22cc0709163062a21c85d1cdd5106600848b182550fe1168bdca87b1b9ca07808f1d5150ee2428c10a873214c42e8c56a86f100c1d254358e46184a93dc7c90faa14e28d4c32d064e0c2a885c4a9235110d62828807273a31bc21a86f103a649ea1e3cc3527920f1c6298c5922163172a19c2d1100d50c63e687d90a7150be5ee8bf316be2eaaa16c2cd154950ae9ce82d11006201c2da8872a81331645e18c5d28122fc2a14cbd9283a2f328c3cbfd17be2ec45e48bf7172e097c38786a3230d509e4868d4ca84b508c6248903181d508e48089051829508662e89011895507e5fc8e31179d50762a68ed2a8370ea41d183ef01d912c604784b0a8330fb41d3541782022e5a9c2d38517b1505662d8c2916ce317aa08cc3528224e82a09c21f011150464628bdaa81b30cc616890718150cf65ee833d17554eee1bb8ec0a6030fbc1d3527b8c22004a561cc1917ba10be221842e93df0cd49804893989a241460c44cd922e27ba258c091096910be6038c4d17e6306462f8ac317890f1e53b8d151c1630d2150c2a1078e12c4266878d273a10bc93d852d24fa224c9ff8aa491274e7465592e30dd6022c168843110060c2c4498872885f43ec2328467085e01bc2ed8806a4f70f1c266939d09620a849dd81d327fe49ec2938aa4a4f74eec0e983c7273a4fbc93d53bb89620f1c150893f1fd332ac5524dd7a2360ea2266c4b11bae133493e84b11fd250349ff83c70542504c93e900324f720043088fca9fd349f425883c7054224fc65586eb0112022c21888eb1f95133625883c7054211ec9c9920d0dce1334400861100262a94403842f11d5133619a8c6f011112c61e384cd273a3fa493e8535096213347f4852d054249f41e3939d24f62dac0078aa4a4f74e743758f6702fe06844758aa49fd30f1c266939d05423fa40e98b6b002613442988fcb096324d42584fe9878e13349ce82a1127e13443e7927b152a3d9e7b3800e89a34fbc9dd8536899b49f4a0684cd11d6238c26884b0899b503415083c7099a49f4a079411001e454c308938f270e3fa2a08c2a1078e133493e9411282714945525411a0061bbc0bf806905b53fa67f48800a81f1b9c3759003271e4e1aa06d39d078d133e48c84cea8170f446298c05182e2f6c27e88c306e24fae7488ac6899b11ec9c984cd27d62dac37353eb88f62cbc37753bb80da0b6a266c33510010f1e1e384cd1baf23ac218846508ce375c03744cd854213341e393bb0a5a4c7c0be8aa4a7770a84266878d078e4fac9dd8c610f921f3c9f7920d154a004ca02872326cd50269e194079c462d6aa02ccab28074f9437353eb81220cb41938ea9241a1bbc044843102ea14ac9f553ff801e182490643cba41a2a521e3c3c707964ffaa00c6b326a138f69738e3ca7ff4eec2669049096a02447548c610f921f443e7805111a6234437386ef0e0a4e3c9fed32b27f705449da53f9a78e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc2b854c58022491c7ca832511595306008826f248d52360bd87250dd117e600e82a1017e1e349a087c90f9e3dcc9068f5b2896231ca1c93bd17e650542fc88f4a8f7213c5f75247a48e0042a38cbf1182e123c9f1544ba3e2022c9f25415958e3884a0a53e5900252244395341a682007205fc5db08f6446c3c684370872375c0be887105a20b349f2401d817e401400e442f96522d945ff8bb103722f7a19ec063295a52bc5ff8bb117922fd4427909c803b02fc19e842f28960072a34c49517d13c7e0488f1ea8971f54a25522f86ee48ba00ec0bf067a10bc00e944ba0064fee46880eba8d619e200ec01d085e02fc3ed93f9067a15ec33c80eb29a14fe69ef93f8963f231c2b8cc5518be2f1460c8bf30597214c91f40eb867a14bc2bd867901d201bc070801d085e51a470b8f6f0b25007605f833d0d6619e4217801d0faa03aa00ec0bf067a1acc33c842f003a03ae801946a803b02fc19e86b30cf210bc15087b30af21f6c2978571163e2464463801d289a1d7c382872303f207ec7e5806f01d60d5400a8273289645b4165833710962f7462a8bc517e637a43b0822d07aa23f471d8ac4963f02fc3ed8b1f0ae30cf429780bf0d6619e415080e900de15c420192e71232139c17f83a28ae302fc19e86b30cf203a46d985791196415219ec42f017e4e5c29d87d50fb615c49fc8571017e10bc29d857b27224fec48c875f03f6231c61b8bf31bd20cf2a25cde927cd4fee2b880bf085e14ec3ed87d5163f4ef49fd4571817e10bc29d87db0faa1ecc2b8847b118e4f1ca67944a8ae302fc217853b0fb61f542bd853d00d611ec9c882a10ae21f6c2018919289a51ac3778b1f002a3dfa2b8c47b0a7a01b4035857106da5314125821b04320054403948d28e221bc39183371f9550065f78baf1e762f82217c42f017e401646588e29f4f287471090051f4e1ddc9af8e21143a52442a694c0a7f7231c561d16d180e317c5e28bdd17e637a412f885318f20f5471344d1a78e301c6148c5f1bd25074031442f89a214d405f87cf0fa21f249fd842f15865004a6886789587231c561869b0d761acc8c393c700c622d46268c292516317a561c8c722da327c31f8679018651ec47f93c70ebe07ec6148bc517ba2fcc5618baaa33730945ec8ba70d4e466aa69ce250789530e5d68e2f178d51ee64f947b0dd61c1402894d30e56071c0e894c3081e054aa61d1872986018c45a8c4d185253563518e6aa9a7327c31f89190ebe07ec6038c29178a2f745f98de9175615340db83d5095d2b0e12f804307aa04043538924885f4fec2688535017e1f3c3e887c90f1a1ecc9de842f1586512aa68d46b263e3aa4a66c08f271d50063e794009587231c05f442f918e10bc35d86b31586461aa51cbad17963af45e3442f993e19e4a3d86eb118e18fc02888cb11a6528c5ee872b038e07440a9842f230d528e64f94a30ebe068c0fe80db05ab0b5455253fb89a214d405f878d27f6100c97383a2a45f0f7491753fb89a202fc3e493fb299e1e84a6654cfa912327c72553fb817e1e343e487cf09a214d49fd8ea9011e18242ff94cf0cea23741d354cf8cf236cc07481fd0eae4d9aa66d31f271e234433c53fb8b6a18fc46888cb11a619e46d983a301d251ec23e90550dd60bec7b7880289a302fc3e787c90f1a33ec26893faa9971c149da54c9a78e512a9fdc06b0f9e4fbc3e880510f9251ac37386ef11a2231c4698705229a4feaa63d46b074d5316a3583a8a98730946248bd90d46466aa60cc2327862ed29d6d3cd18be2f1460c8c5b275a0d244268d51153e220a217c42f183152fe1d483a3081203b2a5ec93d1e7552ee6258c2727164d4c6b48ced1b8952d64298e6e9d7b097c75e4e7598be313473a8c28a82340a473740bfa96a02fc63088e311d6504422088ff0f66301462c885d297a312ca5f8535263e44e468b815717b6305c1b894baa97f3164613850b0f6630d435494bf1aa626eaa5fc85d184e1ecc62e925f8c46497aa5ec8ff122626eaa5dc48b210a39baa5ac0bf18c2238c4759411088223fc3d994b504f21f3426885352272345c4908b4d180a309c62e8bdb182e214c1b8848b0a9a39bc7698ac7158a275c5258e2113e2367c9f684251172055c37587050e8a1a6433c80b101860e641718922a97313f4a5bcd0f11e552d647188eb2822110447f878d0fca354c4478dbb1006176c9f782b505f644e47cc81a10dd61c146028bdb182e122c1b8946f09f9504647f85330fa614c43e591392821512e9fa8e232895510e5fe9443181d52ce45184eca9631ad46d9544f91ee2174a205253a5ce494aa04cc05289e5022a57cc031c622f62a56cc011c622f5a4ddcc0513764f8aa55c1d103921ba2a54d48711e54c6698c8802a94f03949774c9f8b6a327aa09c35506150b5616a9412805316d4014547ba8f64e3aa45c3ed074513469f7853709a22004403948900d60054a45808f10e552967b786e6a9475284392947b0dd552862da87230dcd504e4018ec3282621ca00ec72500393e9e611904b1f4d527e7608b90a93b221c1768880a93730d43508ba8a93305bc037442188422b82a48cbe317d2188ca484f5383423d4aa4bccb7251152562a69288a92737145f154919f4e2f8aa47c3771c31520e616929f18352a6e0d38a9aa5fb2afc5bc50bba5fa) (ReplayFast.packedGroup 6 0x137600e85050e4a1c8c009948905424f043eb87d50f921c143d986ef02ea228c26e94659f92513e62d8c29289e30da9e8c69f0d422e6a26ec91509ba105c2858529118e3d3c0fe94b126d13d3e22d84369147141437781750e4a1c8c00989150f92228c9c888d10ebd228e48a87d700321acc29488c70ebe01bc13988a311223d3a8cbd19728c94b2e9658756a783007428286e7003a141400b93c118c21bbc3d093d0a89f21749bd544d8c8e30d26eccbe51bb22e72a1dd43b17fd4f4ea2788f2a78331849e993c0a87f31744818c16a827305c4828c4aa7fb30d49bdc54d0d3e4dea9e0cc61003a141405f86ef02ea4ff49e0850b0e0a4b0c61a93c90f663d929e2cbcf045a2eda7b2cc5918a631744068f64a58723ac29492c2a783007428286ef02ea31849fe8f5b017e1e8438284f10f663f249e085c10a4614a43f18279268a11749e28013061a4af45868b4d171231646298c27186a2f6c60b8c4b10ba23043548e7f11e62b1c5628acb14e629ac66e8b7f2382089c4a6839b1256009c13353c59f921c143918c6327894f0600e85050dde05d49e08c60a7fb14ac9e0d2c311d54db60808df29ecb31646298c5d1eca3de29b5c459268d4d5647b8fa71c063c329a3c2c9282517e62fc8bf0a543191c6e2429785920a5c185527b80260d9482744dd86461372827c6030c2222b27d3cc131a7a2fb226ec2c9065e4d1c03743cb958e1da4128ce211b3d02fe3d08c9f2912004a00ec01d0796094447f88e3017e32ac37394df0bb649ec9e384dd289a50147549003059a02449b644dd803a176c93d82a1277a2a9422c8f06817f00741e5825111fe238c82790870dde05d43d0920d0e0a105c05f82a10a162a947d393bd278e21bc391801105a610dc22d92a126aa1f842bd932309ba53829aac35726994a863e887cf0a6a231c02888d111a603c49fe4fa7803a0f2c28580bf04a223fc47187c90fae0b5620b936a84a30f2c00e82d51f4e094437386eb280a537c7548433060a024495094470fb64d52128c3cb200a09428fecc5126ee4a44622508d9846311c62b94392522367a128c01d1f4e0b5484386ef017e423421987050a161ecc12891fd26b74f7c95bcfc928724f0447951fd8e0a1ecc3c6821f04a64e227f4cbed1b9a2e92128c2d5003a02fc1e58fa7211a421c377843302ea1e843e487d724f601b42ef848104a23fa404893549fd3245ca624fa785aa0f2c00e80bf054223ac7d39405256e537a7d3d0870dde05d43d087050a161ecc7f4908d086e0b34169806f00221c8c7d393671f9214bc9ad4fa780de142c3d987d10f9e14d4463903528723e9c479508da10e22827f4c4170a161f243eb936a85ab0f2c00e8fe9211a32ac37386eb25c650fc0bd83050bb649ec2da82d4a11b0f2c802904f9fd20a8400e94d911424234150801d017e176c372847b2006116c2bd904ea11b0a8400e83cb017e1f3c9d193ef0bb61b9422d88d1209f413c8754fe9803a0a8478388eb1fd20a8400e8f07298222869068aa48797228400e82a1211a47f41e554d9a3e21b9478043cb914200741508f07211a007415083caa3fb4e8c2ed93a30dca3c0421f82d105ae01bc0d38a9523fa4ffa1e5c3cb29831b9421c53a38dde10cc40351fd83a20302846c8a1003a4b8c16886eb02f61b9c2da82a1086e32ac1828a951f523e540084f9b9aa2437a450d3a31f365364103801d05421ecca608705210e1bbc3d08c61211a09e43ec88eb1aa644cc219888f11424d3400885e7169a2e2462c8c1727c61244249848f23fa39fa9a6c269066d4236630801d2982421c3778175269a02fc3d987e311d61c14285844108ca1174037852f17b631645e18c531d5a08b485f885d2119530600e94d90542536a9d1c8ff27453e6e63088eb054200749a694d929b6421c3d086ef18c221bc3ef843326961c8c00888c904d23e6ca6054e3a87223caa70c33704de4da2a6dd4db29bd4d3600e87b30f1a5364a7087cb18c2238c47588ff08ca119c7cc94df27de1bbc219821f04a61c149a654e1803a53643c68c61269623ac23294df0e461c94a6088c8a9bf1b9c37585db02ea01baa6ecbed091e304aa6dc2cd086e119463054d9803a501484383caa43348644a654d782f610faa1fc01d25c650b623288ea9e2f380c4278f16a76f0b3410f53ad86de2fbc7418bae9f4f3e9c563534186de3b02945cc2318ae4a2c623508da11a489214bc297066d4a96a1f8bc49f370a7c19b4f0da54a2fba780c2d9087d14ee88d8f0d1bad02fe9a088d1017e19e4070942d003a4d049d68f5b054214eca238e172682007405f8f5b275a50b46d982a10cf214eca238705200647c4a6b80e91f3614e403687a10e5602443088f00a74b2fac608848f27493c063eb88cb11a64edc7808364a9af231c9da53a7a74e314229dc0e101d214eaa16c0bf26821acc33c80e101d20a84a58801d275a3d6c29d90030a72511c3d085df0e0a1c8c4638aa51eb647c400882d3086e115c82a891527694eb63c6853511a647ba2fcc48f182d14ee297911b00de50b421b436b8752051c1d140bf803a0a8405f920d1eb6142c3d985f90a7a14ec9c8836b00d601b49a087d50fb6535c55291f129b2115c7e493ab272e4eb2a6cc437043652faa6bd20d1eb6523455291f110de50d47e582d3086e115c1b693bd066e)) (q (ReplayFast.packedGroup 6 0x1472941c06d2505443642e8c009b2b443487d43cb98c20f2c4d1c8ff1a9a504ca83943e879731843c48d950796268c413879718ba301442994090fa608e41218c2705b616bc87d893500de305c0d381a11cde19f43758ac7186a1c1452594f9254150264138bc328124abc5678807297b16bc49a5409980a31744138c1711d639bc245910d159a52f45ed52af88da43ea886c305104e08fc89c85af05b5268e1e58d9518c21ecc366943928120eb462e8c0518b21da495784b71a9a244c625950504f21f4c61386232a1e2b1c5628ac91c422a2473c937712f64434443949d0a8e152c188834b138e268c51182670b3e0b0c3fb550f9a9a244c9a994e2aa0b3184a0492af2a222f6c6a6891318b21da45c48b0d1b2a50e41e587890f661f945e193a1116a231461a8ff30cfa1a6c35c935322022ea4a718e7f1d121bac8a98ac704b209743958a4b03565412957cc59079630146ca8c5d28120eb4a1c87b3182e122c7378ac7158a2b245668e2113e239e449e937712f64abc5ed950f182e317463087890f661f945e183491106221c405861511d6110489c84c3098e17941e883e503ae238c2d587971752248411f83a10d7e053c0878a94a55f2e245a68b0d0f660dc46e784431e7610945e18317041a0af43e98267184e0e6c886854b255d54461f5846d07461e2c47554099b2a0f2c3d98c0528122fc424a950f8fa64f8aa86cc0318f22fbaa85c7250dd50f2e63083cb1a4e119c0ba8d95104e50e44058c590ed210f421c82b509061fcc5ad9509951a2b226cacc610f1220c41e58d952a121e5c123823f05b643ec2d79138aa13318441883cb1aa61f2c3d989ba9b2b318441883cb1aa61f2c3c487b3137620c43cb8d9511c5541e418918eaa0b1a4c07d8e60aa07043c01d55018f1620a48f454ff8ed61e9a6f6cded0bee2a847108776a9fb3f3c37554fb81d219f2a7cc69b0d3e19dc61a462992be28e431454f793e62b1c21288f515a30ad456854f597e637a465154f3857a3752314c56b0ada172c31447898f120072982c45b260953c662f8bf31832214c94d54ef91ee23cc4298f0ca5d7116497554ed95121fc29ffd3ff195553ae1b78bcd292a2eb2a74c01105b953863238130a7fb153461443cb803a31841e587971eb6238c6ca94e127fa43ec233806f0b5e4834a2553fd860a43ea6cac7cd111e2b3c40143cb879650e4630801d0f661e5c62c876929d21f4c11c8243184e238c9a588eb08ce01bc6ca8a9519564c2438293fca9d33164630801d0f2e0f2c43787b30fca4d2c5e18f5b159e2f6c47188eb1226119c232836d182e42fc037824929ce18d410c8bf10bca169ca7284ab095200426cad4db0b561d246ca43cb98c24af46a994130f961ecc62c8c2710ba4d4c1e588f2a9cf097c828836f197245a2a72c43f066e05ec00854e18b6e1424400860f27c9536e37586e702ea16ac03751b58cfa46d433b4c7798ee022aa6cc4591e324edaa62c75b0afe1d62989c401262545ae436916a9e5b4e7479654c18b6a21ac400441b8d3e106aa57c6770cfa039c365434f92aa271c1a753fb90ba3a229eac5b100254f0621c843d065a0b729dcc92b13714e461828480a6ef1ddc62c535b802605ec37848a3969a2e245e188a318a538e65e18c531c722f6a9a8d11b297d4d1e5db825f17c94b2e3199434a56f1d846cf528598662f6446294aea09f2f045f7825f26c110ee22d843aa00b39142a69284867b0cf47bfcead179e23045ea4e3389d6236427248dd97ee2ed45f18ebd1811228e0dc8bf0822f4f2461a401d803a14149e09005022e1b9a16ad035180e30a46268bf3186e1534387837725d90a8635d8db2852f1acc9654117822e0b5400e8505017e4f0415082970122023439588a3052e141400b850b1efe4e4482787db0dde2374719504f811a4ee43774f9d9f92413a7bfc2970122141400b85270a5618fc7bf93bd11ba1bba7bfc705282a538a46ec9191efe13740ce88dd0ebd228e29293670a5a1acca1842978a161ecc126829727aa149c9a84297849a14949b3424d8e461c94009411785aa045c9e38117003a141416a80bf27821c1412687db26cd093646387b327ee538a08bc01d0a0a1bbc0ba87a105aa1c1405f93c1002e0a843918013052e23fc9de824d0fb610341ab84ed03f6045c09693b4849b4ef447f8353049914fe6198bef1b9a2e9a126c24d27790d4e22b840324f509367ce8019049a228c29187e0852f007428287a10e46004c05f82a127821bbc0ba82d50e0a142c3d9853f052e0d4c3ed87d127564e5c7e494e3158e413e5398e210efa4dda1a9c7050a1638cc29388c7282a4d5214bc50b0f6614b4292852900de1f841a9886f052e446c9ad453f8a7e413a93dc4370646139a827cf9d272e1c147ce850b0f664ada7cec78d0a56228e22d934700dd14fe2948f4f059201ba16ac01d0a0a0b549e080170faa1f249fd853f00d63dfc37744dd9ea63dfa16ad3c1126e4f043e487d5114614fc036801d0a0a1e8426e82d50fae1cac04888cb24f50b569e087d50f92007445187d7003214fc036824b0a163dcc16a48a3803a141437781750a5201bc9e088c70f421374150850b082e1f5c3e4872b26d2446c465843705ee413a26ed3c1122a238c00e85050e4a1c8c009948927821f543e487050f661374a3286b31f39) (ReplayFast.packedGroup 6 0x553635f840501c607dc7ac554ba3b244e447095118c6a5442aa4c8eb145e038c63e5547848201ba983c269260d1c0602f8a5f0e01551616c821ea96b317c60c94b5180d550e0d181a5074954be31a8754a8e33a8c47140af815e0352a36c91111da13bc0fa8d4ea8cf1ae46d9530b904638e2968c24b0436372a03ec3cb00fa314c63092d11aa61c1447f87b32826305c96a8bdb23b63014245812b18b2217447e8ac713ae388443d8e4517861f6461352d198c2354c9688c6100fa23fca0988e320db225c8368d4ea5a331848ba807ca4df05d437786092a5e10e2922c36f0ec208b41ea90510a9629f28bac8ff11cd43561968438a0e70dc44cc50398b221ba2445c5a711161792813c35b10da4912445c88b0c2538264f483c29b370b2421b4c8986ee366a4ddc8e70256238c6a78ea303424c6a451c74703f64b4244aca8714dd1eae00990268ef7116c25084ea8a9735446aa90731411151e00a80ec812b0ffc12082a880fb0f2c3d9807d0fb202547e48c2718b221742a58c610a8e354c04a807d0fb20f2c3d986e71cca400c44a89bb0dd619f405e88eb0cee1b9c7ad817b08ca4b14218910129b6169c9858147152a436ca388269079d151e04a8c5910ba01f43ec8c2707963f243d985470a971c14784825184a22b1a2a3c7b3079601f43ec8c61012a309c6298c350a32045c62c8b89169a2c347e482790ef630142a58c4b0d52228c5638ac514e638843bc8cdd1ef24ddc4bd8209102a151c3d5823122ca267486a8a089147228c602454b984e30d428c8c5917122d34586890f25aa2f6c1b888a3158e2b145398e2113e245d47bc93771016152c87690389147217473788a28ef71ecc1e5807d0fb2318404a8c2718a630d428c811718b221745c48b4d161a3f2420b8c8918961aa49a98f091cfe2b1c5628a73147e2a243bc8cdd1ef2082440588151eb62f6c373877b0b221bfc93787f699134af463047ab86e2089c64487ab1411025663083cb0f66208400e946718a61d84aa18c0528da2b1c5628acd1c4227c449e954717b6551461a8d5311d6305c76388e30cfa122c6e7888f121e069c0ab8c4b00de38245b98593152a2ea405d8094aa8b230caa2554790420074a9091d9113e5442aa2c371214151b6a36954390420074a3b9511113e238aa3bc821258d51b660284fd1145519e6308705104224fc37586e70b5e16d4095888f28ce51b486d8a9502e651dc03751759aa228248ba8782aa832ff41b88bd2aa7f1c3c60f553d979213f45e5553b813a025c2a6856caa73116ca8c5537871a19baa8bc6392a2d494e036845f0482494ca4585f8991314646a88d0719111dee335866901a21dea331c8250cc554962f18846a9f3117ca2c546da9820044436946c9c1316dc2848e091f1d0c2e11a82cf061549e620581fb09dd41b60d2875a9c7316bc8f84dcb8fc616bc4034d2582ea1bc23f1d27900dd198e22f835f05a20904185407d8796314c5e1807d101622546308821106e316442e866311e62b1c5398da917b61cf689c88e68cc7318403e8821112a0f2c8ed866280fb2f0c1e587e30f660074630807d18b2217439e8c050cc623cc566893d1a4a354c4758677182e543c22086b918962ea41f28d7a9a4b316442e88f3158e38849bb8a73178639fc12c825d180a314c2ae8c35022e1de44518c3510ba23cc5658a6b158e28fc5648b89169a2c3443b8e9713122f6c96a8c4b18c647046ea8931129a41b44b6902306fe24ac289854f0cde37bc0694663980a2f0c62986631147354c60b466398b221747378ac713ae21ec3318bda8e7b01f462c885d18c200745e183cb18a61f8c39e8d531eb6543c5ed9353045a42fc4798d2529f11cf603e8c5910ba31845e183cb0fc61ecc4518e7f11e6097412c8ac7159629cc4eb8e2114d64ddc39e8cb392223ca239ecc3518a61de408b8bc317122d34586855d10ee305c95e8c4b1eb62f6c71c822d217e2dfc2898c6323821cf46ea86651b951cf68e08737192617ac51a873c9147318495e93528cc74b549a9407d98c200745e183cb18a61f8ca92953700fa354c4759521182e19f45ed81a71d2e01bc2328c0480fb31846a983cb0fc63184a9b801d2a4a2f0c6298c1700fa301474b952117b501f61e587e318c254dc00e95250aba21dc20b952117b6198c95e8c4b00fa4cec0e984a92982436a331cc6107961f8c00e95252a422f6c20b95370aba21dca898c4b00fa32cc99d407d978642fc629822d182e045c61a8b89161a2fc42fc88a304be0dbc91f91c50a36219c4f089e71aaa29ac1cb8b8b0cca198c03e5537aa264d4aa9ac54126ed32ce25584a921b616d44358cb3100954ce8f88f070b5e116a6f7c05f192628e46f7553190ce154c3d34def98e2189c6f7552f8942128c86d552d895612a486d473d98e2189c0ee873ca70f53ec0749386aa57446ca8c55298132026c2644d65801e3592a93c5eb0f4d549641085af2a4718dc2f2533baa323d1499d5521a27223aaa8fca330c4d546621c843702ea5462a8bc823003a545aa8ec25d10d24922a8dc06f03f25312a8cc2d100dd545e4119510aa2b00dc01a87acaa27243c09555118b5e1792a87c6b10ced38de3d9850b1c6e007284dc2f921354b5648792d4aa0b17cc8c54dcb9b960e5aa7cc67d11d6030c9095409838206740fe451d942e))) (q (q (ReplayFast.packedGroup 6 0x376c66d8b6f16ae008c45e9096892f316440688530ec22d34586950f186a1a3c48988ed1a2e117431a85e5180a16441b88d0b15162a345448a731336364c5648a9f19b6193424b88f311ea2204113892703791a3e5d4950f186a033c4298c1707c21a3c602837108864fac737468f982e2ea4a878c35019e1cbc62c880d10a61d845c48b4d161a1b34a4d86472aaa371c2278513014223ac96286350bca16446858a8b12f238846f3868f26ed02863238e7f1e2e408c6e6831106e60dd40504a91889e191c1f08c5910a62e2458687050e421b9c2c88d0b15162a4451f89d71c422e1c49e917725564ddc9828eec85df01f462e88530ec20a645ed8b89169a2c3463083cb0fbe09e43d982ef189654444058c7d105e0614aa9806124de30149a98ff711e6194c3288ac7159229cc73c8cdb201e3212937d26f25c5554e3f38bdb18ba248460b95592aa63012aaccc9911cd5446a888c6100fa4d1468b95578b5e533aa88c2ef00fa318454ac92111c515f63238ff685df01f462e885305322f6c1fa8c6107961f74a88880b18fa555c35886792a1e2c3c88080df0afa149460b86eb152a0bbc3828e6f11f630142418f00aaaf31f40c2880b0e5e2ea45c48b4d161a1ecc3668c35293655545878c16aaab033c3b086471b8e146c4299555149229f454f92291dda220c18883471baa54c44aa555587c2033c6838d551c262bbc3805553888602daa88cc6100fa317414c83cb0fbe09e43ee801d2a221f9c4758b0f08824b1405b8c16aaa319e4a428676928f251c50b554da20219e2a7bc6b10cf2543ca42d101263d4c1618d8e60a3cb0b4490e43f598c20f2c03e87dd0fbe1ecc02583f508164c8462e91e518b24d4c82bc80d29c639fc78b8ac704a60ce4539905705510876195821d04ed479603e8c5d10a61d8414c8bdb17122d3458683cb0fbe1f7463083f52642312c3d986cd26a65214405882d18fa06140fa94f70d361ae461a86471d123fdc2a88553180a05d48f2930501862fc46e3954d149229f48528cbd1dd9553628d836f0ec2191c7fb8d5119b608bc0118931020e02e44c38b5302ce292c0da9535958e23eaa7bc3f518c20a645ed8761290a202c1e5807d0fbe1f74990935318ba214c02582ef11e5531e0e8872aa90b0f2c03e87df0fba3184990935318ba214c00e94c70d725212a63d35318ba214c33b9485986a191c9a58c051fef3f747fb533b856a332a990c40b0096244c0fd86bf1a0a5314391872524064c846a143f585320f2c03e87dd0f660fd45a68b8918ba2f6c60b8c59101a4cec62594850d361ae461a93531eca538c3238ac71596408c5398a6b06ea336c8e08022a90b4cec03e8c5d07ea3164406943907961f743ef804b05de510e9a98f08a67701f462e83f518b2203460b943907961f743ef804b053231843d986bf05de39bc7848b5b180a1c1424185f907f24cec21b92c50c6a54bc470801d0bca553c2c3533b856a024c5588ccb05522a2c1298e2112f50bbe3d982ee9ab712441da44fb84d60aa21fac29918c20f2c03e87df04f21f743f38c5d17b6305c6ad84412676248405b8c9911c502de429876117b62d345868c0509160dc47378ac7158a275c710899b13e23bb455a84fb27da109405b820d062e24bc4d489bd04ce0fd4721533b90a6012c3d986bf2676202c4708c7d193207dc0d38c050ebe055430a83f91db22fc299dc8530ec20074a88950f258a30d460283711cde3bfe8508ac69ab701f460b8c611ab624844734d5b80fa317442983cb0fba1f7c0258c610f661afc9a2880b18fa20bc6ad8c051cde0bbe5638ac914e6388473c82ee9ab705d497187230e4a436c16b843c85df220430a87b30ec2214c71b8d5a8547122c221837129ed0a6663083cb00fa1f7c3d9829908da0ffc475954d07fe11b41d183ff046e510c67f42999dfe2ea403e8c5d18c20e0c1e587df04f21ecc366829905de0fb4151892111ce238c231913908ea1774a4294c685470f2c03e87df0d9a1ecc13c838318ba3bfc5d4829905de0fb46308c59101a305c42987610546118c6028e6f158e2b145398a890efe1fc41108591298d0a8e1e5807d0fbe0a8ca4542ef98b2203460b88530ec22fc42fc83db16b62b1c5628ac9159a29cc7108a891cf224f43be877f26ee3c2c3f888810b960bbc2f58231231628a44d042a380fa0f2c63088eb1dc2239c62e8c59101a1f743ef87b304820a8ca9a806f0e8a4a5e2ee86e68533305c77f807d18ba214c3b08c6107961f743ef87b323b22484aa5806b252e54849c38c05101639bc5638a730efe088414c4eff80fa31841e587df0f66101477f846d267623acaa6cee1074652164058761044209043bf806f14de177468094e30e0a1b9a77fc3cb00fa1f743ef804b080a3174429876118c21ecc60b948518b22034aa68463180a39bc5638ac914e6388473c8efeaa9b317462c880d0096101447388eb12423b8435f83a32a6b1d8411082410efe01bc53786350bc6337ca9a8586a90b4764490954d2a95510e23688eb105a31f44178f5701ba51ac2db91829eaf05d47ab87e2a67711b4aa44a058e1e510a14cc47529165214382893f00d6548423a83a307520a6406e819f140a1ba43fe821ea52f01aca90806926761f8c971832d05b21c8c3929296aa9f169c2d5855aaa9731f400e954b11d5) (ReplayFast.packedGroup 6 0x4adc9f08a7d1032205c90441f384a201f43f081f3277a2c7a0f9c6bd1232100ca97951b25ce0e8c11d82f9060e0bfc6458803100e139c2778aa5066a16d40f9800e9bbb4e5c128807d0f66315461b8a1b0fb63772684d3bb17e5286e626869d0c8e1d8462f8b8d16a22c4461485190a9a188c1438e751a121c343888a1b1432354466f8cdd0efa4adc17890f89bbb3154128807d0f662f143b08c5f278e4d7442988f3158e3884717904695232f045f79387223115b60078a90852f2f045f79387182a278475e425180fa1f5c3e487d50f66301c5888b51171a30a462a8bc50ec2094414b8c4d26ba1534351922f27be2f7495283711c321944329856d17561aec463958517e515b62a6804307c6456453789ab13a628646d4828f216237742b685cf243148be5e28c07118e0a845f98de9245e2eaa128c07d0f9231543b087d51852301c12887d70f664e5c61b95892a2e191c34f9455118e55d4abe545597ba4a941b89454ab1301f43e493970faa231c16a4b2381ce102435d8b22ab0f38941e1558587aa4a24ac1ce3b14f9382676b810107ba3824528557993862702abac40325ce35f2a59c9150faa1f5c028840f03f61b040a9875d2406073ca595455933229bc66e526f8d3e1a9c5ce4db983f61b040a99203039e13a26bec519074a0e8c06182211af900f610c803c8e5315346dc425180fa1ca448b88ff0f923f243ea87b3180e30a49eb8c1904a239ba394c72900fa1f247e487d50f664f5c9ae88c728a91ca603e87290d661d5433b889700391ca603e88c70e51482668392091c151ca603e87c90fae1f543d98728852f1bac359829724de19e2a2dd45b17f14826abc866e8e533f249cb95752412367c53e8c07186e1ca45f95209976a308c60d8bf717c6191c9049050aaeb55fcac0910d10ba191c2a68bbf2aea2fb2ac0c85d184555fe42e8c30aaf7278c710957aaafb301c96ecc29178a306496e8bf2aaf7367c46e5579832e1c02abbc3d517b555d61bb95739b624a22ab8c3dd078155be1b888c520bd55b64f18ca4939f0dc445f8991139e2a346e78f8102ae40e28c9c1070192464aab5cc031762383c5fa556391d6349c3c59562aad319f4a7d8d271a6623aaab3cc1517de3af45e0556598262fb475e8bbeaac7067c1d45561994a2e92aafcc4703ca2e92a0cc2452831557687d86eb060a556e0d0806eaaab12146524ce58986131418781ad19c9554e5f48be5178e2dbc5ca554baa4216bc400553b8ec22f52a88c241291553de2c88f818ed23e02a21c5b5164d50c62a9940f8aa232f223ecc9705f611f29f5c1c5039e054a394c3770e514e1e9bf8ddb17dd4dde1ae84e4a37b503c8de5321980e30dc5f9864706ee2662982cc371c262f7296ec54d25573af465c9288a4df07049c7525397f24d1c7d78be4a37b1bac9c7867ca2ef200c0528796a1873d1ca604f659d7a2fc26edc37714113216a9d8b6c952b04247304a918022004c52a47dd98424a84617468f97ee12e46e243cba56e306a177c40b09d902fe2db80be8533038c51740a1996e39e442b92490622220a03ec3cb18a6028447f8c61079601f43ee87df18ba240c4808c1718960a0c990876110a636045ed88c3161e31644068ba917122d343d986cd186a033ca4d86471b8e146c3428c0506e23f744cd905f149229f4545855324523bb46858ccb23160c5c86242838d0a0a0a050c3cb18a631841e580a1022e01f43ef82790fba1ecc36688c318ba2f6c429829918960bbc62c880d07ea248425b868f158e2b145648e21151239e49bb8d0b1996403c44188810bd213e418782e10696281e548859e8d1f510c62c43f591ce238c23191390bc6177418dd46b0cf90bbe8ec892108da23ac9c38c7c853302841e5811700fa1f7463088c317b6519c5d488b70fbe1ac433c950f01d200742f1954b2272210c62c943122de09049298c1725ba2d6c5f881bd958e278c6e140a18796314c1e5807d0fbe09e43d9829907ea31745ed8ba910a60bbc62c80a1037a12dc18d8c3526a63d94784850b158a19f454491011a16125e2c886ee837b1ecc1e5807d0fbe1f742ae8c6118ba0a645ed83f517520bbc24b80a11dc2316413c8921182e06f461a88e726a60c247b2806f08ee142c2ee920d236906f662581e507c220345c48b4d161a033c35581bd1e123c5c5638ac5068e25e4347813320ea46f2050c2ef07ea0a641e5807d0fba53dc03e8c5d05de3164406885305322f6c1e587df04f21ecc3668c35014212dc5038f651cfe3c2478b851b158e2b14564831114e62a2473c8b7f1a1622041a585e923162a4651489cc940f318405089130e0a3992050c3f517520a645ed8c35019e1cbc03e83cb05de317462c880d0ec22e245a68b0d0fbe09e43d986cd182e526c32395551b8e113c2898a910141160e5038b5a892f01f462e82ef18b20fd45d4829917b631841e587dd0fbe09e43d9801d092e2a5425b831b186a23ac33b88e309b64d4c2c190568637312c4068b89169a2c340de8e7f1e123c5c563831114e628fc5bf8ce10696430c4e441bd989620344298b89169a2c3438286e70b22342c5458a8d151229cc51f8e2115922a7c66d8b7f1dda23d444082270636430c0de4a958f660f2c03e87dd0fbe09e463083f518ba0a645ed82ef003a125c54a468f8d560f846a88d071aaa)) (q (ReplayFast.packedGroup 6 0x567497385af0bba1764acf46c78d8e03b41d292e70b5e177431b959f8b4e229c458832910e903b605e819f01d956761d28141271e072c2744cb1917a32c41d2559b9cc21a429f4cc19288a4fa285bc377216d565662a876105a9564e6228c2d17a62eec6238be90f724912ac2d397186e37a48b68b1116a22e3462a8bf3178a4d745ee876107aa405aabdc7bf1779518e9ae9462838301f40e082971d56235c33c86eb0cee067c00e8c7d29a153165e08c0318a22f6460a8d1f2acd4f865ea880d17ad4e065ea8bad1dd22f2a836d38118650a5e03e81c1052e41b448588e711c6349c9e7c1a10dd541b60e0807d052e418ea1387c9284a1f443e787b320da4a1481a8853279e2ec45fb8bfd17ea153438786230692418c54e8886a79f40d4031908d241322d4735854d0e1e3b4c2458c0ea11b306c4628bcca0db232c3764a05a872509484687692af62b1c50293548ddb239c6d79138852f01f40e082972412242c47388e320da0c246608ec708ee210c0d081a50dda1d6c2da94c50c7d33064738cc11a2d48269048297038201f43d993cf0fb61f5c8b693f1206a4f845ff8c21185e31145f58495120256129f0c6cd27c2509492f53f1986631443b088c12b2d4f3e9048297038201f4ac987d52b2a4f3c0f9928f27e154fe4828e96a52f30445ff8bd5185e31145d1848b0855497e3b09297206a214ca5695412b3654fc28c925eab3755d45e653e1a52e21dc3668ad3121a3f8c405938d287252b49f089012a832bf45bc8e75183d4f863b0953f0a324f82a9fcbf72a7e15f2a56cc2d25220f2a9e7c87717fe2f546228ead120238c20f9d2972b324f3c48081f2a79f55045dd8bd3279e311a0f9c87703e6018ca568bb117fa4d669ac8e82ab3321dc6168901283d565e6128c490d52134c9af92ecab2b0a5c0e0807d2b261f546018c3318a22f645e0937f11821d841b8899914de274c6d4887b10162b4c60a559380fa07043f0959192123992ac7cbff17aa30446228ead120a01daac6cc2d120a302a94bc8c311822f3a14bc1c100fa1ecc8fe9209252e0a5c3ed8a9184f2458c1c194312a362a4294bd20900fa07048b187b3180630cc628829711821d843ed958d184947f648588e711c64a5c89c4a91a3fa50945485431ab1e0e0c8ec928f11fe242c81a8a91206730849a49033185d2a46429916517ee2a445fe516590a61d8481a8ee5158e29cc50e8a4b1c423214a8a83cb0f4e1ea44608d7922ca54fc5f19431214945964608a1d14e6146466e94910efa0bc4104837722ca266aac7d163180630cc6288c2511821d84ac6d16317de0ddc619938726fe292434f8ddd254250e4269958b92164762ac4c90b1cc956163238728aaeb1c3c1434a91a5224ada14bc07d0382458c3d987e1052e4824548951b2aea4fc6a1293f0aaeb242c35e88e72a5e44e2a8dc90d1b012a467e48c0318663144a1c88c11521543e4068f16852f01f40e0916323b24a3c47f890b052e231c9f8d3f12a032ffc5d88bdf05962fd29f8d4c90f664a949f89501176e23045de5501a8f223041658be4a99331145dd8be90596303a9f8c7b3254a085ca3c93f1200f214c387906a842f2ef410b8baf10a639bc3b09006a7e34fc4a3cd34917d60ddc12f93f987b238a29f8c7b31032205c9f8825f1d7a279465b8eeca7e31d845f28ae516c22c944298f851cde1c3c323869d253a3a245638acb04b21544525899b14d62d4c05991c1190d4a966088be11766343c7c2870f237b097c94e4297980630cc62888c10ec2231c14b516392124b5a268c3d507c62e52128cd43001e4e0a0f9c0631791070603e81c10fa21f3c3c481f304a2458c8bb88c709a1458e03e81c10fa21f3c0f9825127e630dc6148bc527e2153432393c7277a231c5f98de904ae097c7048baa84af246436082569bbb36c46cf41c180fa37740f98251254a1f6c9fc950f0af2458c37581c123794ae61138ce4a54b01f46ee81f327be094462f8c5518521d842a68ab514fa4a446a88c4d1c6e45da917c1572571347e68f887a9bbb01f4a3c87db03e64f7c12887b30d9a3772808d3df180e2c445a88b8d18be315461b8bc5254a4f641b887610c8e3f7445f899914fa2b144ee8a6f2a3a54c48088b832032375447e872112a937766ee872f245d51e60f993df04a21ecc9048c0718aa30dc5e28bf317ba4f643b0864704be3f7453e9248a8ab2c445c68c5f18aa30a49ec8e74a88f0cc413b53d990a6317a9ddc85318a14c160479478a45f2c445c68c5f18aa30dc61488531ce948669828baa9bbb315450d8c3683e7094490c81f30f1201f46ee87b324121f449175219a43207cc03e87db288e396403e5219a43207ca917d1772991486612887e100fa486400e852f10920c1c46991e8a433094403e87e10d6e19da904c8c700f945de3598676a23300449ec50f9a5ce550c2744d919b221e9a0f9d0f900fa07cc3e7825126ce1f3c46588d10dce17fe3aa85ff0bb218fa846d08d11724a2a87cc1f304a2377603e88c70fa21f3c028878911a6234449f92832a021e5c11f82db0b6a16bc6ee806f011a0224aa180dd02e6480c08d80c09bbb21cc8bb4d099c42292c616870f210507ce9cb8ddd186e191c62a825118be2e345888c070e5e01f43d986cd10a639d461487db178a07cc62d88c71a1139d632385190d3e) (ReplayFast.packedGroup 6 0x4e1aae2d33f17fa12e46018b9717be30043878f0f1bed570e73c87b52246388455a80370f6a23045398d791496191c2a9855113360ddc1be837f172a2fb44939229101a028463855c198162e74aaa8be4ab772ff425c95baab7f45b484f926b1dfe3b92adec5dd10855696ade87b52b4956f65488a04ab33091c3c955939dca2b2c5358ac71c42292c4f19593181e40468088be8ab27191c3878b531d422afc39d86910762186ca0781e51c222f82a07cb9517461ed4a079248a95b4cfc6168c0b173a30c438792111bed4fc6601837127e141b660a848b20d9528ea518bf9118a2f22a51cf851dca2b1c4f19253118a528a929cc0b179e456c929433da8720cf42088f7f1f9245b47728ac7158a266c9c395930096191ca565593a8723b947bf8fc9158a4e1c3238c2d186230bc3da870f20ad4f3e3de8e7ea3fb47f447388e3061233049e784769ccb399422454adaafe30bc89f94aca8f330445de947918a15646acc8c32a77f3c9c9df8f7f1f921b0c46f83d122da56445748b6517f22ca45fa8bdf0e1e123c80b5591a2da3e147bf8fc91e4e1b0c03188df2b1a0f449df890515da2da45968be10e1e405a9dfcf7f2b2547ae4588f5d0c79464eac88448a13f2fe45fe84b917ea2e5c5ef870f22bd38765e989051795351e5f28c2d18162f3c5ce8cb99c3a351c5af46c799721eba2ecc5d90f7e1eec5e045d9984a1ef45da44879cbe091415982af06ae09da224c6c70382121c22484030bb22464ad588df0d7a427c97386e727de17743c8509f874a03b43754e0997f22e745f2945b18362edc9a381010a9a499470489e51172525a2ecc1c10d8e112424384030bb24f1c61b8c4d18be4d749ec869d0c8e23cc7358ac7185228fc5258e2100ca411c61b8647189a1a7434885510a82317c5a88b11070638440838bab0d864a9c84f8bc50b0a1ef4717901b0a1622cc6468ec50cde25a437f80d29cc70914a4549498ca6252272fc23f23d50f163d283c49a13214c3dd8d088bb3121c2ec8449918e1122225cba11cbe2e92224d3f3090e0704366916d1cc61cbcad58c0716222e3461b8bdd17e62eac35083d7020237a47538f6713c211242258d071c2651fc7fdc5d10e013d9e06783d71ff5398e8b693f3090e301c5888b8d186e31345ee8bf30c8e1a747318c5f278e4d749ec93bf0afa269c8118de91cd610343b68ac718b630a44f18a4b16be01943488bab01ea04240838e610d86012c789830d270607bc7b34e63986e313434e8bf317ba4fcc24386c703824d746f495bd103e56c43c891930a162eaca3f8e6316bd56f66f493f318b64f9c3b4919305a9499e3619266ab77397c60055b9922e2bcc1b185771161464e36192009cbf1c3c81144878d8e07042438c07186e30643238e5f23264f649de8e6f158e278c82395b7aaaa3af45d58bc508124a9a8c9cc19122a56b446390af18522fcc5d5944502622f1272fce5f118e30646038bdd08860dc49f98c370c8e2d445f9848507a6464c9de94b5036e2b1c56689d7133624f474e91ad1245397e4638487122a2f749f98c370d8e0704ad68e5f2b6356c41f44e5f9832301c221864718b6397c3b48bab2afa56d63608b46a88b091420391eaa15f1b0420488de87d3207c3c8879327de0fa272fc3710832274c4cc876918b52d1e20888de9137569c1ed8b92890f1b1c0e08c07186e313460c869d0c8e121c449935d288a13f43948ac71852278c52586910aa2154c4638bf306ee457c75e889b17562f1448f8f269137191c5c68b5116220ddc8af8ebd1cbe2eac5e283d1048a3c9c02582b31136368a243cc370c8e30646268b511622301c36387730d9a4fcc5ee837111264d74a2284fd158e2b147e18a4b133627c437f80650ed61db46e780b1215d10ae22183710c8e1a740f280cf07c210ac20c8b470912121c4e989db1aaa36f45358a011d92132c638834720e956ce40f87910f264fbc123823f05b556c640f87910f264fbc121823905b556be4f1899b0ed25592ac2d3ef264352240528806a4d730b46058bcf173a122c5b990b1a05235a2808d55517411b1e62a8c37180e1b1c397939703821b34ac28919202230a43db926b28a9404648c8c550ec2301c9cb91af0d7a317c46f87b507a20fdc201840d26422f748088bc513a642c2ac2cc370c8e31543b08c070d8e4e5c0e095af277a5614a5a55af98aa2454ad68c2924d749ac2b3c69f0c8e1d842b355ad8d7a3cd2ad5c9190d824072ad4c6e70dd611ec99586bd00963c4c3a9858eaaab0ddc1ed95548c0f11ec2c285070c0e156a956c5410c2a161279ac9150c761d523e2c3e30f8936c61b182b105660864956824f09de0c1c79a475186c60ac4159821904ee0ccc19888af0ea213b22b3cdb10acd569e1e983d7173156963dd8c208afb4d742be46c78d8e4f1c9cb8c07186e31549ae93d90ec2191cac288f2ab470ddc50489e11b85568632384fd2b3f3f74562559d860a01ba363c6c711264e5c6038c3718aa4d7460c87610c8e13f4ac2cac7133649ae1bb90468d8f1764363840d07ee561462646c78d8e31322b3c6470ec2264465385190f6e4adc2b3877d109649aa363c1c1122e237c2ec9397118e45b436386c316222d445c68c3718aa4d745ee8bab17e637a43b0959587ae405a363d3972b29176648b81c10806237c37586e70d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x31648c98c61104e54743c88531126956fe0e08c4b186a30148c995bf2b0b2404ac255c3918a034437f866cab7f191c46295852b4b4d4cacdc8531fed564e46287c52b12324c83a80d10cd9562640c822f19b556166308d5318b9464e0e08c050706464aa8ecc612426314a8dfc8c5237d0666462819888a31a74228442b918a10aa73ac8c11ce9491646292449ec720347b15319903e4c62833c90b20cd3d9e1b78f669a1b1f2c68650dd88d643728e1c90123853df64818f7ca86720bca1952b78f6e4ada9e1c7bd278542f646290bc92b70dd44ad533590ee50e26d7c91322de36bc68b51cd877e04240839334a37f0f848df41999a5e06626f7cabf1bdd11461eb84508e6302643984fc3918a3f0a215c907085539d63e08e74a12b448c84a457d918a15f22a5c8c30a95159e46085669b63246c6d84f579eae01ba777d1cd1ddd32c645b8cb08e531a8c39454eb917653aaa3fd3f328fd445634f9114a0cf1acc833422b8aa608aa7b3c8c51ecd228e3a588a281431ed405054b3a96656aa1a7c09b069d539e1ef94e6a4f7128493d545fa8be19da8afc64722bd32563fe8c94a35f245c8d74dd3916e374a8e3c6ff238d470e34e91c2836f0e0c0db4419918a10628c8c8c12321409e3a6902686a712841a94fbf8f7254723e2c8c11f7d14ee036853a8d5b1ab43e253258ed24c9256ac6ab15a94586379916092b719344ad4e8d882e3a32950c69f254102561ae8094a61f192498752b38d464aca583c913160d226e25b889aaa0b1714a82557587d633fa2d9c0910b65462e2e2918aa1ff244c87f51a78a0a469a9f8cc931baa31c49f88c8c9e2b102c78a54c19dbe147aa48c8270f251cc60ee87312b351c46388943183ba1cea9f8c85704c21ea29e7c85700161ea292fc49110d223ea8c9c1c1213f1b34a098c63161a2d3461a8c4b17b6305c9a98647118a0dc4221848b09fa2b1c5628acb1496266c4f88a6b16a61dac3b693ed238243848638eb49ccb1c3c7844449903e530219ecc6103831124ac4919308920cf4947909f0d9a0704909925f118e4a3ca128e65279e214c1c190351dca2b1c50e8e2122ca1eec6848a91286251e43b085191c5e52428b2c85317c63024610923f227e45929e7cbf917fa2fdcaba8bfe9ccb40d4732525fa84a4f3c819d035206644fc92f53cfa7e22f62909c8270f2256143c9509f867a464c22481c1213e426430381c108920cf484f90990aba4a3c8c9933f2426231c9298bfd09722fd45cb8bdf10a61c3c787929aa4a75094808c853267e3b947c28ac713c657044298ee5159a24f45658a6b158e292c4f18ac92b2640445cc95cb17c140464f190111496191c87b8e2113c6214c3878b5323861bfc55f86910762154c2a8940f03ca555491480fb17d623043b087b513360df4730892b068202844a682f3098d484e99f94251892300c5848b4918664dfc60a8ba709a631443b081e509fa23045638acb147e292c4cd8a6b1f7e1a441be837f0e7e3b242a88927242d427e224833d2326070484f8f4d1a5b209c3c887930442142c947942520da34b442992529a5b4cfc5fc8bf5172e2f2406783e1118a34b452289dd242643ea929c8270f221e4c110850b251e231c935933f1dca2b1c51f89d71496571c4628d2d17322e542218e42a13f112419e919303823d347bf8449067a4a3c8c99425252e231ca12916d213e3e14935939f2147428c563506da0da300a84cc8271b2a1e4a7a6c607104e1e443c985312ab90cf6463833c9ccb3124601937f182a30942458728940b122c737907b1b9d0cf68c981c10892399447f890d12163d3419e94390812494c84c8a05254e56945fe8bdf18022ec4387825f279d56967728ac7158a278c54495a4940b42640e0844923263994486890b067a40d4adf82450bb22812adfc6e727de1e52ad2c4090dce4a9c2c895651f02202c7789520aa1b278c2048c0b17ca3af49538bb6a133070422491931cca23fc486890b1e9a0cf4a1c92530c0e40d4ad246078d861b9c84c8606a4a710246018c3318ae54343b48ac7158a4e1c4f192a72acd0cf62248e65121623fc8b6833d17f22f2446295ba867b464c73288ff08922434485943922da3d347c28ee5158e2b3449e95bf067a24e4848c69d0c8e311c5e98769118a266a19ece6511fe1124486890b1e9a464c7c294391dca2b1c566893d22da56fc49c833d0c8e50e47728ac5151227c456389e30dd61b9c0ab932b0b22109c22088eb1016349c7c0819d2aca3c4c945493993c645b46058bcf17ca494c68489391502306c07a9090ab7f30cc9bf8c5709a62f644629022a41323147ee4f4d918e1124732890b232657148c984491cca242c47f890d1f0a4e7c5638a4b203e278cae08acd127a4cfcae181c10c8e56fc7a683772b964824459844a9e9b242c4868be117d22e54837870f175e3d34a4952098c8e292c4f1890b121a23fc1bb899b2b964824ae455cbaaaa04045a98c0eab9324345cc8b9b1d7a2e447a6c245080e0e8c4708f4d227156fe7c2939f158e278cae08647149650e48b695c7118a56fc225876916be2fb2ae3cbd317262f1c0808b52a03f4cfc9bf8ba709a6407aae1c8c708923994485933f1f92243447f9193287257147728ac7158a278cae093872b8630445f595551745570e7728ac72b862b229c3cc511182) (ReplayFast.packedGroup 6 0x49ac7be92970c7e1d7c34d88c506e2191c8888e190a9a4d7c98cc90318114a5e7be86471efa23141b888bf141227a45629319118e3e1494b95668827237c4638412a633499c4638f850a7e4a5e42988fc9efb302c619848b10a623f45638acd13c6388449e8f7d176e4a5c73b8c1aa52f499c945c8c72b8149ae48588e70706238c1848477034a0614220837121962084756926b2252191c4e08a0913862b149508c092b02122c47e51298d7a44a2935cead06e2302c57a8b35185e55fc24588fd118e2b1c5f289d713c6266c1e98ca50ca2194c7ed4d2b86e202dc0f987230e4a1c141c193f31a5630dc32389c11412270c56292a11852464c9ec923591fa231c6f451939fce1f5483651118c8e444434f959b184944461b886471c32566c9af506d8d7a18ec5799033809a47fa7f3c9192b5607ec20786c12b8a1f5c028920302aa054c0878d4301e20d6c2528a9a9b6310346d88af29a570e0c9f98c370c8e568447f93bd1a56306462a848b1fba292456292a111fa30a442593d70c764c62695c8ff0c8e0dc46958c191fba266452489d3254221ec6148f27178934ae323837118322eac2218d2a99eb24543ea863b19e93afe6088419174510ae1ac919283e702dc0f9842b1272301c45c842b11661d843b48ebf07064f1c0318c370eda1dac45d87051fce573c81a8ffd91723ff462f4fe7989a0e0c9e3933f16222d4462f93d9175639ac4798ac71f8628fc52586fd28fe2d4c28f80fb1fcd3afe38290332b8a3afa819cd5320270e0c799cc550f92444275fcd53267e231c5d58bf31bd23844757ce1b16bd3a4e48b840d06c63d7c39581d31e6510ae3b088b911661c141c18eaf08562ff45fa8bff0d3a3afc7498c029d7f432c603444b814a200a215c38311663afca12806311723abc3b4876111761c1436690130856573c81a844b0fa2484c945444ba84a40cc628442b87065094031933f252e41b4a5c87d1158e2b2c51f8a4b14d634b469790f725fa304c623842b0895404e1c188b3284a018c45c8eaf0e0a5724ae79035118e3e1491a9013189148d645c872918513afe3b48761117222cc75f90cb246a3f2275fc3831d5e224c03187d71d7e573c62a9111ab62316a75fc89327d13abe5fc8c0b185a5634031926b0916573c3948c1a9273509c9478fc890f322bc75f88a88afb30645d58bf3088637320f9c0b71272550488888c503e6300c5fe8901180e4a3c4638eaf2b7507ce8888647118a550438283830d9a0dc42be9469284e4a3c569880b133626445638ca72b2256544808c4510f2573c0f955958e0a538aac8c8c52b2e3144ae78da9178151a6462870507064f1c03195cf2ba115f61b88647118a15f4947899b14122b1c52488c7203e4cd47fb88fd120251a22bed3c727b215f2888d5410e0a30cc616890110a623cc5638d09183630dc6198853185a24044798ac71c4229cc1c19427251e2b4c7568c2f1862202cac887b50efe3bb478b87db081a4442aa0cd53180e0e0c6a993f30e0a5504aca95c52ba340d41b893af1851571620786c322cd56566a98c36aa83354c3828c37118e0e0c9f98c4d06e22c445c68b51175637a4aca8bf29a8f003c00995c4927302dc3828d47127212e46018bf917fa2fd434e8e93918e214c5b28ae91d5e2f7c24783d325362b1c4f18a4b234a0ef41df8691165f09941318b2e90f31ed460f95412542146443c8a491aa23a4a52dcc51227e296a49ccd47284a02dc6a389390e0a2314323959eab9f1b0c02587db1f5a1cac0e881c71e25567eacf94b8ab9b003c009801114c1296e6288c250a324a8452d8a48ab970f845ca55c9989a30645888b8d18be2d442158baa92731c141c18c0b1866503424594b924d62b1c566893d118e24e2ae2c011155d3f6e1e98e43072a089c7ed53bf909a30c26a3cd47180e4efc5fa4a5b9aa2296a9dfcbfd17f224144628909070604acadd91bb918e45b26a3c0b70e0a0e0c1b88d47118a571447f8893219646ec9df90352b924ebc60455c9a06a191c4628371118e282470c8a49158a1534a498dab183d4efe86587d5118e48d49df51bba67e224c47f88c506e2191cae48c0f165a2da45cc8c111fba033c45f89991492277451d86932b8642f407d80232376239aae4c647118a0dc422195c91a5734ac20c55c9920a2e82ae2c0b71a8e1c14ae255a1918a568460c55c5918a0dc44638eff1ef54fa69f48c4c9a8f563461b90cb18161c146a395c51c4613f2865c9092195571648483831d5a30bc0318f27183648d4abf92b69a8f0e0c4638b031a8d496e2f08640a3271f5c4544ce98ca2154470c4b078ec21da46298b0718c133061ae82431e29273e46280cf217a33a41cc433d918a496a05bc0b723260704630891319810a5e5468990816f070414b8383067a02dc3b0876918a63164a4890fb1d8e557205bd193067a070460b8c35052e02dcae28c532a0e273aae2cc052b8a273e4818c5c816f464c19e81c1182e301461a8647118a02dc629950718ba3f744298ac51cdd02de8c9833d0382301460b8c350c8e231414b95c5139e31746028443070606dc05b49cf98ba3014406848b139d571622183710c8e231448785671332309c4e9863b08321d5435f8ba8ab7f14c4037499f918a37544a68c8d133e03241ca839907be08ca8c9c1c1052e56fc3b0876918a6)) (q (ReplayFast.packedGroup 6 0x100c453883321f22102235cf05122e546c20181c103a6071c46384e908d64b9c803939703820b563828647189a2fcc16a869d160e4046ae28baaa00f1f2442087910a624fbc3d04f05aa3630da696c1c10e0a2f3c5e9864715a62f64429890111e62b145ee94271efe46ec5044ad39aa62f724e7c9cf1172070438280b70ec21da45698bc917f22ff45fa8bff18021a747828c03120e39ac5fb87cf2132301a569c9cf0ed21d8445d88b91166070438280b715a6509469690072022418c84c93d3158e231c8b295aea02350946289449188a1ca461088c7202251e2803c1c10e0a30dc4638c190ec2315448f9425189a3e1445d88b911661a745888b8d16a22fcca5a8ffd0456457c56387cf25c22eac1e88f249a5b509445981c117ba018ca9d8bd720c6484cae78d2c95a70704382900722c630dc4638c1911661d8462a87c911261da445d88b915a642a485b8be91776444427e50b79f0a224c34e8b11171a2d445f98bc509fa08ac1ec909fa5c22b1a803cbdd219654ea4e7c0b7139e2f244638bf917fa1a745fa8b6515d212e40e0870517be3c14601890710a6123c47d8ac7149638845a98e110d1e1a445cb85530aa2573c65e8bb10f7a1ea2782d163180d273e46389ce95232b1c5258b52939f02dc4e7917103821c145488f05181e2fa46248bbb23da0ddc9fc4f05952202dc0e089cf22e242dc323909f1f0a509438286cd0d3a401c831909924a64cd4a77872904562b1c5628acb159a278c5258e21151229ac49e88dd2aca2d4c87b869125fa470c07a83b10aa249ac94b927308121b0c72f914f01b2038c7828e16a29f0e940a78475229d3c166938f04a52f2ecc9e18be0a4e72d2c8e69394a4d70dfc1be8377125632345f08a27238253cc6f15253aace3894a775007952202dc0e089cf22e242dc84f8f851ede5094382947924a623043da92a5042e49ac803880b2a9549ae99a8f63247e2fb2548c0b70382273c8b890b7213e2a448b2c40703823c7c83182451cbe09dc15591a107452a4605b81c1139e45c485b909f284a1c14929901115221eec8b25011ab9e4042929d4ef270e2b1285bc6471f0a50943828bd3179643448b68bc72a7a1ca434e8e67158e2f345c9899b2b9e528a84fd171284a0704382891f17ba427c85b84092b9e1b0c46f87cf0ae148d65d18beb2327384470d9554a2e30704382917122c6432c70e8f7f2a7a191c26e5171918e224c382909f216e573c60c8bf3178a3b8c888ce251d7942de7c28893189a30a43238728a13f4cfc60c8bf3216e2eaa583c3772af2384253dc80b1151273e0e08705016e302c5e7958d09fa2b1c61b9163139e30bc83188c713c65434ae049cf918e302c2458c330e0a5634903877309fa2b1c6848c1b24a6573c9a3457d8f6a3ba453d8e2e816f02dc0f98c35180a15f44e78b0706e2191c4628b4d17121c143668fdd2142266453e8ac5151629bc6308daf18a6354c62e8c6510a62ad4a9888fd0aa243b45058f87161e31627c3cd0b0ef2167a4e7c1f3016e15f403e8c0506e230d432388c50e0a305c221909f0ec21da46298c5918c2541c413951d017e31744718f8712061d143a48e310546163451f89d70096273c5d4509f982e122c7ee8ac509fa23f447f8c611206217462e812b18b115f60f980b7213e1d843b48c5318b215f463088271aa600a4a5e93e4a13f07cc6258c05186a191c462857d18c2354c62e89012b4915f60f98c050706427a267c3f9261907ce05b81f3099e15f43b0876917fe30046039013921640da2bec7230e4a1c142be893911761d843b48c372222404c9ec8c292542292c5639234a22324641c186bd23263ccc62a87cf118e237c1e88de927b22f1447e8e2529e93cce2068ead8fb6237a2bec7230e0a0e0c2be890b11ce238c22083091d8e11dc0d29111121622ec45c88b30ec21da47568f330c7e1d7c34d926b104e315c6099171184549ae3b088b9182231446109171920639aa888d0cb1efb04ac7e44f33921644a4799882718ae304c48188c71c623c9c7f44f33a776304462888f912062b1c71889d71e4e3afa756d37d104e30ba2bec705186e0e0c3b087690afa3ccc9de94b9158e292c695d2a118512d1e67692a08afb1c1461b88bb11661c8c39286bd168e4ef4a5c8e31158e275c2be874d1832110c20c8bab118e1044939457d8fb61af446f8f2707f615f25a3c7690706296c14e8ad3903e316a14ec6bd122a1f5446f863b19ea22c43c9801105fe0a741244a5b8ec2315226cc7d7168d133e05b81f30e0a136425c8bf914b624646039427251e2b4c6a9916f17fe443440583091a2e4644ade85e30bc2133c5fb4a5b97f20e0c5fa8c071216238c473830908ee069452d8bf72542293465b8d2b1806214c73b4d2b90162fe4865882117fe44348c84a5b921623141c191291806240c42988f309bb2b1c8dd899a89b302dc0f987230e4a1c141b88d2b1216238c47383091efa509c9478d531a2e3ab443795bd0bc6178488884cf0c8e296c4e0899114124cd44e18cb7151a2b149508c232b9a30844748ccb11fa3bb45da82b50906094c8b844cf8e461af43af84cf09b2237c3ed88a30dde156c00b84dca22355fc88886bd0d82231c9ee5111918e1d7c5f2945b03f623f45ce8ac707ae55b27bec90b11c6239c184844107063b1c23b81a5034e) (ReplayFast.packedGroup 6 0x15ae2ae87b51efe29cc5258d790ad63d343878b5310a6191c525869d0ec21ed47108cf104f2478c3d388c71bde2afc53491229bdf388434e91bf281d15ae99a870f0f6a15ac04d950f170115ae34e8e210ec21ed43d385510c8e28fcae18a731af2478c8b84045a516405c022856b178118769058cdc8ad750942b58ac7272a4e7a2b5c7b9045a1d845c28b0914e6278c71093b32a62144c9524045a02e50949458c4909a6471c34e8761170a2c243238f7f04f24d6c5018a67158e399462b8def26be44fc61286910a3218745248a4d1aa2341c635877d19ba42f42b582f1008937be80b942509a6497c5a48b09189247442ae939511f6219c7a68ba703ca3dac881844d1bdd3d363ed95cf1e994e564638f0ca6b71a745c28b090c8e278c525930d8d22154c2a892a5a4da422a945d017185a30bc61988530e1e1ed43b08c0b16e22bd49358ac713c6388455a953124e715447dc926d86de123c1e991cca4d74a6c7dc4e4d909a188c5b387bb1c9946fe51f897913ae46fa929c3411105478e01b8033006a450a8e8cbdd202e4f346268c3718322c445a88b8d27b2315462f935d0c8e1a743b087b5238e3a2483085530aa2292c71080651dda32f482351bb8b6e4d6a830c7610d3a191c3da8e890aa6299c5508ac72386497c759895520c237528b8c7b50ec223cc5638a73147e2e1c4cd95890f8a478a80bc2b7202e459648491daa02f2f747bf901718a9453e1e989e3149646948e283bf28161a4280bc761118e405a888c8f711e6120c4258fa8a1f31cc439d4d258b6a34948615017989a30dc60c8bf316222d445c6935d091e0f4c1b79016a1c305ec37550078b6e0b6404347478d7a1f3c46f42d583821c9439188c7080624643e482d511be56cc3a38743200e0d6c2768335115d401e43a84b5200d1e8e0e088c70e0a1e8ca8d8bf3092a0ddc61b93970c8e409e62a93d90ec2472a3d1c8c72a361e8c61b4ad386b621b481384ef25ce545c55147a383821c8c16a951b272e1c143238ad325421a7c5248a511496341c4f48ac71a5e2fcc1bb8495141223f43b0876b0eda1e8c433886916fa2d0493290c58212041c6394ad3aa3630a24bec6c12405137610b84dd284e2f7226ecbcf16ba2b8410b89190e5e1b345ea8f7f15a62f648688e7517ba2f3494786bd1e66231c9e54217842e2f245fa84dd20d6301a2bec3d922d113760e08bf90e0a2ffc3b08c0722c6242c46388e31806239c5ef880b10a6240c89c848f0afa46442f185e11d022ec45fb854112f90b563ea8496842f0b5410b84dd20d7242c37644dd918e13743b4906b03821c8c3e484972b66316a26ec8c709ba41ae0e08705186e4ef4a5c8ac71496278c9508bf3183230a43e795b689bb070439187c9118e125ca22957c892f245435e863b11be479c8ff421785aa0704382849709ba458c48588e311ce47644058ee1088244e47e485e30bc232fca1c88c70c8e3e1447e8ac7158a292c4f893872542085c45b89cf884e055c37742179f0a23f4563899b06ee2f845f58be312063a0483586bd0a82085c936905489bb296c24b864703821c144e788c709b9418e44388170c4913769de939709b9273e24b81c10e0a231c48a8647272e30645f9837722be28245d589e1215e3af43eb8bc489bb3f645f9449783821c146058c2f091630dc8b1890b11c630cc405890310a63944740906b158e15345db89e318363c9c94542d585aa1da4a9d8bd720262f7216acbcb0382122c38284dd17ba242ca83901311c6239c16a8bd917ae202c69388fd03422b1454484971f0113765e581c109162f3c32387051efe2f7448582d509ba23f216ad2770256434215bc0b705aa2f6c4e782d5186a191c6028c63016e2f6c15b906304564d4c03e8c4b218a31846a9846d2132317462c94e31cd62b1c5628c2713c6292c7108a8916a64384aba88eb28d6202ca7b50e18d2215445c48b0d17e20ddc24a8e11278632f41de8ba917860f440258486a18b30d43238c53022e3f645f883eb18c2354c2368c5d18ca0e8c429822111e62b1c53990b79266336a7ecc3771fb1418eac28c4a9a1b1f4c95342b785aa02dc5ed8c0500fa0adc3b0876918a6316484c8c60856f2f6c60b9353186a191c6319413091652ec27e8ac5158e292c3488c4b16a62b2c53591c1159a24f451f86cd18c20adc37689211062343447542b78aa227c461a8647169a2e245868c53022e1f14504837f06fa32344958dd5130a1114870842905c20adc26381dd1cc13c162458c350c8e2e245868bf11eca0ddc8af91cd17862ea41e8804b1a5a314c08b8fba9a5b091472f8324939f1d843b48c5318b231844138d9521321e243cb432585660abc192827688d720344268ca7151a02848628f8685ab273c05b846b08060b5449c88b903821c143b087691e3e30dc6268c5518b61a7469693c71ede4f647fe88f30f9e2b1c72f8f4b14962dac973872b03a6071c46384e517e62cec70895cf175534b6201881f08921f243c8872b2b6614c40e992e723a111ae16a893917b90b5669688c72a360b549e381c10e0a30dc6268b11171a317c9ec8bf31bd2191c34e88f30e5208ac5638c29149638840328e110d2204240838bab0aa232d4ae787a90f7a2f1216ad51b180e231ca8d81c108d61cac30186111e3e12d4803939705aa3c12803c7c9122e))) (q (q (ReplayFast.packedGroup 6 0x1bf427b8229191e19ba28fc55129fd08a64a08dd5008e08a414944f79c42275c3b984f70a3e3ee450b83751716017a698c8c716c134267108fdf20360d241ef864714961a7487b8a3f118a34bc4d787730cd22d5c27b8fb91cb63234496805703ba25044b9804702160a446988e04971f191c34e8a3f118a34bc71089e306de0f4c7858b8f04be45a25c7c36f16b22e3a56ac64714961a7487b8a3f118a34bc7108979019e0f840f28e1315aa42f409986fd01f613dc4a3804920363faa0b3c2331496251c46380450466191c6bc8877118a1a7451f8d2f056e405c68484110fa250947108a4b082e059c5f18f4d00961b0c5a98bed01ea25ec78982030ccb094c25dc08d06d1059e3238a4b0d3a43dc51f88c51a5e570c7108a1d13c61dcc366836f234a3c2c25d86fd02ce19bc0618665190a2e3e387848f229d1996208804b2b9e1b0c375932b02a1059e7108f0b0c8e13dc332851f1fd62844083895d1302059a25dce211e160f4c1b787d10c8e292c34e90f7147e231469789e30ee619a45ab850b09ee396c7f580991dbe39cc54e84bb1a022e3c8e6501784f21a747108a4b12f228fc3b99017019e0f840f28e13217a04cc37e84f70092251e38792a0809301244a3851ea02f28fc462869d1a5e292c4f1864716aa1c3c34885530aa249b47e3c8c71729396e6468a111fd653043108e5b154d3ee63b98feb20363c2c7ef44f78aa213dc3d34e7393ae40fc7214d099496278c6844dff8f9204826f8c175087d35e60228d7917b2432c5ee4d79808a08cc6bc8c49219631326bcc8c51496278c51f86470d3a34bc6bc90cb170a134c9864d79947e231434e8d2f1496278c3238d09971a4d7434888c70aa615449368bf299d3231c80f4a6980ca2eac080904690ff0dbc4cd4233808a35e41198ac710a6302c6168a691af108ce0228d7910a6278c0228d7910ee2f3c6058c2d1a12306c3e78c3704661ef45db887f116a22dc674869b267e1044463804b17ca0f4c8b48df104a603d41b48f13011a080a674c70f1496278c4838b7115ea1a44115927290ff0adc61687bd176e29a4566893d159629ac5628d0918361f3c38789e310ee2f3c59a8af51bfe21fc6748b9d1016573c7a687930f2208e4a024dff979e4cfc7a688c726fa2f941b7848f07a6282434083be99d30adc61687bd176e29a4566893d159629ac5628a891a12306c38789e313ae241c43b8bcf166a2bd420b887f173a3d34463937d18622f943f9836f091e0f4c8b48ce914120c5c10691ad0ca64ee4162487f920e0f840f2873f10fe132c264844d089e379e2498d5a94d31c3c935423393c6302c5e78233118e297e5db83df17ca4d1c51ec36f22d108ce0228d791a12306c61b8c2d0e1e292c43b8bcf181629a45ce933f046622d47088fb88467302c6168b9d03ca0f8499f870f12f2241c3b986cd046628f46ff8a5f1bce04047dc4a5f981630b44838b7115ea254402f8a9714be206c38187e7295937fe4838fc7220528f69268e7313fd08ce6058c2d173a07941f0933f1a12306c3e789d712f2241c119844f1bce032c6ff8101072204cc19c8be50442010451e4a699c42278c5e78b7115ea3d34463937d17ca54c43d3855124d908ce616870f1816241c5b88af50d9a2e740f28a690466113402f8a5f0e061cec7e3ca631ce734049354233985a302c483870f173a079453483e104f21dcc6ff8347118e08ca534c621220629a44404dff910637fc265423396e22bd4498896d12a2268452589e313ae2f941b783d31c860e5411990d904c6035408f8dd89af330cc8658c36808b405ca12804516ba2c845708bcf17a62f2c5ea953b17b21ed4323869d21a21c3c7448d7914ce47048304d798aa2154c5708b5d149638845a98eed197a3f92022d017251601146088c4526924eec6bc8c508e630d243de83df238e1a7432389d714963884348901b0aa223cc5648acb159a39e4535893d110e220c8e18def235649345c5849106ea1cc26f7c9511baa2a5c646881b06ea408a6bccd79158e4a6c7e34d798d3a191c5be8b0113c6292c34885530aa249b47e34b83a44a1ed434e870f0ec2191c74485510aa629cc51f8a4b1c4256245c195932b862d4c7df901b129a31c4678c105125501160229017182a1ed49458c0f0d3a343c38787610c8e3a242a88553284a33c49124d118dfe07860f0873a99e32da45768a4b1c422d4c7768cbd2165181e3ed86068447077439f4045a516405ca128f7f008a088c563939f0ad7123c7ea42238ec2191c0ccc99b06de3f52022c0450f6a1d849458647202e50947bf869d23c6088c2b5870f10a6471c143819914ce4bf4830456b9a5e34446bc41998f6a29cc4d78d7903322d641ef911e8333278c3da869d0ec2191c38788531d1215442a9926d1fbe0f7c1a4822d0ec2191c3da869d23c629cc51f89af13ae2e0c0cc95930526033c92542238ec24a2c32380450f6a1a748f19017284a3dfc111856b14ce1c3c42991c7050e4bf457890608ad71a743da87610c8e29cc50e8a4b1c4235e46428cf10ad62d4c55a8eed0aa232f456cc8c717c515ae2a68e7284471d849458647008a1ed434e91e3202e50948e8856b14ce37bc7a6870f10a6471c97e906107622b6434e8ad5044642926f7cac715421d8432387b50d3a478c99a91230e1e37dc8e38b0520c1) (ReplayFast.packedGroup 6 0xe0c3238c1916224d745c68c5b27ae08ac4799023102a204c5638ac51596292c5448a6b16a61a448e080b30aa225346ea898b1446084c6f1446188be0d0ca128a690686118402282b708c64dcc4638e170e1e509422f939b0d3a37d44608019002a3f247ad880b1dc252fc110823b04361f8cade91f70bc617842419393096636fc0488ac70ab629cc52586630efe1ecc2c286c323c11186a12845f06861184534cb1f189a231c534870f29e129a648f8ac7149629a479393669b7f1c3c6df46638c8e2304348877f0f6a4d7a230c2b7008a118c22f846102fa48749e090ab05f2396c4724461856e0114231845f068611843318175297e092c1838f5a9c2f5094a648c489beb31445de87bd274936fea1c88fa8cc74f0421e806d00d2426c9a84461856e118c9b7824111424f047ad85e30bba05ec3738f251c2d117e15b804508be118416c8fc7266221ac008817b087a4c2c88d4461808a117c1a182b7118e3f1c3318fb902fa4ffc2308fd51b7e37d46574dbfa3de16bc90648238c8e36fa331c2b7008a117c7e388c7080e198c7dc93ff1f124dbc8f788230b5e4e8a7c4c17d1faa3e241d089f725c53e260be80c11f1232aa7eac0d9021a03027dcc2b7008a117c7e388c722c63ee45524fc790da0b5c9984fb98b6e011422f82b70f423ee20b3c8931832059c5f94fb9802612cc861806b2a5539ce20387db06d137d60be911b073e16bc0608f890de1118684d824b060a487222fc343056e01146fa82d91ce6087c22f88c704ea0cc41998d8288bf0adc9b7845f08c2325c7b792e29ce70adc02283431bea39cca128237163d39ce16c801508c647dc9b9843d02ea31f4a5f942b25a137d615b8045118e37d47dc8e7307460ea420480ed087a10e416b927d096539ce88d845f0b5e39cc552817d1e9a1bc401493e49f730adc7dc824b21360c1c182942b086d3ee615b82411ce62a940be8f4d25c600a439593e513ee16bc88d4f4d998a2122739c5b71ce621242f1893f0f423c967c5872a9ce716dca674df588c647646fa8e5b919e0e8a6facdf504960c1ca158f449beb09047ad882d1ead36364198ef0928f01ac034884489ef39346044343856e01144a38d8d06861f244638ad909ee006411f8cd100d611840ba87e308720b4c259808f0b764e4a27bcad909ee228256cc069048e3342450d11b00de05d49e044f790661e442ed88a08687363427b82b7008a251c4638c371bea32b456c8c0f17d2123c5a5834295b32b645f94df5923e10245c793669b1b0adc0228947118e36343e48dff103e45ac3c9823f1bea54ac88d8435096627dc65580869beb16bc450c52b1141363602282b7195a251c46384f717e63424a9584831af236341e8834315b2302c6198bb7173a1c3c873906e868747b45d08343273d363688d952b23de0e9412380ed0fc601bc16b80dd0966401c3774d798812323a684c8292aad32b63e89444991f446c8f783a5048e038c0374b8f8f9e3c9256cc69d0c8e247c60c93d926ba059c5638a4b00ce518c5d587cf08123c9256ac8290fc5251e4a388c7147b118c7ad8d27107620f40ba87e31a6a42ac1698cad0965251e4138f5a92831e5c00e87928ad71eec8d8423389e608a61b98fea8093130c26484410e6a36344754045808a0adc0248229189a0adc022804904523064119869d056e01140248229109608cc3238bdd27b24d743e493d71e9637fc40f844922d61e4c63788031f9614dc56788c721c22fccae7836f1cce2eaa114c84b219650e4413856b1002200c9f782d105b2326a024c04500922b1c1148c0f09ee37d22b5c8270f9e1e4429892c6845301245638045045213dc2b588f48f3f438c16e4229808a08a427bc89321965092114c049158e37d20ccc48f1fc9059e9ae9298809308cc02282b713c6292c710804902ce08a45d987bd03323052114cc0f128e303c60482290d861044ae78b5301ea3c4c87082028453303c3238b990e1e019c8594167981e1a745b48aed1796191c3878b53253e1a442a081671766406c4638be106de0f54084825f020e0ef424d8e6082cf30243e780f502ce2e643cf8199a19630620b3c1012165012652582330c8e01146bc887700922f4c34e870f16a64a7c34880f5179a15043e781990f7a059c5d6419990ee38844f18199175a231c5e394c307b2097c45d91688333191c5258bd30e1e4a7c5e687cf0d3a1a442a08b5301ea059e3cf88c72b8d01266bc8877284a08cc32388c502ce1ef43dd8049177608a43b58198809335e40b387bd0466231452589e3147e191c34e8d2f00922d6438786910aa615449368fde809308cc3238a4b0d3a35e40b387bb0f6621dc022804909ee1c3c5a9869101ea150456c879f8822012c3618f131b8216341018531011e1902024c2330d3a35e40b387bb0f7a292c4bc8a3f008a1dcc27b8fc7019e0f840f28e13217a04cc37e80490e1e13ca27bc6470d3a0dbc1e98a4b13c61c3c8b4879f0d21059e1198d7910ee50944f1816709ee231c5dd83df17d247b451e44f796f22bf4710851f1496278c32382290d3e468c9368fd484532de457e89e30c8e307c4638be906de49b46e18c4d04562e847a6909082cf08cc6bc8877284a292c0228167128e1dcc56a864714961a7487b8a3f118a34bcae18e210a3e26bc5c78fdf1a1234c41ef83492036)) (q (ReplayFast.packedGroup 6 0x1c9448588e711c611042338463258a202c2ee920d1a7e03c429f86c11fa21bbc2188433053617641538c0b1866240c9cd42a7a8723f24530937b246d0a6e20888df02a20a9c14d94e5007129864378a6100223fa42ec85d69fd310449a688df054e054229fd43927ba4e9c29f8ac726aa464491b453fa7ba29cc71093851fd214fc5b18be31b9a2e6a92fcd2b008a1cbc3669225237948de98c8c24a44b242c16f4d2b918e011487085ff0e0a53c45638a4b1a5630da870c90b258117fe022872f0d9a07f48de804521c2246437586e702ea4fbc90d88d10bfd486e8e8879123db177403751e1881e07ec360814e927f4fcc5f98bdd06de317c62d93d723c10cf61b7833c88bf24fc655944b08be1ba2870c04503fa1cbc36691bd008a07f446390e123da377e9de8c5f1852306462d8ddf17e547b68f684b3273a482e41592e2a3db342465595192a5624fc5528f0102ea452c9c88cfaa3c750e447a51e18ed230dc61486470f763772556c7bb177d29865368a6100362ab45558ddf8a9a1eec6ef4c9b8ffa326a8e8c795060e1e428ded397237a30da3c3d4390f0d46fe0bd950aa37b315489f9454a37730a45d58bc502622fca8d8d1b102f632ac7808086a363023404791ba83fb242c47388e30d0a119c96285e1197e1d6c3aa948d0d8207f28b8cbc517e631549ec8de92379447e0319294a22f388471750e7978a2fcc12f9388a1ab1ee492250c382fa003c0608fdf034e486a582cb05168a2e044ab50a596022d045be8956a1232f745f9836f17ba2fcc5d58cf787ae33da827c277056140fe1ac901f84da0ac280bcbfd181e2fa475e8bbaa023301c60c8bc51d7a2fca7b8c22118aa1d847b8500782ea3f7e86a843c9fab22c4453832906c93ee690888f69f1330dc62a8c290a324da27b8c7b719b9093e12783249b0f31546148c5b0f6e33746c3897a9e4b16342c585df0c813baeab38c029dc730445f58ebd17793a4e5fa8bb117fe48fc5ef4e5ba90e3b8ca3988fa9a5b1f442038d2c9c4f302c53d8bce9c2f020c1b44ddf891e2efa6e8d43926aa2b1c71091169b7f202c47092fa977f501c3bb45d7a87237d46b084591afa37d4a1c8d61177e48fc2eb4db5901a3ba25dfcdf5287235844608fc926aa2b145df8027159a24f42479529159239e456389d714e6413c40693811dd21dfc7bc836f212e2c740114bbfa47e2efa6bec3d307b22eb26b0cbc717da2f845f7909d175d349647585e525892e0e9f08bd894f70f4c6ef4a1b97d62fb44068bee92ff1cfc6b08f0881e7069c07947a597b22f04303d4e718ad11665d98c1304be39fa1a1c30909010b7eaac88e2850f533c22f86ee83ff389c47a4045808a0a1c6a98c37008a0a1c6a98c4d0c8e0d0c0228403056e115c1d28287122e0d4c7b982df1aa64e5c34e81ff0c0e10f407695c508b1181e7b8909a83ff1a74323840308ae354c9cb81ff08b3315422c8c2883ff100c22b83a51ee65714076843d03fe426a22cc7610f6e35f21a1c045050e354c16f82b7082e231c61b8c4d272e0d0a0ffc91706c61f5c2068e931a4a4b8c375806d00d2209422c817b22d622c427780830c7a49d40ff43438d3a191c48b8bdd18aa2c449ae87610c0e571461494630a321edc5249369242a35441b187d7109629ec3be4287918e0114143951b278e0b7c61b939708060adc22b83a51ee631549ae8c5f17e64f643da8a1b0f4a0d0c84d8bc5086e097c241929c8f4b191c0768bab18f6019c2418a4b2a69181e5c68bf308922eaa143c287008a467415b445186de3f0a143d3c705be30dc6268f7f056e105c5ee8c5516224d745c68b5118be4f641438c29118e2fcc2248bab17060d0c5e2444986de191c0338a4914a235544bf84508687573c30342df808a0adca1382df1ee6115c11f82470f4a1f24463891706a60d0c9e088a102fa20cc6da8791114e14ac04588748687091c11f84491bfe207c1a18aa51f123f2a3d2c045284e0adc16f8f031ee608fc123840308ae0e943d293c102fa4f1c61b8c4d16224d745c68c5f18b62f1455286470d3a08ac53487bd09e2411c65e8e7e8f4b115c684951910e2128c25087a51f952c7e64e8df88f4b16d437742df808a0b7ca1382b70f4a30dc62688c727e61a743238bdd26ba316c5f9836f0ed227044e1946300ce40423d2c7c9284e11246ff881f22d61e4c3d283e9159e3634293845b243a3f2c55284a32a651e9648b87c906c656e482c88b085bf011415b8eeb008a509c16f87a5189929a691b8f088f4b4f1c9f9870f0c8e2f74331cc5b204611861b7904685bf0114a1382df186d117e0ba914a85bf191c0229427278e0adc46393f30ee62f746268b1126ba2e345a88c5f27b22fcc34e836f1cd623cc6148ac71f86278c525899b0dfa1bfc0328e110d221dac3b687a5020e04245d58e611256126c4a683bd05be4b8c1ea95cf178910d651f899b0cd20dec1bc8dd0868714ac21a952a808b01142309163186e0114230916308be231c1a19397056e105c3668c4d1f923154331869d1126191c60c8b1126ba2d4462d8bf31b564f5c1159023158e2b1451f8a4b15121f1434887f10aa2167c4c5cdd3144d198e449869d18aa198c34e88930c8e3064588935d171a2d4462d8dab204620544098ac7158a2b2c5258a6b0d2247042a88dd31299198e6268c551f92) (q (ReplayFast.packedGroup 6 0x231c3e780450d7a012cada8411022a0234901874d195604749c1411586d209dc11c8f1923420aca078c04501e2245408a81f30382085c26e87050e461c9420182d50f462fe45fb929517fe1a7c3db876115a6443490a4115808a03c448a82a7022a3dcc22b8403074a046424f83590536013c076843d21361f5c16d429bab560a6c3eb805086b324542018119093e128c22b8f730ab208fc12380ed27821bbc9f78dfe8233115c63d84e903f603b208ac2a701e2011495e8417022a128c24f84a102320d647c44119808a24543e48559009e0b6c08c8723099a11a208cc1191a8d11a63198723115e135c3ad411994b2573487291cf1aca040435080cf07ae010c1b7825f124904560788045257a0a9c08c8091011a3f9c08a83590c510fa6691957b18410d6e21986ee822b0d6c02289150f9204546ba832f1e9d04660788045257a0a9c20b811907d20d64234453b98422faca4a8bbc87d3011446387c92b56013c16d83e910ea1c8c266c60b0dcd04660788045257a0a9c08a835900a214ec4638751108e17b465581191df61d0c266914519863d3c03685fe899b18cc48a84cd003a536c3ad855703f2222c0374847a9661c9429f4751aa2e54e229dc045022a0d6495e89152b56231c2f68cab0a76046477d87430c6622bc4538361108e17fea6d85a7193514ee2f691b10e8618cc29d88a68bdb1c8c392874286b324543eb8db12b6a013a08ac045122a231c3e495ab009e0b6c08a863908b60d6419f901486b318e422d8841113a07e40ba8a9b0351045645388331082116c0fc817503521d6c3af84e92a1603bc08a872321850b6e48a840d0ea22bca153c0f1008a4af448a82db167617b4153886d065e0cd41948fc9086e446c31c85ff0e0a0d643d9944e86b3245453088b0854f0114078891505b60d642f688c716764af41538327065a2a8c7e389ef0c72225c88d87e3235208847e48c3717e62f1412f8d8693df03c402292bd167617b416d8359122a0a9c7e389ef14c3202c9eb8a6095472a8c454911b0fc648740348d3e854f01146dc911b0c72364438282a70f66377ca3242a7808a36e488d8639122a42bc1534db9887210dc0ba817d213652fa153c091011a011448a88770e5e22bc45383231b72451482a869b054d377e16b88031b7337c47a34d9b97662f2c609924517c12cee02280f1257a2cec6c88633237e3f2a6c8c9150bfd34fe18393509a5710ac87245ff8bfe1b043aa442b9aca027c009842b239d330e7a18cc70032004464dc55725952cee39187251f9518a661b8c5518522f745e286291755298661b8c55232230a23a1ca591aca15b4ae68d4721ca18a632386ac8bdb0d640788045257a0b6c20b8469918e3e22215d4e714d90d660788045257a24543eb95b5009e17b439187251f960d64215840711be0ac43a18333115d10ae0788045257a245446387d72b6a17b439187251f960d6402782db0c52120c6b9932d065a10ac55182ad060e01bc0ba84688c534af448a83590fae29842158aa3167643ac21f82d7228917b602280f1122a1f5cada804f0c520d6464d840705620acc1348241195617b264dc0f10c520d640468045122a1f5cada804f118e0b6c95e8c9b1ae64cb42158aa3055a0c1c9718846993703c43148045122a1f5cada804f257a0d643eb8a6108562a8c3758b3b82ea01bc1a18d9a94c30234048832f1d8610fc21b82ad02ea4e42314c04501e224543eb95b5257a18a47e586330bfd24fe1a184368c5346fc022453b904a4b8a234c43d08822fcc1aacc3717ba3d9c5d541ed995604640ea81ed21d50b6e02280f1122a1f2446383550e461c9431482db08d224fc29d8d73064e0cb46ba88a9106a1f8a29dca6102ea03b4420853b00de18e46618d7494c310e421f911b064635d249fc7250f9224542098743127e35cc4bec327115d0b6e314804506aa1c943918705118e03c43e48915215e0fa416d893f1ae60c9c6ba88a9108205d437793ef0b76006482d493fa57a24fc0ba8cd127220cfa49fc43f05a61bbc9f7905a85b757346a3869f05b518a60788045257a231c1aa87250e4624543e495b5009e34b47e586290ef71c1460c8bf3091e4f9a314c81f22d517fe3ad94090dd50d561aa80f08bdb536c0444469813e57346a391cf14b253846b243558f921bac0ba88410f224fbc37342db9a8e004c00780112b9a359453686470a9a1efc8aa42a7986e2e345a88c2918b64f5c7e58bc51756191c2a68769061a1efc02187771b223a2454185ed0e42288431440f1808a03c40f9821709ba231c15387a32a36301a153c04503e6085c26e84031232070439287230e0a509c2ac804f1ce234b49da82a705b60d54193939d09de07e48a5435589d2139c0fc83290646452c40142db896a21cc59d84e6854f4b9c23485af10520b6a126c3550ef503c602280f112321cbc3668685237a011407889190d0a17fc39288c7054e15641268353127d093639287230e0a093400780112b9a473c52c801b250e29b22acd5ab081e07ec36092030fa2014229fc40f03f625f2153c04501e22464684845b054e3dcc2018f0306a6091c97883a500de068c27742a781e217fc684845b008a1c9439182872a724fbc37284a1087a00441688c9a853724642078db881e3231c92f8ddf0bfe1c1492f886f118e34ac02287230ab2) (ReplayFast.packedGroup 6 0x117e6078be9238a2f4a218c763109e0cba215c2cd08790d6e1b78bdc86b351ec6b04355909e20343b1832f8fe2542447a42db985a302c6d58be485a7307c6128df71845046e247811a853b2f541b78bea849b123c0ff42179136572a0f9c7db08223b2a0f6c54d2331071622d84e8822b24543eb95b481e7012c208938281e3011407880f303e6085c26e89190806546c3a387a3180d03ce02280f101e60454ae287d520da1c8c8d74115808a03cc48c80f10d7a3ccc08a8f7308ae100c1a992f10e8e13bc1d2909b03f603b421e4115808a03cc48c868501e21af408a84a309423f2c0e0c7230c621d5208ac04501e6246407886bd1e66467408a81c1107e071439187251f9607b40fe801d11a649ec22d85e50ebe553c45141fd92321af479995ab206507b631a874b08b60934803806e838b03cc022891901e21af48ce8115038220fc4378cab2a5e116c375843702f605d4558806f29b24dac55281ed1f9507060798045233a2f7461b88c717e60b4c0e087050e463f2c16b8d85023a10dc21f84411e4247849ab41c1808a03c407986bd123254bca9c4115808a03cc48c80f10d7a3ccc3e795ab009a04540e087230e4a47fc31a874b08b613ac21b832305ee53a20e0c6bd12321f3c799952f08b61bac16d843702ea149c567806f25d633ea08acd092a7103ce02280f10d7a03cc48a87d50c76231c0e08115092e1c8c79a41c183fa1c940e2875c822b045402280f10d7a03cc3ea891511be4af431d829d2b5a1c8c39291ff03821f541528fcb115e22c41979145127d0a7648a95ad0e461c9414e884102ea44a40d28438822b011407880f30faa2454463863b022a56b439281fd9ae625f42594115808a03c435e80f30faa245446f92bd0c760b4cad6872323fe04540e0c413029244a208ac7d5054a3f2c43688ae81e701140798115118e07f40e082a712160eca0e0c045244a0d540e083592236212403491e51a7d0d662d7948d1ae612cc196880886ab34240e0882b0fc60b5c3fe948d096507f6463811501e607f46dc8463277a15c20fec8c7022a03cc02290e103fa0a9a199c7690fe50b563de8e0e854f4ef462f8c19178a2fcc62d878704e3388c9e141fd9a1254aa08dd3bd18aa317c60c8bc51ec6316a08ac0f3008a03c435e86cd0fb6231c20388df195a23fc4858bf3186e0454241811b03fa2e345a88c5518be2eac32387b502021a8462d91e304562efc5348ac90aa21c8423541fd838207f419a832706620cb41558809048216bc42441fda37e12ca0e0d39d285612cc39292e2822b03cc02280f10d7a32b43ed840711be242c61b9397118e1af465687db080e237c4858bf311fe1b345888b5118aa317c60c864727b21d843da848f022a316c8f18bbf158e2b142a8855314e6266c544898b1f0d04563ed86bd080e237c485864717e654ac169806d25c6528438281fd04e103ce078804501e6120c463811502360a6c48588e711c64b142188cc4822b231c079848301e2011439786cd022a070214dd3bd18322fcc5ee8bc527b235f41b7826984be07fa0e0cc3716222e3460c8bf317ba2eac1348b5f0d42113c22689e11a0e48647fd947e82371af4025841127d612cc04881fc81e7231c079804501e2070408a8bf3186e4ef47bf864702363f2460c8bdd0f0e09ce1b78fd684e353c45638a4b00ce2eaa08dc04501e2070408a811b05ae231c1388441086d070608d808d0122231c07980f1008a07049de857103fb1af43ed804b2b6a10448ff87532405070608d8091118e03cc02280f10d7a242c0fe88e711c60b7c793870508ca4b1443795bd06da18d42f1835b066e09cc00c855b0b0a1ecc0e082870536302c6cd8c108537240c3d2428797c2240c5f741c18bae4e6a08dc04501e2046c08a88c70d7a07047e587230c620a1c21c94090ead0a1e220827197e609a660c848f06a907b6318855527aa50d20e0c11503d9046e46380f301e2011408d93bd0ae201143ed804b2b6a10441b495a904e209da08dc90b03fa0b7c79387230e4a4394008800f0ada35943dc842a822b1af448588e708ce4b1431a905481e7011407886bd0f9e438408a80f3009a104c08d809123fe1d2465581c0823703cc08a804521c203c43e7811b118e09d416a8fcb0e4632ac14d411b808a438415340f3822a011487080f10f9e231c199808d02360a1c134817d018203cc7ef4269811a02441ac808904d208e492343598a4e47443bd94da86872f845cc833f8c8e019a143c2d7067e0a1c6c28088850f16dc143433fa5023ea2199c0f1008a231c08a90e10f9e0a9c16a8fcb0e4632ac19983430472251c19f87951e3214c49db806e86873ae4199433f928e0d0a199cc770a4e022a16ad0e103db1c940bd81ec854f0b4c7e58723054d0b4e39291b0822b011487080f10f9e04548df82d501220ccc0e0801702fa3f7c871843f090201ac2dd835a8383117c1698437087e07040ba83430f250cce04882d706b20ccc19f8d8508bd0cfe19f8f0688bf416c293808886b30b5c6c1433f8382491a16ac7cf118e43848df82751f961c8c655829b202652847e542a78b6a117a14dc2a705aa0b6c29385310f1e0a6c04542db867e1e5216ac33f0f250a9e15387950f22251c9c842a78a4e14c404581c10f260a6e9db884483832b3c6f893908233097c42981fe822b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf242c585551a8604741ab901e879302ec29192e700de0d741e44f05a5ce4ddc0374eb58c561622734d24918a938f62058cfe827704ec361840b137d2cae3798c4287932bfc15884e5079209da57fc091011a0d5c158808509c90eae97383ab00dd281e08e823704d60aba4dfccff18c11386503840b074a138467f89be947b005c08e4a07881633fc9338c60937f3c9c630495fa9f603a403580092272236c1d2488d9ca61a4a2bbc4031f41055607484090d764ac40aa43298f361e4404883290aee229a3cdc7911eba22c42bbc57720b11d26236890d11c9123648588e288631eec24642ef874a47bc074830700dd008e011866e8507239c44688ea8323069c69340b79986334a033c705016e23fc6308c5917e2317442789011206312c60b87230e4a36bc0ac90db18a6360408b8c350c8e1d8c5ed836f141223a45248ac51786019c47e83571752120c0fd82ee816f02dc2188bf118c2064414145ef8ed24282141cc3518ba1c1462c8e03158e38845f8828317b611b49e1925517850a0e3828c59118a0dbc820419198ba1c1462c8e03158e292c4f189d718c236bc62584b70f362f6c1b785ef0d36064414186b917520f5c07e8e1102023e7c3298e691be622d4299867d01862e24586839704123982141cc5d03271eec61341918d3619647018acb14d62b2473c8ac71496213c5c48b0d0d9a064c0c88623116a309c35c82828bdf19dc33c945f263e4d2c0cf8d2683230dbc32c8e03159629ac5648e79158e388452589e313ae25e44278b89169a2c3436681930c46309c7f985330d7219f45d480c307ae03f41ca8e1115fe064445c85ef1655064e0c9873683630ffc95341af836206bc1df419391021cfc0c987488f3711b4ab488eb0a6a421c98f878f1a4e38f43d08175232d1d2640788111f8910c605b870518b22fc46308c5d18a6380c3b18ac70862244c0ac8d81022e30d4323887f17b510c662c870517e212dc3668c4b18ba213c6298e03158a2a246658d0b159239e45638e21101a319478b900f1102028455a93c305c20d2c30d84f9140d0a0e7088ba882b3244c14140b78e0a01f40ac8c5917e2318462e9355158e2b145668a4b1c4227c449e93c3178610c43dd8c270f361c8c8538c350c8e019c5d486bf009647fc3a492c10dda02da3cdc9d7182e17e45f88b4d161a1b344908c4b263a4b0447386ed186a3014220916d17b63b9c21288c5220e2c641ca83930f3602ac0b2820b1b263ad2218c70526aa2b1c71089e3158a31643b48c170bf22fc45c48b0d00fa2efc21893e3214e54c42a8926d17b628f47828c048863248498e92c1056d056638286cd18ca2c345a68b8918b22fc462e85f9182e314c426880d26aa2efc94e8f1708622b145648265068e17c427c89f1151239e466588810b86167c51689bf12be017c8568159088e3b9a0f4c34922f207a27c4c4051a193e1e3b1880d269e380a652cbe118222e641bb8ca49ed30f6c5d44f4f802644624cbc1ad030e265a79ac37108313c665cb833d179129b6009800f002229b277dc625110107a60f484c89de70d2412d8997099102de05b8bda9c4f1d8c6084ca5982632943b191369be3270c34a4afb95f6034a65ac9f11b9d215e7138be48e1b215c6f845ef8ca619441328263196a2524730870d224e264c3d381e70bde1cfa765c51f19793afe12f82908433086413b4e9f85f20b72747c44d098534be1a38811110517368918d2f110622042e689ec9c3f05d46934df184ca4922082c10512b900ae01b80330055377e44388850f661f1c4058791184e14c4a904db990220d144414b4f98ba2d3c5e14db1986a366e613851918a53646668824300dd361ea9489ed192611142614d8580663a7a6b6cb9123262eba54dcfab1821251e5f58bc7128e2eba538c6230a9229c454d873e94c3239c53088e29ac330b49508c1e9a8f13ac09f84e69a7f27846f94d2387f2012c81f4d099dc62ffa681d4990dd513362668bd482ff01bc63b817e94b7296c3d34cfb8fa64b6a669cc5b1f02317a663c40b1ed1331611f879683b7076c1da4cc3818e334c8c545d1aa4244e495445cb8ba2172c39b44cd97d650ec2664cb980d614bc8da44db89b613849014cab985235b462a4c9b97ee4adc5ff4c77905e50b2246c54d02023b5c70f8ef3117222f432988550f5a32942468cb496770d7c12082b2855b013c1564ad3847a1e4a551cd2700de23ac1828792886710cc66388ea953707744f64a619dc209f24f7d13311cd1f066138c5d0f82314a4c5cc5f178a383c60c497d83de3a3a4a3c87b1a063a0a49fc1e30989225e44b9202924b44ac79248a387be2e4244bc2011117068c33c48478ec20dbc944822d2b051e96aa686ea8f47036c33d479f980e30646268bf3175632e45ee44f7982a13dc60947878c5222f4098477b973230245d9862917c11d4e00486768ea30fd44738009226a19f227bc4f7181d1d36061812e8e9753ec03747438c52153445c8ed68c53153412f83dd0202493c94445ff999e416c124806d0a6d17b648591fc89732fe425c8bdf00ce2e5a1a1c343181512062408bd48baf278c53d4585997e48322acd09b0879155e60c848f17e513763cf843e89af2f54266cbeb16be2e8a24bc14900991206617829d1d7d11ae16888251005046e5f9811b183111a661b869d1899) (ReplayFast.packedGroup 6 0x2964856801b21b2054c12881d703f6231c739809f239e03c46b283491fe20f6438b8903091e34f481484c8a1b3436c0088013001e2abc3508a5907fa473c20490e506de10446b2840f013e0f4401c803f0d361a743d5869f2b9a42b400d80f11fe2097c861c7171c5142b63ea912e9a77110c69d508192163f2a079d0db0f661a6c0088013001e00fc01c8d432102006c3da87bb0f7a15b4ae68a530b16231c2998d2d155e03cc3508a58a1034204ae6869b0022004c007803f00721ecc8568f8d14aa1ee452988c715e6163431d87ab20ae1a9452c50ada102573434d80110026003c01f87b30072163431d87ab0b1614cc34e8aaea103004c008800f0f7e294c35186a70f56045452c506dab562464880840311bd1dbe328876f14113cae7958c4c9d6b224c75a8c4ca0b315349488ab4a0af1aec0258f270822225c047808d23fe229493a821984320aca795c72f17561a944498f2aa09f1ad48174ab19562024c1545045819a19b2820c0e923a940fe236883112222392819cac711f940961bb9033204a1a845db9081186540968128b90a0670ddc7338d6d204b42045d3501fa3fe3eb43aa50078b36217e42f87f09ff7246435e8f329fd3078c0c584ca9fcf41145654fd7917239aa7e8c67711c6239c2f18d169f8f1e248bb4fc583a2054a7dbc7c924013eae35986789f531c246214f51981e2fa45d0955517f93cae5d58c1917e64d7477a8d3c9e2b36ac71295549e0b340491c4ef5958e278c5258ec39e56370a75ac241175630645f98c371886079435587091cba48e274cd19317ca07948c98be7120a3a3471ec6f31cb9389e3878d6919da0a226e3c7170511363ea6e848f1c4d35ce21e8437039635ca6a3c483086e34167c29472998f30a428c8c54998314646e34c9197ce123c6064b2b8c8e3bd257fcf851f5d2a0660581e5173929d66c78132937f0dbc22189be940f4f6447949cba1c6409421c45d79a7a123c2eb8ac6937f272c540497da58a10e22efce5b158e38843b88f850bbe2f547408bd88ee3300c55a8bfe8bbf1dc472d8acd127a2b1c4eb916d1f0a177c6088e81182920164028be891af3b94a3988f4900b2f1c5ca8be116e62f7a3d1cbd3181e2fa42478a7a8ee32e8c5d38b971f0a3a02399d45900dd177e1f08b73088631142d2c8c3072915ee73f9441253915d608086a51275148e35d87a289c7205c92044319c42292c4f186a70861138650c8dbd2565136e123806e890f1e4446b88ec879b20c499343ab84420e42091c36f14de29e464089b313ba37cc1478123072d078637b81e0820b1ccc52586f70dea332c7c0820d05c213e436a894d076a24ac86c810485d3336c4418ce105d209ec85d4357a1fa30d214fce5118910a566178c3b0de63112120cc43189a1bcc61b41ef8ee228220e7d14901ce072689c852f0cfd04ee5ef8bfd17923d445cb40bb998256fa04ac06f1a4e3bc201ec1cf010a1ae435f86c30816012c096846d079a00f43e9857b0aea02ec1d5806f01b20504120809503923c14a4594468177102c67f807d0f6611b4205814101760d5c27284ef066a0cb447f8fb11e9207ba05dc0d90392460c0a0807d08da102c05d813b074601f47d8808f10e61ecc14f84ef11fe07bc63e85ad100107be08b8c5918ba415c629413b81b207240a0806d08da102c0c0836b053e139423684b52a924f0205dd41b053e139425385a5002500f6096846d039e021435c86c30176102c025803d06ba0d5c0378e3d01b207248c181ef06d60a5446484a7079d00f6096840b19fe073c78a824100de08dc205804b056204b4236808501b2050401e8aff027607ba1e6c46d08160d8ca36432b986e310c3798a7483df148c00985551d6904ee14a813b04ed073e05d840b01c607d478e413b894e25f2096c0850d863182042c0bb0816012c682813b039e136c042939923fe162c79285df167601ba042c1cf273202ec663804b0816054406c8d050276039c0e7848709b607bc1e6803f0a0e1b9c009812d06ae075c8ff83250562185412083a1010a3b0c195806f1a8e178447f88051f62313461b869d12fe316a26dc0910176331c0f7840b009613843ed88c71e4e136c2719373209d13860e78c60890f073c025848727323eb2243c0bb198e07bc0258d050e550f3611b93070021073e0e780bb0096102c0a880d901ce04ec0e49183198e07bc2aa8013025a0d5c1e6808503e623221e6c0bb198e012c205815101b2039c09d81c9230607bc2aa8013025a0d5c2368d47121a23220e7c04b081602ec0a880d901ce04ec0e4918308da34140e7806f04824d0a0e7c5230b16161c3ec862b24b623aa09dc40b01c604d60fa8f58821b31746488c588177102c05d810d021e519c09d80e3026a073c236941b053e0f3427241cfa73202ea09dc10d01761f6caba8c60821b519c05d87db0276102c025810d240604d44df410d81761f6c09d840b021a07bc7ac80e3039e318423684e5053e4d0a1e4c647165619b20e4c23708da4d0a05dc13b0816012c270808f022207bc2438e99017600647db40bb8276102c27081ef1eb2038c74c81110096121c04791ff0392073c05d83c9064a162c12083a10a82141c03786350bc252ac21c932111d63f249cb8fb117e630dc626869d0c8e523c60344e189c204ec205804b01b2038c09a8a070176)) (q (ReplayFast.packedGroup 6 0xdbc01f809f091e3594008800f002600bc08c801a8adb0e0c008800f002600bc00d80f30072350c46391cf132a214c2b68a591e4e1044ae693830f0e3f2c3a98a308adb00fc04f848f16be278c766448982be0764244871901fe32d44b140c586e2193c0b080fb018a381c4a989da87ef0dc496941239d361eba01fc99504a21eac48c8011001e004c017801b007e00e409195ab11be29641e8840d07ee100c6b291cf21ca04043a1825f2b9a37cc2c589e113ca142c6838cb7217a3bb455790a70ad927f656b87172061048e3d982510f562464008800f002600bc00d8039118e473c29f8a59137e57347fd87cf1aca29547e5825f07ba2c3c8c18a6d21ca3a0c461822d024526fe008800f002600bc00d80f3114a1e1c518875115491e1e3278786914b00440078013005e006c0798aaf01e2191c45249958022004c00782510f561acc55786470d7a5734017801b01e603c4452cff10f0f1c5c735461d845a38ea128c011001e004c017801b10a61cbc0078011002600bc12895cd0e1e03cc01f80390c3a23cc3d98ac71e4a29cc52586c3118e1e1c52c8e11239d187638782512b9a1cbc4798ac714e61e1c710861c8f0f00bc0088013001e00fc01c88b51172191c3278aaf14621adc79287cf14aa38dc33b461d8a3e1c3c1288011001e004c0798a2b13fa23cc1158ac714961a4c30e87a9197a136230ed5cd0e5e00bc07980110026003c01f80390ec215b43e78f250d86296470884d9918e2aaa128c011001e004c017801b01e61eec387885325223f5c6cf417f8e0a3dda017c0110026003c01f8039005e57340dc87d50e56136435b858b0a5e09445189403001e1bac33c819f02fe3f2a128c0130022003c26c802f2b9a1f5401c803f0d6e162c2998a5503721eac4df809f120a094446391cf24722b1c525857514b22a94591890923b64394461911e89b3231c8e780110026003c01f8039005e57340dc89bf013e1eac55784d90d860c7452c44d98022004c0078aaf007e00e401795cd03721eac3ea89bf013e231c8e780f30b1a18540788ff10de624144ca923884a300bcae687d50022004c007803f0072020c1288a590d863c9c0f988a50b1909460088013001e0944557803f007200bcae681b90f5626fc04f88c7239e0c76080923316a509460088013001e00fc01c802f2b9a06e43d587d5137e027c46391cf01e61adc2c68615091e2414387825114b20794911923084a31f5482b402f937e231c0098011001e00e430e84d914b21aec0178a53022a104444b402f8c3a136452c86bb001e004400982510ada15343e488c7239e26fc04f848f04be00bc9559289149e2a144f491c521ca31a429a8d78805f097c3df83d90a9a03cc0098011001e28ac4fe802f117222ec3b687690ed645a453689e513ce207c4d88cb713861e4c3d786952346088418e90c482631e1c45c813084a3094452c84d98c3a26fc04f88c7239e03cc0098011001e0404552890913763fc4327871715ae464c5258a4f158e4af491c87aa84a3094400780110026187435d8773137e027c46391cf00721edc2a684d91aca2c8c1ec884721c918760098011001e360c52a861d0ec21f5c6b289bf013e231c8e78aa50a9a4aac8b28a4e8c3b09440098011001e360c52a8aaf1c2e03c47f887610f6e231c07980391d2e43942038325044218749164e97802600440078d8314aa2abc46391cf06de159a70bc0130022003c70b80f11461385e0098011001e360c52a8aaf118214644df809f118e473c07986491c2e1eac37986691e0a28ea70bc0110026003c6b28aa5257a293c70b92d521c9385e46391cf06ee26fc04f83d9002600440078d8314aa34ec5574d838022004c00790cb154934663eb8d188e87097c1ea836f02021d0c695ce1b1be526fe6a98fca84a324247e541b98d7a42b2079d0db118e03cc6c18a59137e3d3c00780110026436c01c95c50a7e573435187aa81e7003c00880130d36436c12891cf1b0629644df8f4f007e00e404f8e17081210448728d6501e61eac351870f120a57343ea858b0a1614cc52a8e97002600440078a2b005e06e2079d0db1c2e360c52c84090822003c0088013137e3d3c07989151a5604ac5524e179b0629644df8f4f21b60944079869b0026004400780391a86054c0a880e703462a94100890f022a04ac6954d83937e3d3c007801100261a6c86d803f00721a9c35295cd215a1eaa4dfd0db1c2e57344df86a321021eaa4dfd0291c2e573443b90db04a203cc34d80130022003c01c8d430106237c46391cf10e6153442986a30d4e1eac52c815302a214fc07381d70186027c25990e51206123c1e98ed1177e3b4c12f8a6d137e294c52787d11562360a814ce172b9a21dc128869b20521a8c35387ab14b219e433b813f26464c0a814c8cf21b5385e43b8e1704a2436c34d80110026003c01f803911a6233c7928fcb0ea619e4833872d027e1d6270bc87721b6094434d80130022003c4b58a552052385c3ed809f1aca3f2c48691830ea63f8c46390e51fe229b48e7836f21b3193c4744e178026004400790db04a225ac52a8877096e385c6b288c7239e240c1655029a1b61a6c0088013001e00fc01c88df21023c9270bc0130022003c01c87db1c2d094686d869b0022004c007803f0072350c0418aaf0d3a1a7c35087ab2b9a) (ReplayFast.packedGroup 6 0x492a885c05118362edc0788c2b116e22d445988c717ca4d1c2a687170c524a245ce8a83150a10244e189e9245a1a64a41869b01ea054c0fd857d181543f69598c2ca1d71c2436d91df11e543964598d9f1c4646da871c8b3065d37c66f889c0a1b71e443c99321159e43168d3860b100542ce435886d0021358e6b187a0a15b1f3c04a48558f6a2154a938880a1032e9c5f781010d4229b218ec08f0639277e1ea836f1b52277c6514faf86ee44dc7d750699006182c403427384e634f24a2c4a912893c9635d840901ce05422adcc7d299e176c551900284071b0c02587db27063c4c00b8203011e156c79250678ec2144c28d80251c4219247768853156a266ca8a88f3041e2b1456489f5151239e45bb86db224602d42f8892b1372289c2d0880d1e2e332c6db8cd6a0a31ed47c3913b102e1682814c20f0f6a1d8446086f90df60ba44a6915707361e0c85d838920510ba63da958910320ba2814c20f21760dbc1c293cf04cd3fe6485870918593fc6349943919dd3f5e0ac8c429f97442c21c4f4f887a10dc0e584b29e47214c8db4f0f8d3a471c4628ac7158a2b2c51f8a4b13ea29ac7628b5709e62ddc36d91c3144b1c4439b81630bd22892766ca4b1d372b1c91c4e979dc22392521cbef18ae0dbc5214cf391fa4eec67994389ce71acc97a8679205e396e06f80869c9719dc33c852f2202116c21c4cf786de33da71dcf2113950f265258a3f165640d46b083c9290538de0788c609c2f0b6421e4e078a6633ea6f9cba90d4e309a6e8c7930f22091c29a806e9b471c2460f4d89988a1c2461d4d838d3e309a6b2c4a3086d0cb6949832d1a87128c0084d0980ce1b9a399c9fd188102265f386f317d1021e043808881170ffc7d092e70e6502260458089002132d62f1867c853301ac89c829884331f5c35d88c7009e08641584c818e2e310a634c9131a2e13a258fcc5f18aa1f0c5e24aaf85ee0d9a555cbe518562fe46f58e2512ed2a966808c811eee1a2c7534a9b9062368a536c97719da2b5a0cac2271186000c5858393032a3fe252cc20d1995295601980351be62c9218fc8f3063e23da529c7d31aed293e3278ddc8837192438b841a945719640788be70ec22304324869f0a9a28aa518c71727f528ae95e92d522da1c5c70c49d18806246446f49bf97de1ed45f54995984a2e9c7938bc092bf2d545ac8b891e4e2db246dc419067a2f8243dcc0d177221ec61d427d91ce238c072827c91b3278c4cd87611a111eae9df8c328c83304491a8bfe89b3056433c8641011e4e3c26c46418cf203a43d5806d2292190446c83a328b20c1c02688e5119647fa46cc67901d21eac036864123ce234c8ff44d98cf203a43d580e1229205642e884d926e6013411d83a30806509447388eb22a62364405882f1f6237d46e88f1b1cb650e45638ac91d26278c73c95670f6a22023d5c06f0f5623aa2e8c5250ced0c7604884b285bb118c21e82dd27810bbe6c5866c85bb0bf47ad429f80da17420acc3b31212242c06c846305de0b740ac88db074a030c0768439118e120c07888ff1f622cac99f829f063a0ee214fcba117d23c3c14f43b9985630cc5f28f1110a627f218ec31d17ce2fac379897711822c7a18ec31d17462e7c5d388c1240e1d849028853077227f246dc8cf07650b7616e8f5b107a209c23182ef0766036407693c1119e39c216ec46305ba0eca452c78f0cfd1eae2f186768cbb116463e42ef87663d6c23188cf05de178c2b6c8cd0ced13de33b86790bc621c216ec8cf0749036623188e708c610241d280e3228e03c406c82510746086c17c890d118e13dc04682dd18fa1364037808f121216b472544f783023f7c259843889b3022c0448087001d0946231825082b32424486890b11fe118c6078c1102b210248a383a501e2302c0618c0d0de6230438486491a1e23cc5638a3f0d3a19b20acc90d02b21364606445981d219e2128d2c923ed0566231890d1216303c4848c151732056447f8f5b1016094420382ef105a178c33b86b709ed0946231890d1216303c4848c15173205647ad880b11fe2a6c387825112be1adc63e84f684a33d6c48688ff08c619e433b80e90bc631f4177845904a11366486890b181e2e6438484d9121a242447f94b689b32b1c52585752165056660888ff01e2302c60686f311821aac384864902b2302426c87370c2a15b451d85f79a022744860456d8cd219b428580c3074a479c46c88db0b1d136632486f314ca298c4fa8d01218109461f88be082b3230437990691b163832079cbf71736306ca2b8be2813f3c8c617403f8b9619a201ccd8910ce17dc3d7402f909a0b5200dc8270cb9004e63e88ea8023436c007c0f300260044007802f003600fc480890310a61eac04f8aa5161e29b43b480391ff657343dd8d9f1506270c9168a3102b203c201cc0110026003c6b284d90022003c009802f00361ef401f8aa512021eac481809f161e29b48c190e500720eb4828825f07aa14fc5428a5913d24db2041c9c30d2500fe0098011001e28ac52a82510f562a94485856d21ca231c8e7803f013e00bc00d803901062654429923f14a639ccae688a51b6626fa515c2510f560044009800f154a15b483590e492c7097c47a81ff12a72b1c45d91168adb09443d590810022003c00984d9007e027c2b68d6507be))) (q (q (ReplayFast.packedGroup 6 0x31840788c43116e31348248bf3095e57146568bab178a04042ba83dd04be3692257cc1920922fcc626844527e631840788c430f923ad491c8ac7195a278c6c68d79202111166308c29088a23fc48a8917189a231c60c88b517e6123c3944445813e30a49f98c6101e21f2445b88b306cb231c5f983651756013c696862917890d968578cad1f624a842a68bc5292e293215bc2b7013e23148658bda85bb0ca417f836484ab40046ea825512cd0ade418893714be08fc1228bc3056e111481f92d5044220c43c8807d182e504c16e4445813e4b5462588b523b2048403e87cb1b7631041ab8c270b221c2435486db14ae292c91642b7906240fc52f88e311fe09145e18c1725aa08fc1108b0305ba3d6c15b42dd813e316442e8c4b169a2c345c488c1116e22d44598c4106ae1c247848ac513e227d436d8b770b2e16742cd815705ba30142458db702c2057c2128e05088a259c2574b038f1a20c4581886b1eb642648d39320960720c47a5952094bf297c41887cb0f25297e4188a5f27de1e4c418893711c623fc81f8c1725aa312c5a68b0d171222dc45a807d1b7631041ab88eb18b21c2422084631e123014562848b2085297e418879693f7324c876895113f622dc22a842702be297a555c8b310220af43f94a5f916e37544a8901912aa27ec160845508490b6e8eb88b30f4e22d436e86db1b6e057c0b085f10b3a0b6a3d5c4831a691e2e48983eb07461e2c476457d81c615ee1f783a4895f0574800805f0b3a2a6440e90e285b71fcc40893f0854b03740434291907a566204fcc35052230c4078809f054a30cc16d84af185a2edc3de88c71f624d1c4808e7e895f30dc2578daf1efd12be61b83cb9232360216dcc35054a30cc04f8bb7052230c445b8c0b07962f949e18a8513d20b6a1e5c8c718690ee6308872a85b72edc5f293470af90a9661b82a5118e027c1dc82db0806459c88542db854a231c1dc809f268e2f945db80f118560a4445b8f7f179e1f2441883d524023dd46ec945b05b50ee6605809f01e230ac1488be507722f3c52f848f05b50ee6605809f176e2f941ec934701e230ac14888b702b22fe45818ebb05b7278c563957f0e2e23f2152c8b3052230c40788c2b0d36027c5db82a518361efc45a854d14610a9604f80f118561af43618c2d118e2e745b98bb6813f03c46158291116a0a949cb8f7f080e05644638be5013e1f5c48488df2afe516c96a8fb1185a23f45638a4b290615d47b6409f918e0a947bf8c2f272e03c4619809f0f6a12bc1e5869b05b61b0c1dc43cb85221eac4638be5054a4e5c7bf815917f2027c20384af18f22b1c7108c2f18661ed446f87db079512be61989031b02302a16dcc1b05221eac07890e5185504165608e02813f30bc61987b50522027c3d593971efe05645fc80f1185630c457a8b71166a22dc45a88ff121a242c7fc8c0b297230b42bd8f170916445c5638ac506822efc4fa8a89199604146db42a5918e1f4465693f305b612bc4188909054a0d8c20691671a8a1e6a152c2db195a4fcc25789091e4e20c45f287d101e230ac6058aab0d7a18ec3a388b1054a407a555cb9d116e4b7c61644af995a4fcc5e782db186612bc6058ecb17ca0f4c3e8890b258256d4247890315553b2e65693f305b612bc6058bcf17ca03c4615940d1d9610445c782031ff203d42eb4ecb995a4fcc16d84af185a2f9460580f118562e7445b92de895f30cc078840d121a35145c78c2d267e24041dc42db995a2f3c9f98be518360b6c5ce83d7173a306c5f280f118560a4445b88b50e2e153493793dd095e399c418945b1eea302a16dccad27e61f440788c2b05221044abf82db11be23fc48490e50f7630ca16dc7d101e230ac65693f30a9a1c5c1488c31116a22cc34d88cd0d821a445188a4b0f762b1c61982db10620d8c3cd41bd837a23d2555cbe51e2203c455544db89b60e8a148c291186d2dce9a38be507ba2f945ce88b71bb2386c2ba4ae388124ba2225c81f20290a46148903723b23dfa148c9091866214c7c6890b185a24346058909186623fc57a8b71166a22cc148880b18fa209c0c28c2f1efe05645fc8e6f158e2b245668e211cf23ba40788bb718563bb43da88551ff2094c441900f067227b40f981dd15c603fc5ce429181e22dcc3d982911d963dfca488791223e469c88c80910c16112a5b9c2912a422dca765c2912a412dce4858c2d121230cc5b9861b121a302c47f829115ea2dc44598f7f22322fe42458e6f158e231c4f18e2117ca215c76587a896e70a44a908f7f16e62f3a88fd11926412dce7c6890b185a24346058909186623fc14888b301e230ac7fc88f3158e2b245668e211cf224f43d4888704a60ce41a48bb703e62e745b98bf922334b1487d51179c9e39ba886d1b3158239ba7c6c909183630cc47f80f11856214c3dd90e4852303c46158c370522306c7c688ff1212242c61990350f0d3e3661b882d11c53c5656088f2852330dc41680f100da01ac8568c2f1efe05643a4848d17f2302c6168291118e56347d88be516063dec78a8ac7173a278c36184091d7a237c5db8909009630cc7408541262a3e32148c82d091a30b40ac8bf90e9215742e087b30fb61f54619940d118e302c5db834915ea2dc45f2934716063af41ec8fef13ca278c22284471362280c649829120de) (ReplayFast.packedGroup 6 0x220c44284270f8e111c88e410384c2027c15d8c410206043c62c85970b3a318415b88c517b6045c4278b4d161a2e2445b879306ca0e7456289f115122aac16d82c3200237ec213439d909e11148ca8c1711fe339a1b2c48b092a305c5f8846d0f150b6e1308c61116e37ec212410384c2043c62c82b718c2045c427880b1a4e1e3c05c8ac5088a038e6d78c1681730614130809f021e31642cb859b0b3a0adc4628bdb109e2d345868b89116e22d445989f515122aac3f98dd505860b04646900112aa1c7436e8667017203dc0818ba917e2038c98042bb84c2318415b809f118a2f6c08b810f18b2213c3978b0d171222cc3768daf11fe305c2228ac515922a2473c8aab0576202c69388e10f1e1fc40c2859105b62f0c1a48e0f1bbe1f1c190c5c30bd2447216dc09f04c2043c4628bdb056e21dca458d0885770adc04f8261118a2f6c6308117021e31644278daf182e1114566893d158a27c456389af09161bb447f87890e5e2d345c488b7116a548447590a90f2614c42208bc30442309c6c18427084a0d243e38dad0582131c17a8996821f0984630811721f6098404f8c61161e305c4628bdb23b223fc15b88b70882118c23a8c050916043c5d482bb17860d241f284c3140227fc4f88d01084a39bc15a884b192d0aee04f8261118a2f6c6308463180a122c2208117104e0adc45b8245215243cc3e993ef10a6201c22282b528dd043e04f88c504c22f6c08b8c6108c60adc8ec88ff161e305c0878c27180a122ca0e410f88c6301424591390882209c35f85310c6a3e2487985e5178608fc1ce83a10b5a0d247f78853010e2fc4222810f159a053c49e81d7098d09861b293971efe0984ac58365013e23045b98c11057630847bf939702b22ffc15b8c45120e03c461d82951b12291c5638acb13c6292c53582db17461b0c4638ee30fb6012c34e8dc71e36458216dc8c10d5612ba130c365272e0b6c485826085b70adc1b2809f11822dcc6088903057630847bf887704c2231c35e8df5080e3ab2130c365013e230462282b710ee424c7bf939702b22ffc6278b73182211145628a89155627d45638e21159a51244818b7d16822c0445a80f11876362414a91d719d23a2c6db86dd1baa16742cd82db0666057c800895510fa09841904e3d88ea3a5a5b9c3651efe546c9cb42bb86ca027c4608f7f272e2dcc47f82bb1b02304215dc2b712062dca0b2c8b7084e10948638165130a261c49582bb12612dce04f83650d3e230415b80f10f0e30ea2f6cfe709f912e608083dd1c22386c7534365813e23141b284b917261a849f982b710ee22d471e88c7206e2f1c72a92c11792433c24a8b730e0a1c5c2f68bd09cab027c462836509722e4c71e88c7178e04049f9903717ae0adc5e98a91952237da71ec09f118a0d9425c8b930d424fcc15b887711fe24344858bcb17a6079438780f121a22f4471e88f289730d949f9809f118a12e45d687d11d7639545e94ebb921656d272ac09f118a03c45e88717056e21dc868841127e622d4397869d120227f473580f5211a080c4868f268973027c46283651fca0adc1b2809f118a12e484687c710ee22cc07890d108362f4225cc3650f9e09e415b87bd013e23140788bd1075a0adc43b88b321a21c5ca618cb7159223cc94d8901179656ac5e94365856e21dc45984b906ca32b45e28e5508122e3c82388ff01e24f643de8c43236e3ad67118e2e9cab12e45d58e55013e12e460c86a1116e22d44638bf31cce1c5c74cc0f11885395625c8bab06ca100c72a89190e8d395625c809f0d420adc43b93c7118e03c45f993d9188638b608089fc86cb027c25c8e2d185222dc45980f106ca027c0788c430d3e0adc47f87869c5b027c25c87d1178a30a4459869f0a9a38b45268cb72512411a716c09f01e2371c6214dd9a3be1b726d2c7c7221933ce384903c99d322d4379870927a61d268ef86da8973231c25c874919d233ca3a4c40908da0e940718d270e9133ce25c8ae320d60adc43b9425181e33cc6044ae38f9e2b8a679c8b5013e1a743878e6b056d33a60ac8d0520d60adc43b9425013e22d4078939f1f622b1c56589e3149629ac67487cf0fa240d4a498d610d1e237471686f31d7a2ee2674d06b056e21dca1281591a0a4e7c56389e301e23ec425c8ce915c6484ca1c8cad056e21dc04f88b30bb2485446e4ce9a06a2b8e14890ad08ea2b8a25cc2b702b241ac99f942719d21c3c45a8877284a34146b48ac7149612e41a180f11d322e54656896699d3341443b94251ea2278c563939e96e733bc70849fb958a27c44fa8a891d161b6c55591d70b3627ea581c9071ca9297e0e9872a92cf2d2c8124445920639ba15bc09f1182231415b8c5d17b2314462f844520d63122222c2b718ba11140788709187d111615b809f18ba23145ec8c5f088a2e9c3558159180623040788c3f0de6297c4b38a4b08da243456388c719e612545f74a5f8e5e33a24b3d423182a484427e4445856e027c62f88c517b231740ac8c031182314422288ff121a305427e8ac713c6231c6568eea888b027c46282b717b23174204872f18be230462888b523b22e3c81a8cad0bb24d8a15bc2b7088912be6089449120a3ee2222c09f11824e5c7bf916318a50ade15b8c6127e61f2422284af122a1d1c31d86bd23ce407a257c44527e6)) (q (ReplayFast.packedGroup 6 0x1dec6b68bb088332f1c5d78be5172a1ab45f1435791a2044a171cbe1178e2ebca9f8be8855b023c0468874849f30342458bfa842f2f4470e89768227044c49b8d4f1212239c0d28ea308e2110496b91db1042202c86588c71a0a3f248b68217137619e435b86b30cfa1aec1f4850b0ef6461c2568b4b158e275c4f18f9d099a0d5a10bc8c722da3f24682809f01e22cac4cd88bf1412264456389e914fa329c256912907d2237429d877f0ace4f12089c9371a9e242447381a51d4611c496b91db1072208486588c722da34147e4824f013e03c4595899b158e044c89484ac822724dc410890923b64b5c463916d219620e44738ea3049e027c7e480f11656266c5638d4f08e234140898ebb0959044e49b88211212476c96b88c722da432c41c88e71d46093c04f8fc901e22cac45f89e913ba266c5638d4f08e234140d28441030a153cae084ad27a22cac8b681130642085c46d8b98849f19e435b867d11aa1aec02791b90032093a060c0c1010d044e682809f095e45b440584210902153c089899b117e27044c889f313d2270c65384252b8200ac2f9822104160b8c1568bc711b62e52156c99b13e6109c45f89e91406202c7d783bf04a602c41568339113a13043ad80990e0a455c8e5879d2059044e08984810ec6304c5d28419186117ce3c28e9d20fd133626688c3179655545c9454f97be3c645fc44af994a2fd2089d0d317a900ee089803a895b3ec446388fd10ba2fb46098c47247230f222ac71718750e768b688d8855b04541564365a2da0d5c6518bad0b4a2ef21abcbc717d62ebc11688c307250c865c98bcb17a22f245e382dd8e2e464a16dc79b05ba1e4a15bc9031ec50946231802d087a02f40cf8250833342745ed81991ec509862f982c5137a28a403f871d2a09045e3e58d8c821f07ec35f875e81731db4504820f0f59027e04f88c504c231845ed810f05b611b448e8261022e318405c883b013e23145ed82db035b11b447540b984c2318404f88c517b60b6c236810f022e12b41d1840101da43ec0d682db013e23141308bdb021e12b4630846d0746100407682b7101602e215bc2db04c224d463041ad9d6e0eca05cc2b704c2316416d884f0172312c4808bf1096e21dc4598c05035a1254620832f00ce40e2145c84f1db1076e3838b02808f0f64242834914c626ac4ff91610e22186c3108d87128631c4023825b0515043e15b8853056e098404f80b91896240408788c517b6318408b88b503b631644138d95264231041ab859121d5076e0ed82db813e098405c88c517b6318408b82b710ee248437641db84c202e49a982610172027c4628bdb022e091c630846d021e12dc0d68c4111d620ec98994511752349c0c2880b056e312c4808c05169a2c345c488b71166380c5638ac51596292c4f88a8914d62aac3f887f30b220b040ed86fd20ea24c44fc845505b643b44e742db84c202e4a2888b50be21a420edc73b03b61cda0d6c2b704c2027c05c8c4b120230145a68b0d1712231445a86f30e1227ec479410f84c2045c04f88c517b608fc12380b91896318415b8877116a22cc1d98463021e209c41d90ab18b22284438815718820d5c1d2892109aa1c244278dbf0dba2714547410f813e098463088c51eb62f6a081c80118b102e6130809f18c223145ed80b9180a3d6c1308c61013e23145ed8117017230141d988ff08c60adc0878c59109e22cc405883b107a040c3c783a910e234d421e8483056a4654a8487f282070984630809f118a2f6c08b80b9180a0ecc69388ff021e316415b8103151a2b248ca84831a6a05d456d8c408207098463081171a4e061404f88c517b602e460283b3107a20ec4058913182e23fc23182b7021e31644278b0d171222cc6df87f309060ad48ca87e3087a2b34620956310e224f48eb8795074a09141e88bc30692130c17284528173040c15b809f04c223145ed8c61022e043c62c884f0e5e02e43c887970f660d941228bc3073a2b145648acd13e22a2473c893d15560aec60b89031c1e203c6fd82b7069209845868b89116e109c26184c707ca061c0d6894a857711b4071c91311d902e6130809f118a2f6c63081171a4e02e407184830916125460b8bf1122607e469b40e3813e09844628bdb022e09145e18c611a4e061441d9139101645d415b8261021e3164427872f161a2e244599195065e2b145648a891cf22aac0718e0f06921f1c190888481c7098463080e3022d02e6130811702061e5404f8261022e31844628bdb06ca20ec89c807d188245d41308c61022e349c40582b7021e316442788b316b60cbc05c8ac484ab1ecc3de8799048a2f0a081c261022e3184081848b01c5040e081826105763104630850b022e038c15b809f04c2043c62c884f169a2c345c488b51166240c222832f158a204440789f515121fdc16082550dc61b8438e871b15cd0956130810f18b222cc15b884f15121fdc16082c3169a2c345c488b502be05748008dd5131e153c4aa410384c2027c15d8c41056e23145ed8c61022e043c62c884f169a2c345c488b7116616742cd8597020608841228bc31b5e305c2458445158a27c45448aab05b61094216818b02be095216dc2b704c2043c62c884f088a2b145448aab159239e44f883490916240c2cb859b0b3a1cbc5a68b0d171222dc16187ef2002) (ReplayFast.packedGroup 6 0x1a24230902c8f9703c43bd813722ee3eaca588407118e5344a7c911b29be14bca65477b826e4f1c62693ab1f9203c462d8c5518be1ed43bd82210f164f7c203936726ba1f6c73f91051e2d1e2e09b93c70cb21b349ae8c5f0f6a4f5c62d8e511f0e2b1c5628ac91c422a2473c885519a622043118cc28ef704dc07886590d9a02de62f8c550f6a316c62693ab1f924d9c2ae8df7158e2b145398e2115121e04a9880b686af0d5c5ca8bc707c22f8238dc48f179516163878be88adb341456389e3285d04de09b80f086b34654a30420180d63b84a904139834e0c141d08476826f04dc755813929a2233433c4139826e15b475541378b0a15b48ce8137182616144858c0f01e630546fb8ac714e605645e5850b263e05d438d8359182104de0ac813717ae04e435d86770cf2039438d8c4f1186036c28585851216311c0798c5711fe1c3c7e494e3158e1ed482c8a730efa308c4058cb9258d04e62c2890b026e311c47f919d02b203ccaa8955f0d361adc825870f0e7e298c68088c71f4d04de2c2815902721aec33c80db026e03cc1008c510ec605645ec8585121623fc26994e328722b1c5628a731c422a2495b8c2519724b14475880b1b521fc45e085912b9e1b9a100c2010d761d4633b867901ca1c6a100c1590b0a04e64669550826f16144668585121623fc8ce815901e619dc33c850b263e05d40be817b2202080438d8751026e231c09c8f1320061b9c38294e3158e29cc710937106b3230c406913a827337d4461880d06b2123c89d8d7f23c504de33c81590cee4c7c880813702721614485817b233a05d410088c724051d6e38285d68ea3213c0798bd503322eb49c68f13118e047238dc5351a4e4b1a2c2c0f10ea6239c35d92c50b0a1d42388c73f1ca63842376cbad1d822f5a347cbcb06de1a3a198c33104e9159e04f872f00c64a142b38bf719e62fea356c0f321151a3e5d98ec118250936429824c8ccf2f2c5d690d1091e258a320c7d1262118a65eb8bcb17b20adc5ea45f38be62e644518b928be717cc1f183e1176517ce5e583e51759159e04f941e8ac32e7c5cd8cd91745153e5f48bbb188e4d0462444afa93e2e92256c09f18662edc6188ec117c90d5e44d95a717950a3e3848f08849f166c95f40f3918e03ca10bcbad17622ecc5dd88c3120a018a089c54d22823712079c4ad02261f543eb805121960a3c6a9824f22ca2c8c2578d53049e044c3eb90cb0faa01441478b2301e60d5c3d9821687ef1c5c5dc424f9aa6093c1ab81130faa1f5c8658c2f183630ac5db8be518161d842a6928925562a0c5fc89c3257a43f2147d16322ca153c3b0916d095a044c3ea87d7051e2ebc5ef83f7178d0a3e08987d50a9e1d848b684ad0fae0a3c5da8bad172215343538101118637c2147c1130faa153c3b0916d095a097c1478bcd1736040446183d5226e0f02147c54f0ec245b4147862917250a3e08987d50a9e1d848b684ad0fae1ecc461822d07aa0a3c5cb83f787ee354c3bd428f84be010c14789b3117d153e08987d50fae432c5ea8bbd18422fac3a18ba2849f093c48488e3106e14ee68b88e6849f044c3ea824f095a1f5c865853b257a4b54257453b82261f541ab824f183a432c3eb8659095a307c6d186f322ca302460f890518421d845da8af1013e2fdc27e8ac7159640d45258e21133629ac2f68fbf06fe0df487c424f895a0d5c29d81590a9e303412792d50ac230e22a7c53b0a9e0564256835702261f543d98909118e190496a8fb10cb240d42b385f28c83196404f8be117ea0ddc3b087170d3e4eba2f9c7610a9a28c48ec8c468acf196404f86f31c1a241451d8d011b7a291c347454f82b20d5c08987d72196231c2a74561920a1ca22a7cbff187630445f58ee313c62b1c91c92d5188914ee463835702261f5c3d990cb01e6085e38b8c3b17722f9c6068bd106de097c1ec821722d112b61ab84ad1655130660e8649183512b6463835702261f543eb80510f66432c6a984ad0d762c8c32780f3187630745dc8bd117ce1a241ea8846895b0d5c08987d50fae10be45e88b90c9e30745dc8b9f0c522f9a1b2c64f17cd0b8e7e48a08842f230c4f28cb7136227846a8876104be4a2411693290ac2437a079c35702261f543eb90cb22ca45b40798c21179a307446e88c30c9e1d8489b40f3a2ca044c3eb90cb121203cc5de8bff17d630442a68f7d255503ce8b2811306ae1f5c0798be1178e2ebc5ef8be70c9e0fda079c9092196044c3eb835701e6085c35d916505c615343b0916d25122ee45d88bb3175a193c2428d7d0886230c4cc88bf13a627a44ec836485c729f46aa82e30c9e2f4443d8bfa85c732dc564876122da04ac4c88d05118649dc47e42179212476c86581130fae0d5c5958d05013e0e7456387d5095e12b429d958f0a32085c21784c105c514ee1ab8b2b02261f543eb90cb095a12bc34f853b177a2ffc5f58c110fba386c75e453ba196044c3eb835716561f5425784ad013e28ac2608bad17922f2ca9d83d91911130634f81ec895f30845e68bf7176a0fdc60444ad985e2fe45db8bcf07ee302a1abc909137603c2079c1130fae1f54865890906ae03cc20cc8e728e219e2079cb2b23b603cc9e88e0881e710640798c088833190420c916d095a2e4c5ce8b9717222e64ad38d3a895b45b432087610c52)))) (q (q (q (ReplayFast.packedGroup 6 0x23fc48c80df8ada52a2014c82b229605d401484d301e20eaca538fab1ce6037c89a8e168757482c8a581750755134e4138c6087571bbc8a987fd14be10fa014d14b02ea20ac1d587fd0de220ac8a581751052446c7ef89f7005200421d5cad51b9500a601488291ead09f635c8ff283cf23ac3cc8441075506d637191090b4106c61cb866f09e6432203dc527010d00e619392f08013047c01c8c250012027c61980f1187e192413e869b0d8231242a68aeb0de61c1c5248a4b156e341c5338c511d8a134c03d8c5f0e6e24342b2903726c501ee61280f1187e31243838c330de62adc628854d15d6270c324809f11fe01ec3e881b1118e4f1c5ec9037148501ee5e085d9096e30cc612809f01e230fc379854d15d629246838ec50a2a14345258a67149a32dc4fa8707104619245c28b4916122ddc36d80b9031202ac646892b1326289c03d85230b4206d40d987e71fe101ee03d861703ce1ce2269c009186600e4612827d0d82312404f80f1187e1bcc2a6869b15d629246838ec50a2a14343838a4b158e299c4fa882309a63052291c9f50c922ddc36d80b9015624ac7028a2712b21ebc43085a089a71c1c379864928462ddc36d91c11e1252e40558a2484fb317c3568c5f001203c461f8c33007230941d6827d11fe243478681c284fb317c0048c3301e230fc324827d11be0f442088409081e2f042698c1484fb00240788c3f18be30cc324809f007230943d9854d0d3e48b438b936314a227a47f183ad05be300c775948f0fa21d8462841c38e2e2d1c4bb400980721aec0e18009187e2d0c13e801d0f121f2c63e8c5e84fb317c35d8009187e2d0c0e180390ab604da004c2a117b2231c5f78009182a0f4c0e1836f0a461874624871704fa181c5e08ebb18bd09f635d88ff277a27bc13e86788c3b231c5f78009182a00e46128ecd2565148e0048c1503860a845ec88c717de1aec01c852311fe4ef44f7861d0fa219e407288e318fa298230ec7b317821f84a73903718ad148e60a8bef091e2f641e9836f0c9e1c5c4bb8607158a2f043e88c510ec2230c50440098012317a290c40f0a41002620781c3118e2fbc1508bd906de1aec01c8c25121a3f8c00488df18ae50e461f87b30a9a193c3b48a311bba1a8c4618c491b5e3142290c1fb0a7e3f1412b41c38d7619da0aac0e7081201440aa81c3164614d48a3959d074d070e79284090d7639240e1852302390a36073930083db14845634085a00602120e7c64f03d9021659b91b9100100e684581cf010a30fc078896b18a2519c5ec86c30aba047c01c828d069f0dbc3b083d50f72187201cc085187e03c4a338bd906de25ac628855d023e278453e803911fe265412f83d50f7221ea01cc1cf010a30fc078896b18a2157408f8b85169200e4146c7e3132900e65628a7d13c226b412f83d50f72226c7df8039225a4032042c1cf081e12dc361855d023e2d244638bef010a0dbc43e834f132a2e3c46f83d518a21ecc4618761045a193c45f8a090cb6277414682f307250d3e3f181ce851b1ee412f89ad13c229f4562828d225a3efc01c834e9137097c1ea87b9224921f60e7840f11fe2e3c6288761010a230c36188df0f66231c5f7811f0aba26541ea825f06de193c50489e114fa21ee1de88ef249102160e78bd9010a23fc6c08c5e90f3115c6cb835325e213ba042cbd9010a2b8c62f4085839e1b0c38b88c717de2f640428bc104be31443dc9361251e317a42ac76112ee4814563837906f6278c71083c3152a35aa423d46701e1181e5f78f0d29de389465141cf98be30542ae811f01b22f64303937f039e3c9c4ca88c722b62fbc269c25f17b20dbc04f916913c228247c9876118ae40dc62841cf81b22f64303937f013e211c60a8b8516922c2447f890b09a608ac4638bef1e1a53bc1b783d3213d036660a86c315c6036442a8c51180623fc485876109a613f456281cf1866231c9c348478d86211c5ec88551216312434e81cf186521565718c510ec2036460186c31e4e231c77589e11b664e1c6194847982a157408f83830c0e027c619937f0d3a3124356890b118e0dbc793899504be211c7c98c57206e0b7ca62484787a60dbc4f091688c0f231c4b58c51070630542ae811f17de211c7938995298a1ee416f8606908f30545f783d306de25ac628876111861b0c47f890b1e1a134c9028c3f0cf219dc3ee80c30a5e110496285a51806274c552959e8fc7243462f47dd8d7604dc33c80e50025196e1b7822d0cb5195e5088a17136a2554646805f19ae1c2c32b8e8a8f970fec3f0477b87f61f5c07886b3122a237c0788411080e3eaca4291768d131f5c2068af3122e0d8c35b8219012221e2230c1e30e7d0fee09b80f1107e1f2c230840707f64f7c5ee8bf306de1dec8bb850b0d11118609b80f10fba11849ef878b826e31349d58fc90f16315211ac2350565118609b80f10fba118432c86cd26de088405b47dd88c203c47d59177118e534498f80bd0fba51649b988a10a52021a3eec0f122ee04dc5f9850b107e1f2c9ef8bdd06de1a269d58fc918b6315462f93d70f6a3e1c752868920591f2e47f93c7277a1acc8bb840d003a237a230c137107e03c43bd86b322ee007423088ff277a103446f4461826e03c43bd91770a164eac7e48c5b18aa317c9eb87b50f964f7c5ee8f871d4a) (ReplayFast.packedGroup 6 0x3c45fd89f917ee1c5c04f89fb17ea24dc3248761075a09cc5e48c0701e61dc4a8080d893f72fec3248bff13f627e45fb49fb97fe1d84ae28c030f6a214c603890d1b02231c7938bdf22da34745d849f98e2e1d843db937b10a624264848c0693b3250c60189d917f203c45fd86f3081e1c244158bf7171e243460349d9980625ac4e7c90117ee1a8c603878701c22fea4cbcc070ee32fd449b89c517fa26c45fd80f3033a2b1c525877125662fdc4b58ae3132d1dc65fa893713622fec4e28bfd01e606745638e211806214c5ff87711dda150412989c50822326c02586c30fb6162c492809106d127165fa8115180624dc4298c07118e242c75d88d71e4e1f445638e21193526c607889ab1362301c4ddc6bb1686104409b87dd0cee19e40758c7d027211dc00e830129220acc02590029363038460349ab854203c2134c3df06de123c134419d8e1206724cbcbf90e5e104492e8202932b069c63e45fb8e8a19e218ac5fb062a25522b7c61f0add262e2498eda92c7216c24888f492971c54910494381e6301a49bcc07180a240c484c0f31805236e8a58dd082d719e4072902f1a4e4bd456980da807700ec0b580c091b3157c2b18668914b1d8408948a394ea19b2023c907008d1cc6483873091430f64779489daa2a4fc243ec90520c121ee4618fda85d301741744049920e012221ac8c10869008e460802290c3571482b4645a77a191232dc8c30cb520ae480903c899b105c266443187b610c2414c69d1c4d1c463528710849b240c12645ed920a17b2411c70f24c5207e3b48a3090131eec63f47fb875a2bfa320c0190c811f8e1bb910e8f971da480347a5918238323ccc905148d1c361d68d8e8de31aac68846ad8f6a56220c0c7b50e1903869478136810f0384043417182e2021a0b5c16b010d05de0bb808681af035c04340db81b6021a0bec17d010d02f605e8086814f029c0434017802e060200ac0150301047600a811c8ce300843238659013e00943374645a7b2155c47a46138de650c22ffcac119f90d9e0258c6c807300a48a58827103e00e400783670bfe07145ee8c43186e4f6438b91b7158e292c9508c291ff6231c60c855717e6175c04180f503ee3c4a0e2c81f104e452c0148039001e0d9c2ff87d1105223fc46395b511fe4ef420681f90106120c0e28de88bff4f1c3b988c71f6209045888b5117ba30dc6268a0708a22fca291cfa9140d13ae8488c3686cf25ac8a58827103e0d9c00480e525de30a462686a30a450d9e4b58029229620a4413881f09d61e649de836689d725ac0148827103e10ee9e3836798be310c6148bab03d71a9c3c3419d91e652e49ed400f918e003a03dc009174d003e41380290072207c338800f033a07ac03d411982322ee20f5c7cf278e56ac4b580839656310c5f98c37285e2eac4f381010d421c5c041419d801e209c0148039103e17645ee8bf3178a4f641b783d504be328c4f289e3196e2b1c3d7921f11f901ee5ee8bf3178a4f64356400f8ce2209c01480391056452c414881f09061bc403d87e309d61e9422d8f070f96416c2ff93ef0a06003c1b388cf09c9003e3228241278e06740f5843b05ae1fec00786130e0a317c61b8c29207a3132275c7e300f61bc424186710072452c413891903f237a41b3c82b1052207c22d8f0709d6416c1b3917d06464fbc40447e3890619c4415914b1052209c40f8de908b61f2c719819d08711f2e1b38323086d1e9604f93c70482018c2b38bfc80f71f3c24186710072209c6f4914b1052116c783843920b605c403d46f192d6207c414914b0ce21e64014882710161bc23ccc9190d661ce60fc8f828de317649e38c5f18864f646148c4d0e123c5467e46ad86de0f54134429b8aae0a6a338c8270aae207c4138039053518fe21791bb1831076e35281da8c3b039435d814c8aab524c3498dc502022e6a284cb4b17322ecc1ee8be089a72ff45f48c0f23262e82196cfa91899037611f821e8073231c01c84d3195a20a46bc80292296209c40f880b01ba0cb41e48c910e2e0f247868853277a53bc5638ac9149639e41a182d517890f269de804510a623d45648e79178a1ef44c5432d81d21acc4528dd681bb00e441484d31af2209c795403989a632b44148d792236209c014882b2296207c2bb84031ee6027caa18e71074a1e3c01c80c301ba21c447f8919010e10f421c87fd065a14247d8855507922b1c503456590a638ba1f8c40307e20eaa269c0291056452c4148827103e134c8f4878f29f6550c65688c7165615949739313007224647d8933f0c0f301c5f98bc509722eaa01cc4ef007213a22b2c8c70755156e46380090089134e65688c7104e207c20183aba77a404471294b4808b30cc8408c3e8053452c1d5802909a60114a7d80e90f1e19c433c4029904e207c62f8827229600a471b8b430d763182014c827103e0eac9e380290aca156c34d87a51fe61c146b888c7295215b656389e31bd250ba2b2c8271c6d148e42993c7189a4d74291455b904e207c1d593c718c225ac626935d27b2148e6148ffd252239da0b9c173010d145611c94808757134c077c82b01de005473980f081df452c1d580ef01e203a47d543ab905620a44388fab01e103be8a586eb0e0a231c07894a71f56452c0d194a1005220a4413881f01de25ac359863f0ebe)) (q (ReplayFast.packedGroup 6 0x165c2ce84519202196404f8a910d3a3b143388fc3016208a2169c6f30e12196404f869b0d8633ac1698b3108a22f8a581c90b01f245dc4f78a6095ff242c8bb88e7091a178c89c4aeb81fe03ec6394ae982b2008a573c09f17ce2f94aa9869d1c164584361804b0a1618542c74ad5851229246838e0a958303d40ab80c09317262c6769228928f2fb44a38be0942b01ec61f8c4917b22fbc75785748d5f1abc383911314292af65f78e4717d92aa65548fdf0dd61bbc3048010955305ec6574aa7909e342a370ca8913ea17042cb908f258a1fc415a85d5087a055c3704aa59e46388c7764a958a9a1a9c7cf4487890e2a3e6938a7581d211d48ea4487951e29d433b87970742121c60b4a8f8cfa29d629a9520948f3d6c8208d26810301b441d80808ccf2f2c5d68bd912061ef433348558f72097c7df88548ccf2f2c5e38d7d0ccd290e539899b275a0dbc5f64a3181e63152515cba701e62eaa514cc4f16ce3142512cddb17c513462688b9307ba2f1a503c0f3178927ee0798bf293f30ad421e49d99c1e272656091b6936f26dc4e449cf922a1acc46f49c5a4d2407a38cc64f0e3203fc34949b189263cf24cbc3ef228d256e035863920a9254e00e91769297231c0de87d702a9250e06d8150927703c43bd8688926f22a47ae8874921338944d341ef86f207ba253c7212455129625284a700211c7639b873b0b9e3782355c0231809190638e849311ed09363c98247047e39ca0edc64f03b5088e1a481e512022a9c5548a6b127a1cfc589906f089a379a098c7150445036638f8d388047008c098809f17f203c45fd80d9049a1bcc6038bfd121640dc6a28c0117ea1da4463893720d634148b69204833b1c2472e819c849b19045fa824d172e24240118853126e1aac4638bdf1a0a235c1ed8ac713c638843b88cad17611dc63de8ca3117638ba355c64117ea24dc484824d172e04c40788bfb17f22f247098c9d1e45190601180d90c823514603464182622fe41268b9717fa1aac48480f117f6027c7d889011c7e3c8a126c02301b21f3c12695ab13b22ff2126c24d026203c438b8bfa849b231c5ef8bf51212265c5d883d904be1ef442989371a7a254c12640d9918e0362192c6f319e5036606c8bf517ee04c40788bfb17f2341449b81c281b3242401180d917fa2764463832481b3008c46383252b561b043e880d8864b2f7c5fb854d02622fe40788bfb0c92008c5cb804f1dae1dc452487d10c8210346968d55064a2f241108cf68ee32fdc5cb8bb10a9a1eec12f84359dae293442990f08263231c098443181ea1a6209dd25b1aed04c609d8bb108622fd45ef8435004625ac5fb815502622e5a218c43502762ec44a18c030f7a2f7c12f8023086225ac5cb8bf70ee21acc4e88fc710a62fec217854d0d4e1c5c0914771804625ac4a18c03139e2ff221ac13b17622f7c4a18c03179209a45fa8431172e008c4b5874317ed10c609d80230d7627644b580d917f909a6429890304d106f635d92008277231c09d840722da10445cb840d17ea2f7c4a18c031a0a240c42981bc8277250c011813b11fe25ac5fb88c717be2ba45b28c03086a2ff448c89c517ea2e5c42988d708622b1a21ac02312d6231c5ef8c03139e2fd44cb84348277008c4b58bf7118e2f7c3e888df195a1a6c35986bb17fa2e5c027854d076a04ec5fa8253139e346460140239286008a367c6b315e6571406cc0510a41008e6018c0701b22fec42988c700463aac4858bfd11fe03845fa8bdf1d2626c421acb97076b36ac352870f1de903666038c0310a62ffc3da80d90d360ed45fe8709086a2404479890d118e3f8c5638ac91802388473c880d23e633f47998bf6886b301c06c869b076a2ff45fa8937033a2b1c5258c0310a6231c5ef8e93132e15d45cb43b58046242c33c867711ce238c0d3830925c903666038c0310a6008c06c8bfd01f22fd449b83b5118e2f7ca0b89fc876b2fd449b88c7138a3a4a07cc90b0d663f4206ccc071806214c5ff87b500461c2448088f3158e2b247108e7901b224347f18c01101a33f45fb86b7118e3ccc8f940d98e12300c429890111e62b1c52589e317ea03645cb8ec313f103665ff8c03180e1c24429890111e62b1c7108ac91cf22b2c53580d90dee2fd43da900f14962ba45b28b290ee22ec4ab583491f7e406c40c8887076a253449d851f19e103665fa88530f6a24048078ae916ca2ca439d873703ca078c0ee861b172e27b43b88883176220647df83b4819b1c2437986490f6a24047918ac7147e419c334402393f203645cb8bf90d4203c45fd80d917fe027c5fc8b97086a27ec011894313f60eb45cb8bf90c92027c5ff876115d22d945948c030f6a214c603890b1b022fd446b82cb158e2b145648acd14e628fc710899b004e39e449e8eed1e1640a43368669019a0ba48ab4023875a19243b08b6516522f248b6894b019e266c4cc88bf0df62b1c51d89d3180e33dc0798023295203e4367895a93f70eb45fc8bff11fe24dc5fa894318061ed46038b0f180220346c08bc922da435455e8bb11ff62fda4a5cbc922da033c4cc8a3b0cd910d65fe84351202242221ac3ad17fa1c243b08ae9165210d44a194a8886b1aac38486f30c922b1c5628acb086a27d40138a6b130a2ddc378894b02c5036606c89f9918e2f7a06ccbff17f2) (ReplayFast.packedGroup 6 0x24646380910f9e03c4111804980720122111c045054d02460788090814b2e9c60a955517dd02460529439008a231c04893bd18862fcc61b8bab0d4238b20d8c7171921029646380a4823318d4298858e814b003c3e787930f22091c11f80a50a6201bc293831d0232446c0b88438823301141d540a581e2469c9f24091808a1f3c1698119001e03c43c987910a62149c6bc83c92642029404891a68233011416987cf001e03c4024c7930f222b3c29885270791011e3de8ac71592388473c93251b72255a022c7cf008a03c437094390292011c2b387730aba027c5958fb102324cfc2f9835900922de457e8b3d18722eec6168ba117a632ec8db89fd0df21bec56380fb147e275c52581b1046642f2024c773013e01243798b75167230345dc8af9187e30f45e88df70e622b1a024c5f3165630cc6058c3115ea2cd45db8bcf173a30ac701834903ca262c37b8acb159a088c535893d0e7e414c024844d1ab5046607881491f621f3c02286e12872011c2b3855d118e00249aa8ac9159a39e449e84d30b1204646058be5176e2f3c24783d50692012208cc0090de62ee461e811917a116260048c4717761cf461644d38292011c2b387cf008a03c437088c71f624d54566893d158a27d456389e313ae00242ae858909a6311c5dd873d82322f4a370d491104e2b3c3c890c5100d162646380090d8603c40a48fb1008e159c02287cf013e4d545638ac515962b3451f89d713c6292c4fa8a6b127a134c279cec50d3a142c39b92ad0511134e595809f18162f945b88c3115ea2cd45db8bcf1856123c1ea836f238a46941a486db1716096c8bc824e84532b2c5358ac7149628fc762869d0ce2470c2798b5704523f0a1accfb1165601341ac8c39185a2e845e991b7193a384a1acc8f3193a4cfc04f88f3158e2b2c5258a6b0e761cdc34886150a82162428586691501011e8ce814901e2011404f8023008e231c0318b2b1f624cfc1ac890117d22eec25c8ba086b32f045d384b917dd05263e7890b1a8a0522023c7cf0d86011cad5890b0291011e03188ff203a159a022c7cf02b2011484c8136808b1f3c14890ad08ea01141d188cf11cd01163e78291215a0614110951b118e41ac3e781590cc62b8c2ae94390046159c2848d05008a4cfc5958fb106b2134c5638ac915962b34680897913c6292c73c8a6b127a435cae083430056011c379804906922ee2023cfb1157e1cec0f28d6d172a011c5cf4663a922209c9908791234e14c42938091014a0f22307cd0714122c1c6588457004516e633c867701ca31f49614567912603cca12454f854a50da1a9c6bd08063dcc1a9845710f2426ca1b843d1aca07ec07691c90382004223fd5ab081e07ec27684e908fe0c0403781a70ebe46342c080508a7b0e0c56143c99006201c30585b882930f24471814887fb1c5c6064149918e050c9de814901e225ac2b843f19f2a21ca0a4c143277a1af446388df07a2052403d8f0d17de2f0461f810112ee097cac3414982864f640a193bd118e052430a83f1181a2ee464883490f7a39ea1f8c143277a052430a8c19178a0d243de83df9392221a1e4c14307921af446f83fd215e052431a83d10a7a0a6c004845107be48949628fc910862c0c33382fd013e2cac6a383f123c637d45218ac688a31d4c07843df8046199c004845118fa07dc5a18759013e2cac38283de88a33414a1c8b03013e2cac228453d828600244b5800f013e03c41698b2b0cce43840118e3107e3240c34782868793202c0a486350d7a237c0a18413118e1cf4281896b001e03c442283f107920bf41848dc88a0720fc4248069060e0bf418483a9075610dc6b98f4f087a4ec458b808d017a325400b44a9886e125e25584a90021052635e88df0eaa1d7c24b814888a33f240118451128e3ebc12f83f68983231c14d43df9c6211444818d0e82933eb435e91fe82871f5448a863b0982050c03685e31fa9050e260814307be1af43ea891511be18ec8948755029207c40fb8fad037200442818cf5108214f2260c9150c761af43ea88df07be44f40a4875e88a334141ce903282870f7c35e87d5122a237c31d84510cf6050c89e4451922a1f541ef86bd11be18ec22881b902864bba228d12b0122183c97f43df8c7624543ea86bd009a407a169c3df0cb20b4c74c43df92d630da169c0090cb2192404f83df12021c2433182d287bf0f7c62d8659013e1924a1c88c70f9e411c6268bdd2b560dbc9de855711ea3e4c56243df918e1f3c6568c4d2b560a9a169c70917ba002448088c7195a538c5638e21178a1ef49fa411984f204dc16988ff121a114460688c707be2f9c648836f02311146463813705a623fc48684510ee650e437987090c9209e432c809f26aa2b1c5628ac9159a38844fa8e79127a1b7436d8f9327864a5c2cb859d0ed21ef4a8a82d506e62d84572834907be36e47f48dee88a309e432c809f08a10b4e13c8659013e04dc169845198721924463854e85a70e0c13c86590ee604dca1c890105a61ecc3e78b310982307414787690e121bcc2b38ac7158a28fc71089f50eee1b7436d86e109f21142169c901026e231c52a870905a628ec6808e0294ab09e460e8be7171e0dbc1ea840f19220462169c8c712021dcca1c86490e121bcc16988df07a223cc5638ac513c627d452a86dd0db6))) (q (q (ReplayFast.packedGroup 6 0x2ce43278035006600dc81b8b411ad60bbe54189c305dd07f681b8b50833b2d340ce8b5103b703c4359890b08a1070648a80f11f561acc31d91290382068c0fe9054833b2cf438781db14962b1c018c03110a606720edcb3d0e1e00cc01b8699117a231c59281db01c22d420edc03500662cb42b38d3d091e534a015cb4d005600c65a480f316a100ae01b80350f6600ac5a08d6b1506270c0188b21169a00cc0ed8b3d16a2562c09b832c83b700dc01a87b300562d049488d6a833b2404479402b969a1ecc01a80370f921f3c5a48b3100562cf4351819d1432337c6de87ad117243da015cb4d0f9e2cc43e48b490f6600d4019803710a61ebc54189c300562cd47e3832c80632d343d98035006600dc5a08d6b15062a1451089c31366076c5a480310fb62cc40158b35033a2cf43598b5112161144196cb390c9e0bbe38b8698833b2cc43518ff480571a7c0154031968200c40ce41db968200c43eb819d963a226c7da41778dda2f620b6c1730181052642e8bbf09f20cba04ec2d905a205dc0b685ad00dd026e046808f09523d3a04cc91111c501d64888fe280e7240c25b86470cb2027c350810107b60cfc8af8a4914a2292c1b7837906f6341c4fa89e9158e19a433883c311fa00d403a8073012e03c45ed941325aa317204bcc3f01e63102039c03500e501d663080f1188601ce36d886710ba171427a8fbc80e3008c2b68c790b0a23ca02bd0350482027c1968c37198e2b5202ac7070d4a3cc200fc053003e00c44ab4053971a2e240a48b5900a601545ba80e1026e295402b8b5513561f7435d89bb258a238433c85b91c72036a02bcb8900aa2dd4029813714aa242c5bc80e116d20ed4698405580a62e240798b8500aa1ed43dd8b7d12d62db202acba5013602745ca4053971203cc5c28ba502922dc40788b7500a62da4486805512be0c943dd856916f101565c4805316d203c45ba8b2b01e62e145d28099013a01545bc870f0e2234c202acba5171205245ac8ffb03d62db2029cb8901e22dd45958b71013e01c4039805500ea014c02b809716ba05645b2819d0d42076c5bc890b23b22c1438b8769160e34c20edcb71033a2e240788b7501e62e1437981db1a6106765c4809716ba056425b80f116ea2dc40798ba501322d845bc86f30d3a067204bc4b7171203c45ba8b7101e62e145d2814916b202741c18097019e2d545b0841116f21c3c34e9161064a299c5b68a4b0676080a04bcb8901e22dd45958b71013e03cc5c28ba5013a025c5b08b790de61a74177916096c32e240788b7516e22e940a4890b118e257c5b0848f0385025e5c480f116ea2dc45d2809701321a841f0813312ea34047914ba580e201cc02a807500a6015c5c48b8d01e62e144818b6912022de45878b050ed205245ac8ffb16da1eec42980e116ea106c07c8b7097431ad40b54b978cfa14d489c83a8971f05c40374b818d6a4bbc07292f4943b244c34249ad85fa13da48ec24509c105260a48b8889c311b448e4149971a03cc5c284e116d2240c0a480f116ea1ef44298a1d22462df454e8d01088a23cc5b2870921c22de2270cb8d121a231c5b084e11b022d72270c14901e22dd4038807300aa01d4029805716e2192404f8b8d01e62e143de836f171e3b044d68b81141240dc3b090a482932e340a48b7901f22e340a48b7912161acc2288b7501e62e1442987bd013602745b4890307bd05260a48b6d171a03cc5c284e116ea038409b8853120228745b48da516fa2d9487d85f3258913860a48b6d0d4605245b68b8d01e62e143de84e1190905260a48b79171a03cc5c28279120228745be896b008928765c680f3170a214c3de9123154238843b08e2f1a6105265c6827902921af45c6890b08a22dd4038807300aa01d40298057214a1d840798b8510a61ef404d809d07be193c4818b69118e2c3c5b08b050796203432d8b5c8ad3153404d8097013a214c89183df15422dd450e80f122ee142c2b44b9590a60f7a5c7c09b012e0f5475f4b73a922209c3c893210bb654825a5d1b716712d1e189834a82f305e4a854b3b8946535a594c0291e9a0b4421e4b2386ba01ba589c6b11a912bd66a4806e957f05d45544a8180de14bc8bb44798f2608e41218e72846b1f6c2088b430096036c11a806e86172bcc07982a11686036c23c8f4700de0d7c1854a5585be3aaa521d4a71081272635a944c928f052c0a786bf00a122765a68b0d18e51b1e651825f0d8d21e61c184d1175e0f5c5c848698fae0a840278b3a908b05f421e4777a80a421c377475383c203ec44e473d894252242d795388a9f153c4a047318f421cac373470b81ce19f2370c5330cfa03a46938d3311d9184e38586128be716bc41693a28b130c140d3806e8a9f08e4121806f02e61baa269c1731cb64c6a1fec8c71e550eae4638049277a01142b8434387fa0d0a1acc8f3036223d2169c45517460cfc5f542a7986e2eac5f981010d4227f474c42239f7e21a42488ece8093011404f80491232231c0788d8116560d4c0118c8117e60ddc24a902680930114a8d80f1013e30dc626869d18aa317c0668c42808b011402482d301e2231c11142338d7a2742111cbc518be30dc62d8bab18862fcc38b833f1d0e4f0a024c0f1012201243e784031cbe003c3c98791048e14c429392e70a9e01ba024c7cf0091) (ReplayFast.packedGroup 6 0x400c2db836510d611ac036863d104a21b414380f10112231c0118495060219ec13a8dfd0d120c2c3cf427581e2231c043823b043e09d420388688603233446888d511620d7c17f8301074637f2235c36507760bdc859884b050e03c446387a10b5e400c3ff870700de53ec072933700e10bde1dd836501e2114417b87310dce200418d86e516d50bde1dd836505ee4ccc078808908a2008c24a8287118e400c38394fb01ca37f4344879e85ef209458b880321d20bdc45688cb11551146078846b266605d43778aa9034e1c1a1ddc287189a0a1c044870f18aa30a49eb8c5b27fa1a8c3db90051cfe0eec5df441b98120ed45cd42198fae2bcc49d840d06c606f410c804f19f10d961439367050e313461486a301e202241b286bb17560ed40808c190796301c24a854d10450f2e07883cb00da16bc37792e3299e1cc47b7860d0bc6333433e8c7501790f2ea9c84a109460044a2185b529490d9614380f10cee021480194a4850f03c4079813714aa233433b9003299e1bbc41784f68113231c5f980f317de214c2c28023011203c4070813703b629542288ee51196233456680eb127a0a1c84c860516350a1e01180e11f0a11440798bc7100a26eca0040898b0a231c5f980f317de214c5f3836501120a1c4808be901f22c3c6d78be517da3f245f589bf08362f8c7fd83cb175e2f1c8b688e88113231c5f387170b0a2fcc0798bef10a652a45638e2101122fa4485866317c615343dd92b7157a40dc5f54663918e02245f48be70e2e0d942c28bf30e2241ac4b587cf22da027c331902317d91c464638bf301e62f9c38b8585004652a4562836517d61d843888bc711863f72388c0530056231c5f980f317de2f9c5f58aa5137e02245f487170b0a008ca548acd127a2b2473c8ac71c4229cc1b2885315ca562c57f83cb17da027c5f28be11f0a408c7c382b720ce0dfc8144089918e2fcc0798be70e2e161401194a9158a27d45638a4b06ca2fbc39792b31d162f8c0448beb0f5a2f1c302809f17ca033634e80cc8c0b231c5f980f309b3136435b8d492271136635b84d88113231c5f38bf301e61c5c2c294a9158e292c9598be30e5e2b2c5358a3f06ca25ac3e7804517ca32b40444585918e2fcc0798bef0b0a01ac03486050e222fa43d88be71e462b1c525875d0c0a231c5f980f317de16143d88be71e462b2c5358ac7147e05645e3818500d601a43888be906ca1eb44b587cf008a2f94044c08915cd1eb65f78ae517d626fc3d647b188ce2afa3d6c0530056230c3b088531e462b1c5648a731c42266c5c38e790d5a147c1ba900f190d1c46079848d244a43844214605918e2fcc2c2846722e916164638bf301e6161447f8685050d16164638bf302b22f1c0798bef0c0a22d404f88c317d625ac8708be317d21614a6a4605918e2fcc0798bef0c0a1c44912801305be2fa496288cd0be62f9c0448f2317ca2b1c33b8a4b0a5e1d769598be28e2300ac4638bf3233a2f840ac8bc701e62fbc4298ae5026e2fb45f3836506b21da4563899b1c420dd41b98b6717c61c444df87dd0a3e3792388d0ad0f9e01b455146058056231c5f98159178e105c0798bef15ca1d743d68be706ca1c4438b8f23158e2b147108a890c0a2fb45b390230b3a2f8c1ba83731256249c4dc89a50f623dd42468be117d21f743b9896b04522f923eecbed17de3c8c564885317d6286c55281990142099a3d8cbef10a6202c6938333137e335c78b4605918e2fcc3ae87ad06ca2f9c38b80f317de3c8c5658a6b02b22f1c20b87e7244a31f4a198be910023dd49f2806f1c562f843028be31e1e2f9429785e48f5b03cc09b8c7d299d1d764638bf301e62fbc2c88711026e16bc3a4cc7700dd1c465f383650e2e1d2479146898d122bcc206836310da1adc10c47078cfa19e435b90028dcb00648dc454f8a9e090c11c94c70dca01bc72d80c08ddb231c18282ff1ae610dc250893682f30f2440190b302f22b4c6b1400f918e003c85946a58f9221046e845c5822a57140a1456d8f7e367a2b4cbc517e630a49fe87bf0d8d003e3608051122a03cc42582ad03e215b42b488d3001e1d620e8c76117962ecc1168ce2801f232436080510a4207c4382872503a607440e6814d1396341401188fd158e278c71088dd0b8a003c86d45c5a56e3b8a2b4c1f1122a1b040a9856911bd15b60f889150d82102485781530ad322440e8875c89eb1a6c6318db316650e06015838085bb193c16e411387d22cac5e28c551852320461b825f0ec21a7c089445197d22f8448389fb17dd0cee53f8c04865b30146298bf106471d847ec42ef980a07f66328c5d18a62f0c5f8885304be125494e41eda5d201ba0cec45724f500de1918aae806b11b486e80128067128421b832309c900c60e9872c80572d3401b819d1672193c01987170d32292c563802b00622cf2015c037006a067459c864f00661c5c34c8a4d196e352c5a28a4b158e00ac3d88b4b0ec223fc0fe8b40805700dc01a819d1672193c01987170d32293465b8d4b168a07b4015884b10a62d2448a82ef16821edc3dc8b31163a1af431d811511be271445742ef922a00e46ff88a70c66469c40041ed96a22d340ce8b390c9e00cc01b80f3169207b41968b4505de391a0f6c0f31692067459c864f006600dc47f890b1f6207b4791432d833a)) (q (ReplayFast.packedGroup 6 0x23fc07886b311a2235435b93c7017e19f401991530dd61bbc78f872b038e074c874887509d2229c0d3830923d900ce078802911fe04dc05e86b311a21adc9e380bf0cfa1aec46a88c71dfa038488080df023605ec22b8033002213bc1b0806f0b4e18bc2f2411b81e200a447f8137017a1acc46886b7278e02fc33e946b271e43a415688a681bf03c435d802911fe04dc05e86b311a21adc9e380bf0cfa440446a80df00da0c1c8f440df81e21aec01488ff026e02f435986b7278e231c46a8efd01c208641f4869b011201bc2ee86e70e0a30a49eb8c5b1756040480240bfa0061cc43d086e70c060ee47af88a70606549205ec137005223fc07888c712d602f49e385670f9206f405f88d501be19f498f85351dfa03844208cd100de0bfc8f540e1834205d40b78f5309de0c9c25a40df817e235409b8029017a4f1c3e480f10ace06f447f86750f2247443ca8833108205b42c48871034653f48a98a5f09d102fe09b8029017a4f1c3e480f10ace06f447f86770cf2237c98f8403220102f609b802901e23eac8bb86b31f8e4c7c83680e1033e21049de402981e2231c0148fab22ee1acc05f931f29a205ec06f84f706120c1c17e843702363f1c817906d017a4cb410f411ba2ee076c3bd8331276e05f4a0285250e0a0fa487340df81e200a48bb80bf263e1acc7d581db118e254c83680e10ef6037c0a1900307d21b9c38290e681c3067c81792f515a602f206fc0bf0052076c463877b023502fe07880291f56030c8bb81db011201c40708167017e4f7c5ee836f01be533c077900300463fec60c83d30546110c74840df81c200a403894a101e21acc8bb81db0bc6212418480df10e61fe419a951901d5037e014807103b6038407891770bc62124181830902ce02fc7d586b3118e021459b8ffb046a44043758aa90e0a037a05fc0f10d6645dc22c8407017e178caa391e8817f101c07886b308b201c4a508fab03b6254c05f94cf13a2021c2d7823726e647bc1f8847c82cf03840148071294203c435991771f56076c0b3845902f202fca6780870b5e01bc11d83f10b2505e646385e300de0c2418383a30806140a0b3c0e1005201c4a5080f122ee3eac0ed93df17ba38c401191bf00220b5c99b80ef0bc601bc1848b292a32325419a8b2681df528407891bf00220b5c0388fab03b602fca67939d1e5a1cf440185af139616241f880bc81c300a403894a101e245dc7d581db118e03bc7e3853508f225041268acf0b12200c4398f2d158501c607886b322ee01c40778fc7205e14d42258479049a2b3c0bc407181e21acc03881150fae273c0e0840720ed01c607886b322ee01c45a185c5001e4c5a038c0f122ee528489586b3009a06e483b900308b21e848598f8e805303c401486b702ce03840388d49042e231c4238f2a842f1974a90416780a6038407880290d6e3524038896b0112231c0b3821701e619e411c80c3004645b4682946b13764e7c2da835722022b1c37589d713c61c1439584cd077e0ef42ef81ab08422cba10bc16701c200a40448217189a247c60c8f27076a2eaa10bc8c701e200a407081670fb62184795416781c203c401486b71a9201c44b588c702ce15c411c8d05273e199c0118089118e2b1c56289e31dc60d3c10b42398f621d220b3c0f100521adc33c80e100e225ac0798dfd00461144859817b24fa272a070c0f100521adc6a4807112d603840b382391bfa008c22d867907962aa488087d5037908e607080f1005225ac0388689189a1c3c35b81670fb6022446386770cf20f2ca358023295216d424a8ac7124a278c025942e82cf03c401486b71a92022c07080f1005225ac35b840322ce31343878071118e059c58f917082cf03c435b840322ce03844b583ca80e300a403887d5026e03c435b896b0112231c9ae8c5527ae23cc56280b717ba0d3c5e2886115e63caa05bc8471e56100c8b34071826e03c4014896b0cb21b344638c4d07f61c3ca718ac71c421e2c62a80b70eea4fd2014c167005204dc11c8071106a4d9a038c23902ce250411e82ff048e090c014813701e2231c0388789263e14b405e817d0cf223343cd8ac2847300a409b816701e2231c0b68287128201c43c4931f0a6a14b4037887102e605d40b786790472233446a8ac306520b6c25a8f52850f059c01480f1026e0a1c98f853509ee01bc46688d50d7605d417b8ea90e610bde46384b11ea63caa143c167005205b40788137118e19f433b88cd11a2235435d879529fa440478f86ef22a600442ee85bb03a6071c2c4801909ba13a4682879e82db03c40b682870dde4c7c2ee874a850f03c427b88d111aa397c13a94fb0cfa486c05e87311f161b9a13ac5350f1e47a20b6c0f1128208fc0388789263e14b40b98dd080e339643c8402982ce03c4014894104ea02fc64f87310b5e01bc03880e9047e05b40b994c70dd501c60788167005209d464f87310b5e02fc4a0854f00de231c567824910060a1c0388d032aba42cc5614071909601447b7872b298e071c079861d00e10a1e971817514be3c0213ac1670052250404488c70486091c17f82f9047a0c144038c8b11d643a44228023092a018c459957d162a14f4a14416786ca0eec17b886b0e620d941dd82f72166212c14388c70ffe09d459d8c551852059c180ce23256d09d61dd82f70ffe) (q (ReplayFast.packedGroup 6 0x37432793df220201345e58c1106ae2e641b78761020203bc45f404d8d6619e488088c70112007401480f30cee142c061804301ba193c48a80b727be2bcc02680f115c254ec5ea8b93175a04041ee825f0f7203e44f483c107860de41bd916d0906127424d8e4b064e2f34353914281f3294454288bf0d3253ac2a081b881e3193c463887901120dbc02680f102022e445d1822d0ec2320a078c08906de03bc52888bf0d321d842a0854d03723082077c08906de27744f48395077e3a9c22084830872008a06ec0290d66007404488c7187630345e886cf15e621e459f8bb904be04da05bc7050e2e474c3ac8755181a07ec0fc86391d09010e24780f300864f7c62a8c4317ba1d84327836f226e29ea021c4b701e6040462a8bab0ec204542e292dd26d100ce9ef8c5518862f743b0864f10fd00a600e8089005200cc02193bd183202dc8bb80290086231c00e8c8129e22b1c52589e30112306424786b308b219e41508bab020255541ed8ec30786008c353825318522a04292808704764eda05bc48f17ba4f7c1b78c55188601c63b09204808700cc359867912162bfc47188e7132a2c0a019c6b3006619e448588e70322238a019c96b0052007446393bd00661f4423c8039287250541ac40338052231c019829b00524ef400e896b0d660224463845902aa19e497a850900da4a0c123852d04ea47bc1d180870046341417d80dd06ee0f24129943903fd00ce4b585d900524ef400e86b30112231c46788d30982116485788db178a50e4019825f00e100a607c802908061034207804312d62f14044808598522eac3a18bdc808700a420680f908062f7435983d10112103c5d5810101120dbc5e2825f037a0f02014c6b31232237c3d980f9003a0224463802904f2010c621825f010a25ac028852119024f6461493fd1756193c3538122810b09e43d980f90fc2315407c801d1902022412f808527b2514c9244085811203e412f827912321acc47784952492008c53e8353069e2f72021c0290d66246446f804301f24f6407c808904be007464087b311e62b1c7108e68808700a413c89190d66231c4b580510a4225ac13c88df0f66007404488c704be010c038c42f0e2e487c60e8c3f086a2e7a021c96b0112231c0198853161201ec612935f02020f7402186a7065219e44ba874c8067097c4798ac713c6292c71087a90f5e22e445d825f0a9a15545cd86872ae100a607c8bc50d66246446f87b301f23ccc3e88c29003a022462187170c9e153462f885318aa296c3b08a83196e47744e18ac917561a6447e94b1076e4f7c527401d81e200a447f803314aa00743598071277a02dc5e28f33081a237c01488ff01e200cc52a801d00e24ef4a5086b322ee3f1c4a988d3010a400c2f1884910e603ac184927a816f00cc00e807101e209e40bc80b71f8e1f8205bc033003a01c401488ff01e2295413c81790bb24ef405b86b31f56022446388df20da27441e886eb20ee1c140e2919b01de214c8b68de927fa1b1a0bcc0f1005223fc00e803300e229549de8279016e022412f86b3214e2eac08083dd02f208cc16441bd93c20d3c62a4179811203c401488ff003a00cc0388a55277a09e48538b1322ee254c469880b109201a4184830302f2139c5ee848313be315205bc6b322ee56ac0fd8fc70fc215e43af401d805223fc078803314aa4f1c2b38689178a02dc35d81bd16863d1c00e8676816f00a42b388ff01e200cc52a93c701124d745d5825f02020f7405b8c290f7e2a543a18a4d17ba32dc2bb86a5195502de044802911fe03c40198a5504be4f1c463896b0d6e02dc164cc5517ba04de1a78d3e817b04041ee83c2806704dc01488ff01e2231c05e803311264ef47d591770d661deca68850b263e050c20b817b20060fa437387050e4600449b494b112b621c4164911b1a8e4f5c9fb88fc83a315340e8405380a62272023c0530ea500ae0158053008d08a601582288c5f00ac0298aea8c3b00ac029871c8c1b014c42a46058056014c35745df8056014c32b424f80a600ac127431580a600ac18a42618056014c13042e980a60ba22e6c02b00a640a2271c05309c50656029819482cb00ac02981648b2700ac02991568b0b014c85d457180a600ac450454f80a600ac538453d80561732224c0530891140e02991cc89df014c6c244cd8056252225ac053229d12c60158053133d128e015887a88fb00ac7f5446b80a624a2229c02b00a621f2228c05324d910de015805313d910860298e7487f7014c38043f18056014c80043cb8056014c8a843bb8056014c970436580a64ad21b0c05308a50d7e01580531fd90cd60159064866300ac6e9432980a600ac8ac432780a63982185c05320e90be6015907885ef00ac84a42db8056357a156c02b125d001e0158006854700ac49642878056249a126c02b125508f60158c8c847300ac0298c70846b00ac02989588433014c0158954842f00ac029894e80ff00ac029807e83b7014c49841d380a6254202fc05300bd0706029894c82df014c649416d80a637520b3c02b1f85046e0298e0481c300ac49140df8056014c6db40bf80a632f2019c02911fe03c401986770cf24c7c05f801d11be100c2079100817f03c401986770cf2534420b931f0a1602f409b88c7107e13dc579830726f100ce05e81370052) (ReplayFast.packedGroup 6 0x56491290e1182a2f2c386868f06de28247938a490685011600e80291656027c04480450e2e013407980311a1e2f2c47e836f158a472c7c987611826404c608404d9832011600786bd0052007404488c7009a011404983ab195a020c62a40938d7a24543ea8143080e237a041c76116223204595809f18be4ef432293d907560b2c9038e81240a2b1c5628ac9159a0a9c3ed804b0a8215442a9837b14e638844fa8e79127a162c19885cd0db6142c5139050808b01340078029003a02244638045010600cc2e28ac70c890116026800f0052007446380450b8a020a022c08906b6231c62f8853277a23d45628ac713c601143e7801d1656027c7c98c5b00721e4429885270792087404981f3285d02f611e816c809b003c00e80291656027c04488c701e6242c01880bd10a6240c02688f5008a43843a38ac7158a40dc793916d07a2278c7c99560817b01ec5ec871727510136018890b01e6003c00e80291656027c04488c710a6240c47a8ac713ae013416f919f22da0e74220899b1e4e1d84240404d90a6240c47a8acd127a2b2473c8ac71c4229cc5628b2b013e3f244cd802706de0a745708b830c522a943da913b0e2e17348334031921603cc00e80291656027c044906b02b2476401194391f920ddc38b91ca801f003c00e802916560224463803101e2037412f804d181230745cd93d1091e1c5c05e8e1b0aa90376044801d165603c44638bb31722123c1fb93d101ba03bc8c988ff00460ecc8dd404d811200a400e8b2b001e1efc0218b99091e013451540f1976e2e7460d80438f7e03c2018c00f003a00a45958089118e09e401880f900862e747aa8c1b0d4e399c8c9836f004630dc0ac8bce80870224247801d00522cac9e88043173e2e8c5cd87170a9a070c8cc88ff12062e4c5d592d700f5010e9e88089091e007401488c700860e0c7b3808300e711048cf4043811209e400e8b2b013e010c61d8bd10ec2568c7eb802280870f6c080848f0e2e2b5c536915f14922944525890311760de46a88d0713d22b1c0398671078623f437c86fb0f3a044c0218c2501e630a2089ca3118a1010e28c8cdd00861df207ccb2b013e0d0c5768c0d173230246058c111492293438b86a10a9a14643b087b7114a35446838c6b156e46643be878304c6445437d804385e21612018c00f003a00a4595809f0112231c6568031068630345cc8c0b1796292438b836f1f26373460c8c13088243ea018ccad001e00a400e8089118e123c0418cad001e00740148b2b0112231c079890b21c2239c809844100623d549ee4031891e4f441908f67173e2e6c03d89030385003e00781150012214c00e80290112231c07c8c0b1856306c481848f0f7615345df8ed51862010c809803081f3003c08a800910a600740148b2b013e022446380f91812307491b8717236e2b1408987d11d7600c2089cc2918421d841398a2515d22f3207cc00f022a00244298029003a022446387bb01f2123c0d8811d18221d849bd40f98d3e153408a800910a6007439780f902261c5c6778dc682272be42108c3a81f31a7c2a6811500121eec429801d00522cac04f80890fa232b475d93bd045623d40e18ed5158e2be46068bd107a60eea007c6c100520074044800f081203e4079891511be1f240894123843205b207cc0090bb2214c091848f01f1048e5958c0d17663024605871704be153434f812281f3240c077804d9206214c12f83d91da2487c94d8ac713c638843b8400f8052007404488c7001e00242ec8667009a0dbc429811d01f22ecc604854d07aa1b1a08ec48f1a0a32446048c0b21c21a7c9de8786809b2cac04f80b7009a1d84429809f06de03e46068a4f181103e6481826901df2ee45da81c3176d02de6088bbd04d22f52007c01d00520224079800f02250136247871b18222ecc604836f0099010e04f920503863cba018c557188630a40e18c36801f245407980510d8200a446387c911be0f440078ccf19a2112c3c980b703ee03cc3608029003a231c021814d1c7649fc18e8030808700644638a3d011a3d0c997400f8d8224543e488df07a203cc01488c7159e003c01c883301de16247908d47087a45b4021400f8f9224540148791001e0bfc7ea82490c72006429b40ef959e1b0448a87c911be0f440798051118e00e4420883503ee09240a6811d265e02de8b68d0500874f5c2b4400f922a1f246ba8acf0d82237c1e880f30052231c3c888a90a6e212c007801904920c143768d4722da15a2014c6b30052010c3e480b714862e043c88ad30a5a036c33c40b781de02dc01480430f92245407986b3003a231c20984790072210433c81a703461d7c93f86330e0a1cb44fb8d0527cd03be05b804312d600a407986b30112231c3678af3010903761fb8bad17222ed45af8e1b152902160428bc4816f010c01486b308b21a92021c0290086037407986b3016e27443ea8c290052010c06e80b701de1acc4e887d50f6652c40798089003a231c2178bab01e3153412f81010d4e0f7476b914314a222ec8c440ef8052010c50380dd8fae101c4e740b78052050c463804329620074079863e809b15343b095728087231c044801d005203cc35986770a1619e4061804327be013408a86cf0b8a30441f481d1181101364638089003a00a407986b30cee142c33c80c30086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43445ec890111e62b1c525929f179a231c33387db17a215d45c9804b08221b0c4b5889717aa0234552825306d10026079801d001e3ec404488c7006e159ca778ac713c6292c024809f1656266c03d809307620024080933f06862e4c247876d096900267d8856729de2b1c4f18a4b1656024c1d880f5013e266c5658a6b0012020c81a94831ac20244379917b179a1d840b340919b8a3072041c009010602443b080b681271a4c3d1869d1816123c42b40838822080a03dc0f302b201ec0078567003a231c682855b16563ec4a778acb14d62b1c52589e3147e02243b6876b0ec2020c6568ae3202e1ca446e4083813e311414a8c2f160230ec192869d16a6470c705810708f901ee011801d1656231c0078fb10ace53bc5638a4b13c602241a195c112ce1d8465682d28093231c0798037003a003c7d8856729de2b1c4f1804902b20a847a88ac7149603cc4f181590046231c15080a51c42003c00e8fb1011201ec429841b0f76420a03dc0f3001e231c4b584d88093231c0798037003a003c7d8856729de2b1c5258089009222d403d848f0e36303c94f808280f700dc02488c701e600740078fb10ace53bc56389e30112285403d8afd17a6303c3d1845f11864694083826304ca3114193896b1da6307a03dc0370092231c079801d001e3ec42b394ef158e292c03d8c0d17964acc041c8c313a901ee04480370092231c079801d001e3ec42b394ef158e278c6e18a15116a292c94f807b01061adc049866717a22e4c5ea841100961f6c5528665112d024e35b88c7003a003c50a80891186494405b84d704a6104402587db0976225a041cc21118650a203dc8c7003a003c0798a1510a63ec401b856729de2b1c5258049116a4a7c04489e31b8622cc566893d15962b244b58b9b183a50a457886bb24a2469453d83d304c609940838045064e19dc285807b0a060864280859502da10dc747407b803a30740078fb10bce186c2fe91a70b36308c01c93e4809b1e4429a92c6809303cc01b88c7003a003c7d8856729de2b1c04480491336292c026848f181e1d8494f89d4809b231c00e800f1f62159ca778ac7011201244cd8659159a24f44f189d7142a013457e8bd3181e1e8c0418b5f07a609a40838969235a03847218397089e0352026c99b1496003c2b3801d1f62022403d804d0762175c576404d9336292c4f189d7001e159c00e8fb101120134041ca4b13c61db43b5823d020e0f1434c407b803a003c7d8953b12d64a7c5e6404d809a0f4c03d404d96be19641df8107009a01ee60692b30ec22752026c969235a011406a804d072d01ce1518986809b328c0704049a9de2b3449e8acb14d62b1c4f189d700e6193c329865118722be46068c91187e494453d83d308a2214c131868d0d0246b4022861b047a05b475085c70bf90116227893e806f03cc00e800f1f620224463890d008a013401b928f1a9a546ca1c88fd158e2b1453989e31c422a2450a94391656191c45c80490c9e30e461e90590f6a20347bc8d0b2a62330a039c64f17a10136022890d01e600740078fb10112231c9478d4d287223f456389e31c42546c50a9439013e22cc02488c3271a1adc79987b52985012626b8c4f14521aec20793c31842237c3ed8bbc806f011448680f3006e3f8ca1c4045921a022424a8685004500de00e800f1f6224e48e540319fc63f22014c9010451003e00e8089118e00a404f8b2b001e00c40798b0f1b5e50e47e480371ff601240268991095a011465b807b095e56ac3d98073239638bc1fb40738062003c0448495143a008a026c03101e600a400780371ff601244638a1d22d9011608f8fc9138222fc0bb89c313ba0b4c67b822d07ee0cfa01bc00f006236bc5878fc901e650e448c801d00522cac04f8089118e45bc246919d1b021104405802322da0b8c24a88bf239629f44ee87051eaa11549c28257227e0cf42b04031811200c40398279006e01440228084806f003c48c804d2b5600dc2c0810e806f003c02695c503f6103c35e807304f200c448c8029118e14fc8c693eb1e4211fc2768037087d0136026808900e6097c018801d118e13446408bdd17560404695833e80e700a461b801d1886003c0398ffb178901ce0188bdd18521c5c044836f0062007400780291656027c463854d0d3e4a848cc92ed14921da46aa8c5518b62f1401c87d10f2656ac11084ea806300740398029001e00c40288045178a2cac0448c2900862eaa022c00f118e0112039ccad009a00a40078031003a2cac04f808900e62bcc6148c810a9a1a7c9508a4914963544563808300463dc47b94083892a523c47e8761277501ce656804d0052003c0188403003a2cac04488c70d362344360804f185232045d58555020229245288d5113d201cc7b882ae80e7003c20189190052022446382531d2a499413b819d004501360148c36808b1b04290403188063fec57b83aa801f00a40228c37005200740228c2b0112302c2478f55001e03cc485803118662f3c48182690bae2edc7938f10808b003c00e8089118e01146068c91009a242c04b808317a209a45dc8f27173e01cc7b34083803a303402680971206214c48580291656027c04488c720d605648ec802311ae0ddc1718ac4809b00746214045801e00a400e8089118e01146828557091e2cac04f80f31216) (ReplayFast.packedGroup 6 0x240476c4085884a0ad4403406588da45ba026c0dd01e60024026883118ba019404f87bb0f7a309c7038bc280cb021400480f301ba01344188c5d013e019449090a70325021607980dd009a209c418943900ca238447f800918ba3164693880b0b2222cc4898c4b01e2380c5638ac515962a2453587f3056a0214602843d013e067c92c8170810b002407980dd009a209c62c880b11661fcc04f8d270126019447f883118ba164420b8aab010a171c2cb85c318821cdc34d80ea81273164278859d09a63102042c0f301ba0134693818500122c340e0882718b20b0c1608417013e20f42c888b7116a0294126831b0cfa310406180e5049e0fc44ae80f717510196079804d01ba027c004883118ba209c62c883d1076202c0428b0d11664c749608c41180a16742cb806501260294a1c87f3151a2b24222853b182d024e9608c05013e4c746208bdb040e239c68b8c1718ba3164586943f287239bc5028ac507e22a24555406581e603740268d2700ca069c47340658cfa027a026c0dd11c603cc06e87b3013e013407980dd0f66164403293212921019604f80dd001231644758441180a23fc0428bdb161a03cc3d988b7116a1e4429a8aa31a2e068460b931f18820194625890f18ba50e4245871715b6281456286d5012501960048065182d029615e82c3014901960048c05010a2c3445b88b509161e643848ac513e227d403293ec810b03cc06e85910093021402440f381e604de004947481e700240798c530f722f0a07cc8370a5e548a079c0dd001203e42c8809f01e61104231913908ea30142e081370282050c3e0852f0d6218d482a88e10bc9050e96a80dc82832ea460b848b161a22dc45a8c4b28264d4c59981e51ad2262c5638ac51596292c4f88a6b0d22109c39d84f90daa06340b24137813e039c60b848b116e22d4a5884f50cfa312ca0993530a5235a45638ac524ae292c4f882370d262b0421340f3801203e460b8c53013e047408980dd175203cc096c591013e04b43588c4b076a2fc41f69459074a03a433a8d4f2a4601ba096c8eb013e048622c8d4e823b00246324115813e044e0738a2e81f303740048d5318c903ce3db8c2681e3312c38287090dce3102077c0e7080a09141d340dd8012318205bc8b711663d0413287a8814b14d4296806f014e061405e409782721e5a049c9f113ea037c21240918a66294c00d4089916a22cc2fa85f11d1102166938a75013d020e29a883b0bc901ee04f80e728ce19f41d48a2f23720c1c00c824a80cb109436a80de80af1ae433f405589164212024c09f2a4214d404f86770cfa03a46e88797048e08fc1d0806f010e23b42f28fe1113e15cc3a786010c85010e3b488531bda23cc5638ac51c422a243d385f11f0100e60748b96806f004425584dc8067105c019807d2582238496285f30f221ddc295817c8067301496088e1258a00dc2ed8032806f4b1496088e11c72316437384672582238423292c511fe1c1403e8f090f2202545638535184e292c9508c34806701f43c840238dc61b7c19a86f7038100765868ba9166618bc399400f978655dc5f84009918e022400e800f1f6200240118893006e313460c8c430aae36ac3278729158e2b2c6148a3f149629ac3618033013e09042348c3700ca0cac6fc84f301ea075c06188d3029d00ce004800f189a0074621864f0046224c46385570e5230a40448c191b562b1c01c896b006500e61508037801e00241fe8023803a00240078fb10112008c1c1836f006e313401c80491756010c9fe804f010a01541298d190875012634d8c4d0d761b0c04f8241186e30a49fe882b15aa4bb402b8c5f0a161da46ff8c5a8073003c0048c4d006e008c1c1801d1f62022401c8c2900862eacae293c70a462b1c5658a3f149600cc535896b0f9e027c12084f3186d010e0078009189a193c044836f070615d45248d07261e30dc4b593df1f76315201ccc4d0c9e0e0c7d8855d0d4615349599199149631545638043010a103457980390a45010e626840f00723edc291403991fe4f1c3e488de806f00740048c428047002400e8c430012008c01b93d9001e002401b93c70c9e00747d8808911e62b1c5258c4d253e15d46148bab025a1b0c6d983aa806f00dc3278039001e007400480370806459c35b8241013e1a6cae288770c9e3ec40448c4d175630dc08985750ec2183c5244039801e0074004840322ce1a6cae287d51f62231c65681171cbe2b64973806f286e0a940cf852702424f043034037922e100c327801d0012003c7d888c7006e30a494f8a4d149632dc5638039256e23f462a84831bd21f2422b843911be50dc27481411df900e600e800f1f62002401b8c29253e293465b89170806022442593d700922f143df825f008632ac5d587c91bfe00e44a588df18de4ce4453404980124ff4007801d0d1232b402b40378012003c626402397ba002600e800f1f62022446380f3001222ec45e836f06ee008c0ac8bd321a22f445ec890111e62b1c5258e21253e15d45e68b930d8600dc486840f251a237c3d994c2806f02240048377004605641b7800f17a600745e880f321a23ec45ec890111e62b1c5258575172622f494f8bcd0d862b2c5358a3f116e231c33387db006e2f3c37984f2806f02240048377004605641b7801d001e3ec45e988bd01e6)) (q (ReplayFast.packedGroup 6 0x39e43c18293156a221c28580411df1094629a870a849f347c7b2424191fe4b5a104c1c1041242e211dc8b3003a1fc20f3c67d0186079a051c0a31a460042119c5970df21b6a114c40b1ec1088e1ba8162843b33b479c420383b2124c2c141f1849a289a054c0a9077d054e0f8811102a50626055818902c507f64c1823883e72a1c4cc87f10fe60df40f0c59d0b2e0af405e41d18d4212e422441c58ec234720decac513ea2b1c51f86fb0cda062436e41b990b6096c0ff41b19aae0864a8f41a392123a9a0cec7c3149a292c73c8a670c0a20647d24193a2f20646312805f147105e6282879082ef146468990b482cb032406880bc82b300748714141961e4a3c6a9934b1fc6209c63e882d1f4203a404584d5005a426c8fb407da51e354c62e8141251e053c6138fe311fe4a3c6298787026a01f4620414fa51e309c587928f20b2312a0a0cb0f251e4e2a09dc4d5029d04560728114826b209c3c8812d8a6a345c87d411b91760dcc1ba93b3000e147208ac40b0269044e0038a16820721347c08333201e220c2ef80c68147012c1fc810300de028c292811304d6540c4a14113855e0bfc15841038a5e18ac2c740fd87f23d6207bc859047103ae24d9120816f00246204091846a0e6c133408387ba1f8c712907c80f73a2c69081e080ab153440f404d85820af412740498e0a1ba47d8401d80120072023ca2302d900ae0e98a9710350076024947518c2268c02a8c41009a164400e8c2701fa0124a3a8c6100aa31040268827016d00760238bc3009251d4630805518822c340268591013e14cc00d8c590b3a166c2cb885d00f623ac4058d271062061462e87171e4602240158e7f182e01e412c8daf003a1ae4805407b809251d4630809f079a0124630947517b61644023809f0a66006c62c885d1786317407b80830c5618d409d857f1fe5011e0248bdb28ea318402a8c41161a01342c8809f116601ec08980eb020614cc3e98a1f012219dc85380f1219a316434d86b9189623cc2c4859d0b36165c3998ba9158e2b24565808301f203fc7108e7914d6185462e949d008d044e586880b1a4e209c418818508ce11c462c943918ba301460b859b0b2e28140af84370dae3c5a081cc2700aa3104026859101fb4394075c84b10ba040a03dc07b184e0124a3a8c6100aa310402688eb21f602de418943921c901ee13c804928ea318402a8c41161a01342c8809f214e03c447590fb11ce202c693883118b250e4a718921030a31742cb8e7f1e2e2b1425b8311151211ac17083328093164404f8c6100f6012462e8d53182e02dc07c9139022a04b45d440b798c2012462e8d53182e4b5c47f80b711c2050205bc09f00f6044c0268055188231840248c5d25aa312c38488b325ae23fc6138add1aa6305c03d8ba91ae203ac5f880b71d3503ae04f83ed074a03a46a788ea816f38844f18c1703ca1c24586804d116e2fc42fc923907b602dc5658acd01fa29ac49e82392206078426284c905d605ba024c0eb00aa3104026885321ca0124630811b00ca305c04f872f01d6314c02a8c41161a01342c88c2728ce2ea40ac880b02ab214c38b91b7158e2b245658e2102aa2ad20acd5210a5e36620aac5f11cf2214c44180a111020d1c2e18625146628d410c816f02b6076424980ff12c9046e42980eb10ee01ec13c804918a631841c1805518822c34026809f0cb222d4625870911e62b1c5628ac914e638844fa8a891cf23bb455a900f0be213e408d8c17124247644718c5910163c5c6658d2f19fa028415a820d0bbe031c3c082210b0a09447458c04823701ec630846d022a0124630846d18a6214c07580551882312c38488f3158e388455a84f90be23bb45648ac5151201ec04f88eb10160284045882d18b2296400e40eb90ee3184a1f890100ca312a044c85313b101ee5e1805518821c5c0248c5318c22c34026809f116a22cc03d8d5308da01946c0937518ba13d447f8ba910a602243998e89154a03fc07d84f9023501ee63080551882013404f8c1700f63174a1f885321ca2764613880b11c65484589892080f7305c02a8c410e2e01246298c61009a4b5496b84f52826022411180eb04b20504470882100f631642ce885d0039050663092d50b22027c45a95211eb603e4602848b297503ae02a8c410e2e01246298c61009a164404f88b5114a39fc6138c5901f2019e4109520809316440248c6080ab318404f859111661b9c382814128ea0fd447f80551eb644c463e8d4f18b250e403394e3158a2a246df849f2a5a1c8c4904055813e0504a3a83f511fe164437387050dde055c45b8c0501d623ac220846d182e015427e40eb813e1644a35867d0a160504a3a83f50dce03ac3a28c4b180a23fc62988c30e0a1bbc0ab8b0d009a22dc40588e102aa20840098c5d12420614429957511e62fc40fe8ac7158a2b2424a809304f229cc71089f11cf2109c2e187811e16220c175858482ab027c0a0947507ea2384405859128d619f428586e711fe314c382804d18b23c245638a730f0208841d441418b22027c37387050dde01f4026931d11fe050433c867d0e8a14cc29a8c4b184e055440588271062538ca1c85ff18b905569a281a115450506377946b033e00cc96640f79a2e4b1460b8c050916504479d40f3810e19e2075c0eb013d02965a18c7c8127) (ReplayFast.packedGroup 6 0x3741ce815d0d560cc4384842107a60f1440a88130ec60f54405815b0b3623cc5638ac513ae2a243fb82b10dee23ac7ad81db03a611041cd813712da26f4162800306e6082c1c9839907c20352158c3c50b361c244798ac513ea193c36d415b80120e740ae86ab06621c2421083d301ba0f1440a8813101a0f544058f09158e2b145658acd1c4227d4535893d056218740918ca1069a0a4c3138a330432056c32786dc8247078c0ee8122869b1edc2b18d6e85630f4c1ea86f711d63d6c0e9816f08820e6c4e682390926077411984c708060d320aec33107a614ec1e9848b082e0cc438480dd078a2054409876307aa202c4f889f502ba0ac400e87ef0a86107c36e85372395107e36a88eb088210a2158c3d309160cc4384842107aa0f14409881502ba23ec5638a8913ea27c420b877301ba148c3b1880b0fee14fc16082c30dee0ac401188eb02de13c40af8423083e08e429c850f0bce44e41dd850301f105764fa89f10e12218c43287eb0fd2057437b816f0472057c37188bd0859150e45e86d9085914fe3fb86db05861954158415d90c621943f486df02be0574091450f902620540e0816f0ec6109421387ef05820b0c0af83f1066a08e42878543131914e61e986ab0916205440987630ee60cc41ea839b026e0dc429c853f13e210946e787eb0da6472a29fc3d30d5614ec1984539891614e429dcac50f3114e61b889f113ea10946e780df058619541f845378d560df4190452b93ea14ac2ce86da8a5727d45048b7706fa0fc2291c3c5078220341ab45218f221e5c3e98ace85d3391c7528a7d1c4235444fa8a8915421dfc3f88ccb0f96403c441859d018e082c17443d984ae0f641ed451d9106173c44344198d6a106228ccab51c463c8a284c6bf0096161c6e086350c622ac496284a88053231401442e9861e0ba20e8c70f03a10656323819486a32d1c1a8405980b60162000c373000102263de80888333240c0cc43259e6e0c9200ac6cd0029005e36680168a0b1b342de45038d9a16fa0c1c6cd030514063668726816f1bbc05b44ff8dce02da27ac6eb016d05f60be80b682e705cc05b44f38b6202da0bac175016d05ee0bd80b689db16ac05b44eb8e4a02da274c723016d139e2da80b689b7169c05b449b8b6e02da229c5af016d0ba617085de83a3214c22941958e1e074202cc05905d1000600081948373126c0dc4177918205da044c90301111366482902a8333213c0cc41bd8c9206f202ac64f00a9135e0358738819b23040664419921e1062269c6b115e90b4e3e68d908467241416941658c9208ca010c02102c9026e6b2809a89a3359c31744c188c6291a25dc90312c504c6482813081771f4c05d4025804a164a23ec02508f9045635c811489730fb468644b58de61e9219ec8c30d590b6619e83b0813b0b6404e44af855a47ea256c6e9016d128ea1c83c1078a0d5c7849509199512861e083db0f7a0432246c44328dd0026004933c849f00241274481801250f2007c009001d11fe0048b4e88f300249a940f1801203c2177c00905dd0cee004833a80a70024029446980122722196c0090659117e004943e84ab002412a445980121f0222ac0091be50436004810c889700246d844498012366a21dc0091ec910d600485f8885f0024a5744218012504a20dc009220d0f1e00483c6882b00249f6441380125082208c0092791103e004949a881b00249d0440b80124e2a204c0092695101e00492ce8807002485f43fd801235c21fbc00916650fd6004900887d3002436243dd801210521edc00917850f560048b0c87a7002460b43c9801224821e2c00918b10f060048c5c8777002461343b780121b2a1d8c00918c50eae00486c8873b002461a439b80122f6a1b4c00917510d6e00488c886b300243f243578012314a1a9c0090fbd0d3e4d8831f04310d0e18f84ee867b0024599946727150a8e0858551054625ca198c00918950cae0048bf11ed2305a0e7c009184e2f6c0e78c5286532c3c06e42cb86ea0b2a192c803013a2002190c009161a301462c816102ba0b2a18dc7b711490c462a6864f1c310bfe245902a85630fc401141f38c9e03fc1be837f055a07cc4d08a6f153a1dfc697823081ff193c17f899b01fe2a2c026402380461bd436f404d8fe601343f8421b8a9a0872108c21b1d3d06ce1b784a281630dbc1e98d3d0bae09cc7148ac7158a0ec410889d713ea1b7436d80b1036613fc126898503120ac40b142ff8c9e55e434942e3916a007436d421d843a25da169c1dd09261312019c709016e0024382803311d6387c37542cb8b3a165c05e42c990a2494a158c44f07290abe22092c5099617040f1816c854f19f45cb85350f1e5482149c16f242d02b6193837505250016133820d000a378a054c0ad01510a961f791390afa136a0f8c1f10b3d0a861ba824c853b1ae412f429b88ae0ea41d283ff049508fe413823f2a4214d4879429580d61ad4072867f0b7214e212fc5d104bd03ce2e880f28527194c504409d85ae0b4404e80110b5216cc5c741f99226345c63484e703f22c8a13bc4a11a8509d669480f281471ae43ec80a284d333841bc83bc84cb220c76f846a84c7271c1a6414b8816035c0a5425f8cee19e42978e5b00dd096e5cb86750f2d095e0048bf080831d8442987c3158e2b2453989af1c42))) (q (q (ReplayFast.packedGroup 6 0x1aac19d848b1cde5064a458ac7159a030c2209139147e24f426385c10cda0bb437f88e300be21dc1e4434388c60e941d180ed03f901461a18051073a011c21088b700020d5c4059327079203749608a530dc210321a1c3310e1e011c21088bd078a0c041dd430b84a20a92180ce6519da4a7a171c4c101b9014602886590761085e06e8421117a0cc41ea880b06e2077443b8b5b00be2b1c51f95c283bb10243554051823e07741cd800101ba11e4023842107a6202c0288ac709fa3d6c355405181ba11e445e880b14961a4c7ad80b301ea0cc445b842105c6037423c8659023e0f4c1ab880b0d560cec1bb848b09fa0fbc1528217159a470449e805110ee0f24471405181ba10841e9835707aa0f0402f8a9b022e0bb417983e900a2369c26341dd800211e4023842107a622f445b8331078a0f548e381dd14662a4c16582e3103a0c041858ac7159a28fc525893d0d2217ac313855f11b219bc39a838724990c2e00488f286030dbc1ba821708f20cc4098830114962b1c051430186ea0dcc1b788bd07aa1a441518692842f22f45338a631496340447884a7042d0b8e2e785d50ba63a846c58ec485972044407816c83bb0dbc23c804708420f4c19891c706ea0dcc45e8001078a0f5411e82cb089a0bb417189ff0602124c0ee84c6860325c408583cb20622d4a171cd0111e20d3a165c3710d56037445b833107aa202c165805f0b9e17542888d8b1d41017e02f8a9910390b2e43b8408842f22f423c83430d25084647580dc83a7202c0d6cf5b01b9011e02380dc82d31a6c99f8ff307f90266880867d0cf214cc1db4047901600843558371035a0e6a010c45d11d5002e45e87091bb223ca000c80b0ee6037429180470d5632cc04c88bd008e00041e280dd102a204c3b1833107aa202c21083d302d208441b9837516b62b1c5628acd147e3884544893d042e0e2c1c380d1004208cc26184c503a605b41e589bd19ae1fdc2cc84f90246002c6a542178ee6104432c8331042e1bfc01283b10cdd085e3b984110cb20ec4336421190160374023819b83361aaa0fec43d1fbe0842046c08d0422026a0b4c6ab078a05a40cdcf5b073505a61e98659084222f419883d506e60dd41d884930922066c0918219042e08e40b689870616570c068844f1a0e28fc4b08a6502d21c248e0419b90c61c4c4798ac7158a28fc54495c303a605b44de823d058a1664664401f8926124481d801f0e121c4c0fe8168803f033c1f081e50926124481d8b6f11461c4c522801f089e066a0aec46323ee34d407683a507520fb484d40998002191c3b980dd008e0004291880b06620f14355870f0ee610448118cb30841011e3b98001078a148c06e88151026202c0ae8301008e0e6c19887130e2a1dcc20883c50ec6002404c842107a639bc2458443158e2b144cd8d9313e219341a68424808f0cc438987150e1205743b98411078a1d8c1ea82e305960f4c245800916b62b1c562899b1b2627c4544864d008e0d3616082c300a5011e2128de3088e011a19ac257092a105c21083d3091a3dea180c77301ba0f143b188150002104440588130a46057404c841708423bfc9e942e391fe339c210415d86e20e6c0ae82cb9222339a0aec00906fa0dfc21083d31cde2b2c535847902b90ac637f904482bb0f4c24584210007196419883d5076220a48e08551017900063b9852301ba354c3b980dd073a0f14291833110160f4c210800111d6110400186ab09162d6c56289f1039619f433c815d016e055c20a91390a5e056a0e5c3d30d56122c21083c516b62b1454489f1158e388400484410ec6088c2c8820b0fee19dc16082c3039613d430487050d36122c1e28b5b159a24f41988f1f01aa21d41dd86b906d207946bd84c712fe0f9419c861507b61f6445541cb834e1aac22083d502ae4e3c8a68ee7084e10540d581cb04ae0dfc1cf83cf04a60c9c6a5422389fe517405b420ba10e3aa4a6684f482bb421c2ed900323f213d4a908fa303423ac2078c0b701e2055c95d88f6800723ac220842106623d6c962800306d2008c0adc0d5077504461cd825709020dbc2d240d5878a00241808e6480471ae46a4400388420f4c00184830146008c56340a3866239941e24023823e0cc47108022806f137478f84f480470f143b180091cca4adc56283bb151203e429785910cfa1fdc8808ef680070e6c198811f1ed627fc68088f70e0a03c427a85db1f9d000621083d30ee603741ce83c50a462054409833110161c240ae80090006124447d8acb14d6056c011820b0e120f4c24888fb158a27d40ad82e3159a24f45448ac713ae1aac1e2876305620da4186801105c61aac1e9839d078a0f5424b82bf02220e6c00083d108060f3c1ed826b0c9e390401b402386621c2421083d3092223ec56289f505c62b3449e8acb14d62a245638e2113ae1aac1ce876307aa023c111836905620afc1cd800108060f6c95b83bb0146119c475400193ae1d8c000804503b607044c3833501aa008a15fc463132d0ac67ad82570e120f4c1ea839b090209cc0008045066a0702111c42107a60cc4105c11f03ca0fdc39d415b8e12124447d8ac5151227d456386ab078a1dcc1ea86f71eb6076c0e0839b026e261c37b876300461b445c380d58596266a011c0790fee0afc19a80230446266a001c0090ee6) (ReplayFast.packedGroup 6 0x1e447580810d564b147ad8465073605e41dd869f16ce15343dd82f5037739ac53e8aad1bba06ec3908d0709220dcc1ba90bd0a1a014a0bcc5310c6a179427681638a4210fc0bd817d002233ec137836d066d020642687690c8e196404f872f07aa11145638ac5159238848508a891fba39e45b3837f06fa0e6c1dd91390a6218d412a85e512f6147ca988591000e0ab43fb8a3913520b04312904d04cd01e640580010336148c06e83c507822044323801f1b5e117c1e9884d0ed2196404f83d50e2e46dc8118ac7158a292c71092a1077623ac03c86ab1fba080c1bf837d07361bec89c82cb0a6208f412a851e80f34b147ad85310c6a1794281801902f21f4c040401f833650e41e2801f0aba179c3238659013e0f04407852301ba050c000872f07aa1da403c8daf07a6117c2228ac7158a2b2471090a1241239e41bf837d073612e41ed83490f7a221c28f8625011f093451b40798c62202c47188ff0d561da43238659013e20441ea880b11d63d6c962839b0a6234942c884db0e2e46dc8118ac506e60dd44fa8a890db61b8c3fb86fb059626044da816300f20b1200fc19b0a4603741e08143075a000440583bb0d3e179c04786470cb2027c1e28769109a2d9c2a687bb196e3a2456487050376047c6d788eb003e0eac1e992f91cde1d5c355862d258906ee42687690f7615347448b671506270c34a81bb196e2b2482f80b31b5e13bc25d83d285770f941f183d305760e6a065c0cb1e690b9e0be84f485c7065c1fd42b1a57a1aaa101c649091623f456289f502ca14aa0e9c64907aa27d42958b770d56055c21e4187a4120e6a0a1c001030e08440c38143101603746598522830f050c000818701ba4af4291418784ae074c1cd836f090210d41e983c50286061c1ce809f00020f54405877301ba4b0495e813311fe0f04a1c91951022203c0ff8ac713ae364c84b820283a7074c0a1c14301b90a161eb83688413141c3f6414382860004104891b1f99085e38284f48413050c00082110a45050e19d86ab030e0e7404f8257078a0f541e9848502860e6c24084430336148c1e087731022203c22f9439232a07fc56389d71b262c64101c00d0961066e06e80011016463a0a1c0010286095c35583d3090a0cec0c3839d013e0f141e0845f232a17bc56341878002202c0c3918f01b9061e10b83d30406095c00083c510160f0406e843508be465456389e3033619dc29a95210406202c10b80dd00020f141e0843508be465456389d704ae0f4c4f1819b0cee14d4566893d158a27c440788110ee60e6c24092510cf2030c475839b07aa110496284c5098610541c88349030e08220cdc6b506d255545af819a842f080c00082119b5e0372101c001101603748c7852283cf110c35541ad86620f4c2108e34831b1ef41ed416988f20eec2058310829707d40a540cb8882110c731839a803f23fc1584001878a007c000809f073a202c06e88e311fe02663b490a1158e11e478440018002037202fc2b52301014629687908003014440580210d560144000835706620f14405809911c623fc48888eb078211b468b80630a6a19dc02f836900464d941dd405f823e017a04cc3c500a2202c45a80990662238c47f88eb1a2e008c1dd847906010266028800106ae202c475846d1a2e11c429a867d0cee4984040805f94a60eda028c001078a007c0048331084239945658a6b158a27c45638e210ed203741ab880b0e1e014435592c107924c9c1dd88eb258a14d46cf87b30f2101461e9848b01ba10841ab833107aa202c47588e308820f24213842510ee4c9c16082e70776102c02885cf0c2e017c0c6861c80a311842f685d500bd011e1dd833107aa102c339905d07e1007e0008357078a011c028836903ce0f6c00f809902d20f4c1ab80cb091606b2065c3d308420d5c06581ad85c61aaa065c33103ca0f545ad8acb159a29ac49e874107ca0794926906f098a111c02f409980020d5c00f81e707b6011c1e9833100a20da40f28421117622dc1e283d510160e6c031837306ea1aac0d681690266032c3828709013213d2099c4410421032e1f2885d1e12160c1018ac7158a2b34248897913ae2a2449e924d099604cc06581c102da09344da8219058a16643fb413382660a141c841ad9016170496380dc803f01441b4804707a6079c1ed83e50662079421088b700020f141ce933f035a0e6c03180cf042e007c2e785d50ba6357210bc2f105e649346ac8390803f085c43b833107a60dd421088bd116e0f5402f86ff003d085e06e86ab1016102200fc01f042d06b6023880b035a0f24158c8e301b906b643b8051267e0e741b4804707a6079c1ed83e50662079421088bd116e00041e283d5035a160c5ad82f3158e2b2c51f8a6b0e820ac402f41ad808e0f4c405848b035a1aaa0f3c051008e00041ab880b01ba0bb40f386ab06760dc41cd82452916096c979913883cf0f4c21092c109820f241b4839b07c21f3447592c50a6a079c4e98d0101450bb600080dd008e0f4c198805106d2079421088bd06ae0f54405839d267e0bb41cd837107c2033c355838704421024475887708824b141c885c113b6355468a8a012b86493402f43879b4210221a6c17d016d0bb6028933f073a000406e804707a60cc41b481e5084222f445b835707aa202c12280091eb6)) (q (ReplayFast.packedGroup 6 0x352077c3d1065603bc073946729620a0416c867d200609041e982570d560aa4242828514da4cac05b424184825092154c32b01ea52c4210828587a20cac14082612962039c1e9825708f234f456289f10d56451c22091391dce055c33e8529074e08dc060428188c6451a130c3d907a503be195848701de0f62082c71f0209097600492b683bf077c21b4229844e440405b84f50bb64c22113c6790cfa1d142ed84fe8423210c101c06f0cf2069c47541e18fce007c1ea87f103c21fca06fc39d0c92027c3f3801f07aa26444cd91cb151a295c24c87f3009a1bec06f41fb84ae1aac19d91f483bb122c47e8203158a0af4544833283b70cc4209828e8317004c87d819f0303400c33e417d8e06076c52e417791c6239c18484ff09ea32fcaad40e389ce13fa049c45707520e941ff8558809f0aa415587d9009d016e96c8086806305d40188f9102f900c624d8800801f003c24080dd122205da007c0dd090200c449a809300b6003c04f827d026d003e240805b0062024c0718479090205dc02d800f012600c40c087d311fe038c0c584090659062e323802307390606036806b01260254240817700da003c02d80310126012c1e8923b09be23aa071c91301c6043c31a8d1682f3240473e4115a45e02da049c0dd078200c4240817911fe244c19881dd0776188c42987bb04ae0e6c1b783d5001e09e424084b7092a41c40498ac7158a2b2400f8a3f1c4227c473c87e700fa3c2c2b5949d022a0e7421684250d52062c1c781810dfa3b7c335418188d60604015417981ba05de01888e2822b3b64443949d003e0c3c1a587e7136e0b1a07bd489002213ac27f40eb81d63cfc07b88f281932004229806e80631204007805b0062032406e41058a921a5a064c3631a9e2444114405b84ae0a141cd4031820a045422c825707360dbc1ab81371016003c24080dd00b623fc209821103f6097435a8469089600c481640618212041c029405b8902003c12b810506ae045406e845907760f044058061015e016c76e8ac71c42214c0828357022a4adc1dd40af8c32216472780d880c3202c42d80eb158a2b245448e7919fa220c1988339061e244c665927900c20f1202dc481096e003c13c8257020a04dc1ab839b022a037422c836f07820f5408f880b043208e44b489c7019205dc0bc86470ca2194c14382270efe29bc53c8d511a02277454f888906a20bac02d80af073105e64c8899b194e39e4563877f111208bc1a84177823e08e41ea84b711723f2417c8c7d020e061416d8b0f02df0cc423c840b111a1cfa064c481020a045422c83bb04ae0e6c1b783c107aa0d5c09b880b001e188c30f833103f6244c108825d0d361ad4234839d089640b47e482f918fa03240c28177045e05ba08ac00f020a120408a86bf065207ec0bc883e822b0f041cd810506ae04dc4058257001e12041e88413050204541e294391dc23f240d4804b1016191c1ce86b9004619dc037850b06ba0c1c7bc82a914de094c66f8eec83530dbc5048999132240b454f8ac514de2a344418e0318f21dfc5bf87f3154e0c4c1138260822b12040078257020a0d5c06e841307820e6c09b8c7d00c204541ce81a906620dbc324870905771d844299020835307d420981a9026e11e4323832c8503041408e426f83ea06a20bcc9130422210c2f08178835305d470b81a901ae126c05b425d922605e426b85e100dd03fe45980fe806741f447980330d5508461ae830924f10416137877304ae003c24083d104221cbc1e0839b06de0f5c1b48105077609f404f839d01ba209c69383c503ea11e41d88df70c8e2a440148ac7158a07bc07a81070dfa28fc6c98f1d08fa3802082c105104e0372082c21104de095c1cd83d709020f441e2943901ba0f0431183690e5e104c4058d2703ea041447a8ac91cf2483a082c83b1016125412e86ab06722214019810484230cc41088480845311c4114426f9062037212ec483092a139422d86aa84b3139c12ac4e909fd066e22984fe82f3244c3af414b82ea02da05dc04b0a4e052c05d412f87821ef4426836907ee104c19884790086399473f8f17158e096412e828112f23884097851f09a102062998e070fa609f406e90a707ee287c0618a5318ce1e544058d270442396c04083c507820e6c23c8769109a104ca718ac7158a275c5258a890fe2164400e8fe1072e150445e869082870f2447340ff803a53b2040c27d01ba287c3e9853318ce4404529880b0cee429c1e283c107360da41988769109a0f841eb83d304ae2acc20986ab1cca2b1454487f10b22007405b83710d361ac41ea83c5003e0f041b4833108f22134327807b0ed203fa00fc80b0002066c29180dd003e0e746d788eb08be02046d783d328720f141e090a707761eec722854d196e2ab4564848b29c646dc3558705258a119c27f84f509b613b40bd843302fa14540084081901600040cd852301ba007c1ce83c511d611046d7845f07a650e41e083db06921ef440583d5214e0eec1ac8e450a9a2e845428cb7155a0da449e8ac90922124c15d84cb01b208640ef82ca80f31a6c02a401f901600040a1819b0a4603741e283c1003e203c1d68daf08be01e424b86ab1b5e0f4c04088ea80f3202c00081430336148c06e83c50782191c00f8daf08be0f4c437884d0ed2196404f880f075a) (ReplayFast.packedGroup 6 0x1e401c40a784ae0da416e86aa812f130c262808783b2077a027c04f0cf101ee05b908709e9015e473807b11d50056166842b01360052027c223041619da026c04d18262b6c60a404d8e2e25dc27e944115b6300a023c4f304a900e602783d3008e00e48ec804d0882118c89c809711c2029c89c805706d2118c355847508e6110404384d30661015e0738056814f4764077951301e60a3407386b5014e19fa079c3c107760da40f584530446089a077c6ab09160cc46b48acd127a35ec1b4828d01ce19f4053d003264101360238039009a03bc475801321f620bc41680e907520e941f6824b00324a8a026c82111d500e602694b1009a011c1e9836901f200e4239847509a60f4c023804d06d203e401c809706ae118c35583bb07a650e47378ac71c42097204bd13908c620ec29a805b812e19f201cc3c1078a00e41ab80a70d6203cc02d86ab09160adc1ed82372915029e7e4835728720f0400f83c508b2016c355848b1cde056415b8ac7014e0f6a02dc35728720f141e0820100b60f6c6da82b7011b2a7c2418a89267647da02dc3ed050a522c11b83a500b64f040468017050100e6a1c83c1003e398c85383db07761f1c7078aa1135e489c1108039259903e696a804d808e01340738997061644e402b80d587760d5c06a8330814f29cc72b948a809b01341b4833107a6013c05384630d5611041e094391af627fc680870f11f1029e0a1804d86d20cc41e9804f009a110423186ab010f122c8588d7a809b013404383570aba21dc19883d306d207941e2804707aa23ac41c8d4f106e061407483a9074a0fb41ed824b21360064103847907ee03e435591db0506226405340f989fa2b1c5648acb1496262453591030e7e05b414984cd1d91029e254843d23ee05d424185050a0232a410e404d878a0cc41e9836903ca013c026844108c61aac2458582809b0edc09088ea808f011ca58804d008e029c35880f301f211cc23a84d281f3004c07483a9074a08dc1ee40a786d201348ec8047086a029c12b83bb01e203a4009846322721a9c0808a6d08a6088a078c3bb0d4e040453686790cfa1d1480184fe808f011c02680ef87924762023c04d0fce0f4c0279513104210d407780e70662095c7ad952111d60cec3558057088211e474681a3158e2b145658acd020e278c52589f114d624f41de8ee7084a1314261820d03c60b840238ce481df10d40269513066220841e9804f06d2095c7ad952111d60cec35584411af628044ff89f11a02109c91c815708a602da026c3c5014e0d5c12b83d3009e123c07783c1287246541aa8ac7158a2b344f18a4b1512332c02694b1056a164412b848f06d2370c08088bd06760dec1bc83c308c610f418b815701e21c1438b84fe81e304041ea8699064e07640df404d81de50e4053835707820f1412b83d3091e46545628a89159a24f41aa8591003e3f2402783c911ce0cc424783d50882118c26282330d56078c02680f081df4b541e9825706620ed41b480a725ae03bc41c8d4f11c2519c0738db30cfa46e400c829904960daa077c3d304ae0cc41da836901ce029c1ab952100ae056a053c0a721f6209c153823f08c644e409c825b04e9029e1e280870782095c1e9848f232a2b1c56689e3127a029ca5883691b86130419d40a787a6013c19884c107921aac4738441227235ec1288368810f20c4a9082a711d601ac03683a11f3101ee6a783c880af14bc02b404f809e01e621092d508bd013e07783d3033e0f4407c80f5009e0a344cb8305227201e492183cf090652c401181cd06620eec327872880f3013c07380ef132e0a3423a9139057e047c1e9819f01f203d41d6838304f2519c11b83e70cfa27ac2948971014e030408581ab03060732027c3d301de0f441b483e507b60a14027913900de03a41d2404f87a20da402783a50552118c03d404f80d60f4407783d306d20f941ed8285009e0e8c11b827500f2134c475806b1a9e050a03cc0ef07a60da41f283db00260f140cf835707a20eec3db88eb1a9e021c47383c900f20a02043c36900f70724355404f86d2118c355807b009e14bc0e4407b88c61aac03580ef07a60da41f2819f06ae03e43b0812707aa0e0c4058ea30bba31f41e0811d04460f1442681c9091605641aa855d0c9e1c5c0a481f300f60552027c4630d5604e4220806b07a203bc1e9836907ca0f6c0cf80f9050a049409381c90916134c19884791ad22b2c5668a6b127a1cfc26386150672179447183c90fb2013c455826d04d6182c04385ad10e907261e9848b077603bc1e9819f01f2049c10d81cc833f0c2c1b483e507b650641228e6301d23e5c89c40f987a603bc12080f907b60f941b480e7132e1ae40e440f984820d5c1e980ef07a20a14a3382a901d2134c03783f7033e0aac1e4883701f223ac7ad845303950aae4738cbf08c6088a154c3a50cfa14bc89c428588e65442120c3d307a207340cf840b296211520cfc9fd14da120c24586ab08c610e41d2819f002600220e6c35707a60f440e680e901ce0da41f283db04824b541e082810d56088c245859106aa0f14009845322710a06074846329f23d6c473805b00de1774294930909fd090607383b7085e400c11180b729f213dc7ad41cd87760d5c1e883a50cf219f489c90030bc602dc27f88e3039a1d141dc83311002)))) (q (q (q (ReplayFast.packedGroup 6 0x11e42f835e808b00e41cd807b158e0f1401b864f13360dd41e98b87159a24f45628a8914e6007c1ea84170aba196400487f30fe21674126823d1372284466b80c70f0a0e241c284c2806f2b3449e8acb14d6003423c833100720e6c1e983d50cb2008c1b483f707c2079401b84831ed60114023407b801a028a02bc52f0c6e081404b867c808f113402340238d72008c33c92c501ca015a01bc04d007201ec96284670a5e008c33e910124c200da03dc05700f305d421c404d85be0f2441088eb00924b12023c73b220605f200ac015009a00e409b83d307360d5c3558371091601c200ac047009a00540068039026e04ac41088eb01e611dc75882fb060a048433e8677076e05140a38c97111e0acc036c0630d55013600a800d081600e409b8047104223ac22092c500920f4c1dd839b06ae0cc423c864f009a030c33e850b25661ca40e7876104560c6c0b48a49092612441078091071a3e6a026c64f001a11e4198803907360eec1e9840b009a0eb495987290ec208ac18d81691492124c248820f012235542018e14809b0f4c08882571e0a274a024c453016e00c6018817b2165011e00680d4802b011c22c800d0792102c00a88e711c6202c63e818501e6069c0d0867d200601241ea83d307760f043558331091613f4311821d15922b2c2f68e7914d61bd42a74015801a0052023c00d07920b7c00ac45907760f041ab83c5066211e40bc400d801a106400680172a0e005200bc90f0d62041200ac039026e003495e951307a60e6c1ab86ab1f920dc4221848b008e481433e9003257a00e405b865f231e068441c8476801b003400b86b10072429c33c8677026e149400a86ab081a0f4c1cd835706e2110c245804701ca036c02583f909a609ac558947c808f0e6c061836922020f842d289d31a0225dc10b88f6802b1ac433b85250a5e19e485392c511d6011c05280e501b603c4108809b002a0c1c181863109d213fc3ab8209027e04f42c684fb06a5011e33b852f014e4404078401780720e6c1e9800d002e1aac1b884430916011c03686b5209e4bbc0b5867701b60394203878d25ea087c15a82cf084a013c83d804c80db0f041dd836903d61aac245839b08860f041dd806d158e2b144f8841502ae13d438287bb10a639b2036c3c110a61112023c3d30d56122c01c839b08860dc409b80470d6a4bbc33b80e52006088c4bb9205158a3f244f88c7d0109011e1ab8039026e0f4c355848b0736110c1b883c1077611541b483e1008e193c10e8977240a122406282f50a8a2b343b38053127a2832023c03900f2011c03d401787820eec00b810b08aa1e1c077401787820eec09b8357002e1ad4977867701ca142c4f7885322fe1534405801f0a3223ac96181012589005e1e083bb08aa1e1c073806d11d63b8400b410b8d6a1d42077d2c101ce43ec47580ef01f305d4693409b91d626b425440798072026c079847718fa0bec47181210cfa4c2403c40f3834e068433e9003016d026e473809b2006062c079409b844617ec27f409791d6119c96291010cea2ae44a28d250b52004425581d480db0b7c07380f90025011e01c8a610e8a042c0774017802e01b42f1867d220249847e5401780de0bf421e84a9013644049518017008d003604b86b5001a047c487863b0ebe07dc6a7918e823f003404b827d024a0d5c01c839b07a6003404b86b525de029406180e50d56004c269844305f604447a4811f13a5049601c839b04ae0dbc1e0843507a6003404b86b5078a50e48ca8ac713c629ec7f983c5003e05648ca8ac706ae3f244cd868d0d163a02052c023014a4b1a006c0970832003208fcd011096235a006c03907360f4c04b8435001e1ad412b800d023e1aac1dd8125007243ec7638827209e110c1b786b5001e4bbc0b582030186036c3d982cf1006212c46b8ac713ae38841ca88b31b3d04961cd86ab08860dbc09b86b525de19dc0619003072a088c93889d2823f095c1e986b50072003c3a882df0d6a16e41cd836f07aa047c32c813706ae0a540098c7d08824b1408089770e2e48145638acd0bae1d944eb893d020e06cc1ca818f098900361b783c1078a007ca1c919502b207fc5638ac5159a275c544893d235a049402786ab0886281400683211f0104961e083c5232a2b1c4f183bf28722b1400f81590ede1d441e09195159239e456389e314e60eec22c8357015e0b2413480608243400c403410188a6089c8f880da812f025c3588101121e041631d905511161d7a080c0970072003c1e98257086a0f041cd836f06d21ac46e189e113c635545639195078a429c33c81370186029c0f3839481e34b1410890ef11d5029e8808069034e1194930825e80d3004c70b806904bd01ee33b8679220201ea04bc039012e243c95e845507a6095c1b4839b014e04043ad8176812f10d401c839b04ae0dbc1e0836907760f4c22a8b5f020227844f289e713c629b46aa89f118d6270c5018ac7020a46541e2809721f6209c22080e70d5610945688e6e812f00e41cd825706de0f041dd83d307aa003c09b845906ae03c422084c5072a025c09485170add03c61ab80390736095c1e9801311ce03e407886ab0186110c088410b89fe44040c040f9829605d480180f3a61213d2077c4f500f64c22073d2c5045232fc8998fcf016d01e688084f48073) (ReplayFast.packedGroup 6 0x1574397809f005d01161ce8647081e0112017c3d51c421d84a9880710a3e278c2288eed14e60cf43238b7b009a42842498375050e26941338349005d021638b8ac71496275c51f839d013e103c1b48ad7037a033c85e80fb15de0092038c491068245e4441881900e101ee1cd800d073a191c1ab83c107a60f54002801708be027c08e876100f60f441f0841b08060da41ed86bf0096054c04285e70e3e54c42a9849700222a0c26789c30861021622f8017000a46dc1e8841b023a003404f808514fa35bc776854104a6142423d84ff029613a463e93e4810b3acc8db87e70976013203dc3d50fce01ea038c51d00e101ee3b08eb3236e191c47984bb01b2086411a804d14fa2a7c6b7851f0d06008c4cc8a3b13a6425c03d404d8472282c11a87610c8e35445bd8a09015a008c289898f0efa17242d1402d80fe00341ce864706ae0f041e983d5082e001422f809f0706118c016804d0e2e2b1c5628ac9159a29cc5258e2113ea39e449e811d0ec23bb428f82bb00b2083c04283d1075e0e8c1c08221016602d43c18ad70cc21b72042ceed0e2e191c15d820f0ec254c428f8d6f07060f543f38097011a124c56f83690146021412b40a387aa1834aa483da812f12441a093cf22f214741b0408d864e08e405a8a0b036901fe42983c080ab114c2f2404da36e00b2017c8870a3a064a016c4631eb6004c417817500aa3f7c4fb84e900210016002845f001a027c7e4811d28720f541e9801f078a0f041ce83570d56122c73782b702922b1c5648e2121420284086837706fa0dfc2574005805a00343978017003e157422f809f1f9204741ea83d3078a0f041ce943906ae0e6c0cc80430c8e00145638ac5159229cc0178e790ef228dc77d4005878a191c1e094390352010c1ea91b71d6612ec11c807f046a282c4d4802f14fa04340488005170e2a2a017cd5114123de42898022805b117c00683d3003e0f141e0943906ae00bc1ed802d1eb500be15b808d005d00b6770811d013e025cade802d0442336c5378d0129c646dc026402d88c600b204bc463060e025c14f402d805a025e1d184050029005e22f800d002e0f4c04b83c110a60eec3dd8827073a0f5404f86470d3e1e1c2a6805111d6484c355844105ea39ac1ac848b088a1c8413c8ed5158e2b146ee8a4b1c4227c405c876b0d2a1ebc21280bf062e024204bc357001a0e74224845907820eec1e98017013e191c34f80a3090610d424586ab012e0e6c4298761256e29f46a88d07141254dc66e40a3801a0e741dd869f0c8e0d5c22483c107aa117c397809f10a6070c95b919114fa206440b8d071c160b8c337409b88a6548204bc46302ba02162be801280f7138c29e40798fce31f464c843902ae05c497b86e280e30644443405b8c92146c87a405798fa032202ac4ff08a6126c962806f05ce05d470b4051904e096447580f708a64b1200bc3c5002e0f0422f83bb109e0f4c3558e6f158e38845b3404d8e0a13fa00bc3c107761eec1e083bb001a0e7434f845f078a191c17a801f009a0e6c04f8017001e014200bc3c1077600341ce869f08be0f1432382f5109e01341cd83d3002e027c1d687691c8a15340dd4051909e0f4c21a825711ea0dbc5638ac515921dbc4f181ef1cf229ec8b98060809f349c4708078809b005c22f800d07760f043dd83bb073a1a7c1e280550a9a00e43d58aac808b48a41b4403981f23d6a00bc00d08b2117c04f83d306ae007c1e283bb1f920f041ce844b16c650e405786470d3e3e1c1e38a771aa2330439081971a2a2a7c29e40158a8e03b4855400d802a003422f95130841005600a800d08be108420c8016802b003422f84212a0e0034210845f07763f24004918f007204dc1cd92bd0d560dc41ab87b7001a23fc6a78a4f01e6239a006c015001a01140268827206e4c9c1e4404d802a011401c839b07a6007c1e280090ed201343558371091628147378159065e2b1c4cd8591143e1b64111404d802a011400692c1079a0f22022c03907a601340068015008a40dc1e4882721f63b1c02d852d0d56122c1cd8443104e0eec198840b0a9a0bfc6b4872910460da456288b501ea27c403184150f9a0b4c0ab8eb901ca0302026c00d066201140268709002a40dc1e48827077600e4205854d256608745258483158e46dc47591111e8a212c96284671f3209243e68f4a808b00e41cd83d3003e0f1402286ab06e2122c0048e6f0ed20564502832f158e266c0ab85910db202da022c3bb001a005496083c9106200241e28769003e0cc423c8e6506022b1c562864f1c422a246cf856d0fe21ecc1ed859100a23ae41a6403784425242011c3730541005601c839b07a6008c355844309160dc4006833106ae005409b847900c613f426c8ac7158a0da44eb89f1082a055c03886b900720e6c1e986ab0886013c05b84f50cf2139c39594c70186071c1b3811080470034198835700720e6c1e983d5002a04dc23c803705be01341e485010c9e20840228ac7158a2b345258b87127a1d84011813306d20fdc38c8f6b1e72124405640478ec209ca022c00d05be0f24410803911ee4444241843511d63d149628467053a015c12f4037801a11e41ab803907360f4c20b8015026e007c1e28fc900f62b1c56289f5151200dc3278b8713360dd402284910926011c2ce859b00a5)) (q (ReplayFast.packedGroup 6 0x7c2015c9f50cda06245bb4017800a0f2400b903706ae1d8408e807f001a0e741e0800506620f4c1ea80170792108404f83b108f2191c74491d90aa20e6c8e381d114e628fc19e87c50382008c15d4025904e200c4008acf27de43ca00bc00507921084006809f07a60f041ce8025078a1da400f833101323994726864725822b141dd86ab0676005c0c34025800a00341e98421023a0d5c1e28769003e0f04198809f08f2399473f84a31e2e3e1c5628acb041a0d1c535839d0662027c1d884790c8e2a448e08a090166009200cc46311c900160029513001a0e741e98005013e002401580190d561c5c016402b801a0e741e9809f00560ac2016c649078a1da4245801f07aa07748e588fd0df60df41bf8ac515120782015c3c50012007c96a839b06e21da424590a10c8e27cc54591cb1b9e1fc438281570b2212b200cd2bd0009005e1e2801f10a612e41ed818d1c1e2a7c54e8a891a020ccc47a8445056a120c8fb86aa800b001400b845f001a027c00c802b07a200b4017882707a60f041ce86ab0916214c47a8ac715922b344eb8e79127a00dc206839b0fa6032c75c94910f220da412185270d7e012c04a950301ae054201bc82707a22dcc25c87b307b60f941a48369110e0a9430a806b0a62004c8798cc50bca11041d085ad098e540c0eb8946805f117c00683d307820e7400f83c528721aac3238e6f158a2b2473c802f07361da4904402f89720f6c1f28e0f06d21ecc14882a500d60252016c02b000a005c0168827009e3d6c1ed8403073500b620b802b07a2006400280170aba117c397800d013e0f541e983c1073a007c1e294390c8e21bc016839b07c2100c1b483db0d7e012c3e98119258a00bc7918717158a2b2481189f5151239e41b981651f020ccc3e5859d00f500be01788eb158a349c544817513f20cca016c01f08c601341d183db03fa022401c402b8032001400b845f001a027c1e983c1073a191c01686ab091601444298e6f158e2b145648acd13ae39e449e803700560e6c2218371036e3a749048a05235a0584070402b90a61f9c355848b07aa1dcc5b984b90f660f6c1a4808922f214748d5802a806f209c35588eb0082110489c839b006e1032028c3d30d56122c006839d0c8e0f041ea845f013e007c1e29439232a2b1c5628ac9159a2a2473c893d0ed20ccc16a8fdd21420f6c1cd841d1f12398c26184c5081e0da489c822b0b82021a016c00d073a191c1e083d307aa00640028773002e157422f872f013e01c43f3882700a2013c7ad871707b606341cd802d10a63c8c1a48089158e2b141ef89d71c4227d42e7851f00aa18942f385e910e61b8c0ab894480e3105c006839d0c8e0f041e983d50032001400b855d08be1cbc04f801f078a50e443780710e2e46dc0449023158a2b241ed89f5151239e402681651f020ccc3e5839b0b3a084c03dc375047a0ab451989bd0c4a335c4424071878a00341e983c128721da400f839d0ee6027c0178ac7158a2b245668a3f21422a2473c893d1f020ccc16a82b507b61f4c026839b00e21a6c207804b02324b1447580f9087901c632383d50aba1cbc1158cd5217a382c33783690b8e030c068838b0d7e03f41fd81d7068e132a02aca35146e283c0118b8b1035013e41387d31de2446201bce9d0fa600da026c4631cc500be96091e30906013c7ad88eb08ca4b1431a85310bca13b426d81628033001400b8019001e0cac7c482608033001400b845f0e5e003404f83d307820e7421a825700321aac19d802f078a01344bb8717240a2b1c566915f13ae278c49e83691bd6041c02a839b088606dc8d680e11d3901563558f8908760f6a026c005104e00341ce83d3002e117c04f88eb0882010489c839b081a3d9c3e9836929222a8c35f804b027206940d0814d09ea03d43ad40418c6a14c402a402f8c8e0f548ca802f158e2b14566839b13c6364c0f7893d1bd65554084810706d208f47c4899303d20f6a00cc00d073a191c12b843507820f4c1ea800508be027c20b8019104e01447ad89770e2e0e6c5638acd0bae02c4139876d0ed60dbc4eb893d020e1bec37c91ad0179006620b8257086a00341ce83c107a60f54002801708be1cbc04f801f078a50e48ca8ac7158a2b344f18a4b13ea2a2449e802f0736006438b8165067e0da47c483db069245e426184c906c20b943f987f51176166c86181af0ae100be8ca8647158e0dbc3b4899a805b209c40185210a62446200cc46300723d6c21c8fdf215620ec6a0831d003216ec2564005802e157422f872f001a027c00283d507a60f041ce83570d56191c03f8445158e2b145648e211cf200b4017847f07b60d24443851d0ec2147c80d9531141218941bf808e805f0eb41e08445159239e45638e2114e62b141ab83d50aba09e408e87611dda147c02c953114123f741be837f047a0ab44ce8a33135208c41338cdb0682418a016c357001a027c19d8fd2800b001400b855d08be1cbc006809f07aa0f4c1e0839d06ae191c03f802d073601ec5638ac515922b3453989e31c4239e449e811d0ec235bc776851f2a621504129845104ae0134038802f16f6428404283750d7e0a1c4d28267069208b4020404d87360d5c1e9800d013e0f441f0840306d20f6c02585091562142c23d877d1016201a017c3d307360f04006839d0fce) (ReplayFast.packedGroup 6 0x11bc238845300ae4f9498283b901c5006e000804d21f6345c29a84530035014600080511565016e000812d21e50156000846d07660d0c26a843900a305d46938408809f00042368a8f11d50136413800114a601f2025c00108da03a400940498002127c8c240118002127c5598f45230a0b5c04e817b02ea004463e806f100218440cd4047956644040008ab3093e117478380130cfa01f42928170808331f4204403f80021174137402b8de63cfc0758983005500ee32486f30bed00e68ca884f0906017c665403780021174783800118f63d14076829a806308b484485cb1ddd00b6000845d11d6004c0a584e70ffa09dc8c2402580020fcc3188635094a07e200bcb0f000100360838ad68017380c8ca8705090613fc97595bc8013019400040079b5e0002002c00112261a1458788e31b5e239c18495bd1a2e088c65a4003852e1fca000c00d000a108400b80010006001c1e983b106620e743798709013e00941ab800b0e121e6400486aa801719244108ac7158a28fc4fa86690db6142c2c887910f9a006a004c82111e623dc42584830012002a012c64907360cc41ea8877005a00943558fb30f3100963798709082e00c45628acb006e0092018c4170de619243848641063e23dc0128a0114ca085439d8737069e12fc0d8805d00b628ec2fb84bd055d00966838b57004900b63798709096a28ec5208d071a02329c532831f042a1cec82e81230ec21edc1178cdc804b341c32486690a262dec039802a80170c944be4009822e3d2c3e68024800f001400683b1000200248ec8003001a0e74324800506621bcc38483d3002e001c3558b730f3236ec56285911a3500261ab8003001a0e74324800506621bcc38483d3070600043f3809f000e1aac3cc85ed158e2b1456581bd147e27d4535866d0cd21f145bb86db035a144c05585e90b42034c4b78a2c800f000c006839d0c92001419886f30e12001c210809f08c617dc51d8a630cda06b4061857b06d1001e0018005084200340048773000e0f541e98331073a095c1cd87090de648e41b78166800f00040048003002e0014006809f0706367413083d306620e7421a825707b61c2437992390c922b1c5628acb13c627d453586db035a16448ae90b3087606ac1d880068013000c0028421001a027c005800906620e741ab82570e121924191400b8842027c1e98331073a0d5c12b839b0e121924023400980060014006809f07060f4c198839d086a095c35587090de6192491c8463158e2b145658a3f13ea29ac36e81ad02ae34d47ef84b303560ec4336800701860f441d24007958e278c51f8ac50c9206f4336802b01522bea001c001002e0014210800d013e000c0058009000e01b400488210f9a3ae490994910f22045c990852705a6139c0b988eb09ea162401d872a80170004001801710420014210800d013e00b4003839b001e0f4c12b86ab088601dc3e68eb9242652443c881170442149c1698e9d02e6274c27a8d0102fd001e41091d916e6026c6dd40038002005c0028421001a027c1e9839d06ae000c00486ab0916001c1cd83710016428c47b400b800a11e2003c0170002000c00486ab075a0d5c1e98877000a1084006876108f2002c2e0848b11ee2b2c5358ac7073a0cc41ea809f0762428432388290e5208ac1bf837d0aa2001c51c862702621cfc0f288f7158e292c1ce833107aa027c1d890a10c8e20a4349837f06fa0a8a005c01700ce0002001c357001a0e741e980010fce0014210809f086a095c001839b001e0dbc005802d0d56110c47b8335158e2b1456689d713e224f43b08e43212e46b47738027257100b600b8001104201240009477002d002e12b800307360dbc007843506ae00341ce800506620f4c1ea8001002e21dc210809f0e0a1c4c38a8761005a1aac1278443001627cc5018ac7084a130c737831905c20c54131402d904200c427a400384ae10d400b80011042001421080030d56019c22988eb088200b447b8115158900b6382819a8017278c4cd83650ff500264108031009225149628439087a12ac168801100de139c0a5400390423d6a000c005001a0ec41e28005001a00041ce833107a60f54210809f00061c24379864900160e6c004828f005a408c5628acb008200de535861280170e7432483310de61c241e2809f00121da4147802d2046002c56286ab02ae2a2423189f90fe5000e002800d00020f4c21080370d56122c1e2839d013e00243b48b5b158e2b145658a8914d61fcc16182bd007211e451f848b073a0cc404f899b06fe000c37e803e806f0f14002800d00020e7419883d5006e1dcc210809f00960e6c004876908f202647328647158e2b14180822b147e292c54486910fe2154466a80231d8a289c37e859e809700dc00b88311eb501064fa86490db600ac2ce8023130900ae3248d07005500de002800d07620014198800d073a00dc1ab801700020f4c43b8421013e1bcc3248709078a0f54004828f20462aec0058ac7158a2b2c0de80b5147e2a2453587c50cd21f2c19986130e6e144c14982130572014a01bc005001a0e74198869d078a00140068421073a027c01b8039917a026201bc00906ae3f241e28005001a00041ce8421013e00be19883d508f202645348e65045602cc5638ac5147e292c54487c505120ccc3f885510426))) (q (q (ReplayFast.packedGroup 6 0xe74379809319fe055c2008b77006e27d42418ffe801f3f241e2801f06ae0e74198800307b6001c12b83d5013e003403683c108fe104ca1c800f002a0cec3558495051641f41aa861b0c422b1c56280131b26009c11281f0802b000c23f809f000211b400882211f820e8c1d480ed1a6a135471e801500310046009877f112a00e2007c06d07820e74198800307b6027c000800d08da1bcc3848e031e2e3e1c56283450a362a2491e81d2801b0044198800307b6001c12b8001001a003c03a8827026a006c1e084130f661c2401086ab081a3ddc4598ac71c421592007c00d0662000c1ed800704ae0f1403683c1082650e41388032801b004432c839b000e095c1b7800307b6003c00084b7026e0d5c00b80751fc60f0423f8413081a1174016864f03720094010880b18fa20bc006869b07ee102c12f806901ca07d4783932b027500363b2876708f20cc41ea80290aba1d943b3802b01d6284c17c800d1492292c6a88a67006100ae5638acb14e6292c535800d022600c2014c64f08f20cc41ea83bb0c460bd40308ad714da05bc525819d093a0b6c5339112804b000422e89330cb5005e1cd800307b60d5c1168331003e0f147e4806d078211fc00b4011804a1dcc1ce839b000e095c1b7833107aa000401480750782104c23c80110de6059c7914029813e000c01486ab00c601b42094029878a00941ce809f0736001c12b836f003a104c04c401d80022444418801c804b0d5c1ce809f07360cc400183db000e095c1ea8001004a01d42098479081a06541b48029007e0102014c64706de01ba012c39d0736001c12b8003001e01b41e28fc9003e0f6c1ab822d06de0cc41ea83c108fe104ca1c81b911d23a0c009854b1e7e23cc326864b14f22a7c389805313ba36e458580d105ed008e07f8ac4803b3ca4000400780da008c1e2801f003a104c003800109c2091caba80c307d611b400183db078223ac23c883b031a39fc0f68f1704fe04ba011c01d000e4abc000401d803a0f1400f943908260cc400183c11bee2b14544823b081a012415a8332803b104c003800307b60f04000882708f200443278023081a1aac459809f003a04d402d87b3159e214c791880320d22b1c56288731c4227d4186901b0a3e54c4371816102be014a011c007104e008601080008023000c016801b00cd001e1ab800308fe0cc41e08001000e13841108011003e0f147e480179bee004e5638ac514e62a243bf801d154d0046003800300021384110957508260d5c23f83c110a6000423683310e1e23cc5638a730096027c85b400787360d5c198800307b60f0400393590789001e09b835700e2104c001840d06620f04008800108ba127c7838f45019a0e7414e8046800701b40018007013e0e743238013078a50e400b80011b5e1da412b8479082607ec8118f0306de0e6a00bc001000624741cd801328720f1400f8007073a1dcc3b480170e2e008c48992c10d560dc406f40238e2e1da41e083310826076c40486f30051005e0008003123a0e6c0099439000e0e74323809f1b5e11e420980511fee1aaa009c003000243fc20984790662209c003839d0026095c0158b53067e4a8407a836907761f4c75c80bb0f21004e001800121fe104c00383b108f20cc41ce8773078224741cd80130de63c8c3c380288027000487f8056800f000c0268065078a0eec1e08b672522001c198400386b60d5c1e0800110a6005c00983c50006007409b8aa709c2022c5458a8d046e38845648275256e37dc1dd86b10661000e00983c5003e005c32c800106b60eb41ab8761023a09e4011864f0e2e009448986850d56000c004839a80070f1400f83c110a60dc47ee905f0006472c53e855305860b0424c803c804b1c5c1e2801f0782214c1ab8761023a0f54198841303b6416473f84a305d23e1c0218f17158a2b24106831705c215444fa8a891cf2040a011c659078200141988479082641646fb8f8700862b14661806a8027005c1e08853023a0d5c1ea8279000212dc0388fe3161e23fc1988479002623cc5638ac914e6388473c92490046202c4168c7d0142022c0c281370ec20164132877c804700044758d1708a6066c29785e50c064f92009c001002e2c3c1988fe311fe0d5c08e80710aba0f04429835b07e61d843278f23154a14645638ac51592094c2a9855114e627d473c900f0046282400981368047193c0008b0f08f20fcc011839b002711b47d08012804719641ea800106e2046c01186ab0442289c22e849f2a8a01e447540178782214c1ab8761013e0e743238017003e0f14017839d06ae0f044298017003e46441dd83c50c8e027c000835b075a1d8408e82791226009434286ab0012043c1cd8371241255bc0018a4914fa154c16182c1008a00f6048810c802f0e74323809f0782214c1ab8761023a0f540008071002e0cc423c83b108260334744802d0aa21aac7fb88f305760e6c5638ac915960dfc1be803d14e628fc7108e7914d609341b487c52492016437881c0805f0cc41d88413019a00ba038c3c1029e0002037c0010de61d844cd8fd914ae2b1c355845d218100ae1d8839d013e11e419883c11492292c56389a70d5600ac016406d9aa60002035ca89154d019e04f840c80cb01340404047808e000202ec0010802323c41d840880af000441390fb1a2e) (ReplayFast.packedGroup 3 0x8845628d971512135402f87f280270f147e48357003e0cc400183db0e1201b41e0847f0826380c78b8ac70026388413d84a0801f0004006846d001e43ec00183db000e095c1e280150d5601b41e0841304e241f200ac3c5001e0e74198800d0766007447f83c1002a055c00b805d00a9005e379870916ee477c7014015800211b469a81fd09aa365a007c00307b6001c12b809f00020d5c0078075078211fc209801506761aac00b88530389005e0008075000611fc1e083db04ae22e44298eb520e10056007802d001a0004007807508da104c1ce8331013e1bcc324803b14760054061866d006a4cfa00ac0010e12)) (q (ReplayFast.packedGroup 2 0x332c15a864700060f6c7418a6f0cb641cc12b80490d55001e23c800d001e00040058d5308260504003804f00060bba005c00d001e013c006800f000211b40038003002601b48ba83c108fe36044758257003e0f141ab8fc9109e4dd41b480150022008c0054015878a000c1ed80830d55004642780110016) (q (ReplayFast.packedGroup 1 0x1a141ed839b06ae0fd4355837100da0f0486c8004801700040038b0f00da0d5c1ce839b000611fc09b8fc90782000c1ed83c51d0629bc543801f2872) (ReplayFast.packedGroup 0 0x6e8001000e36bc00380090002001c48980030016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h51 h60 h61 h62 h63 h110 h122 h123
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2747 u113 113) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z789,Z3615,Z789,Z789⟩,⟨Z1413,Z4085,Z1413,Z1413⟩,(R u71 Z1991 71)⟩,⟨⟨(R u71 Z301 71),Z2880,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z957,Z3789,Z957,Z957⟩,Z1533,(R u43 Z2174 43)⟩,⟨⟨(R u43 Z484 43),(R u63 Z3272 63),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1661,(R Z2353 u62 62)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1237,Z4005,Z1237,Z1237⟩,Z1844,Z2564⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2781,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z845,Z3658,Z845,Z845⟩,⟨Z1440,Z4106,Z1440,Z1440⟩,Z2025⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z992,Z3828,Z992,Z992⟩,Z1562,(R u43 Z2227 43)⟩,⟨⟨Z528,(R Z3315 u127 127),Z528,Z528⟩,⟨Z1132,Z3947,Z1132,Z1132⟩,Z1718,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u70 Z667 70),Z3495,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,(R Z1875 u5 5),(R u51 Z2606 51)⟩⟩,⟨⟨⟨Z141,Z2801,Z141,Z141⟩,⟨Z882,Z3712,Z882,Z882⟩,⟨Z1481,(R Z4137 u60 60),Z1481,Z1481⟩,Z2061⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2954 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1019,Z3880,Z1019,Z1019⟩,Z1608,Z2268⟩,⟨⟨Z566,Z3351,Z566,Z566⟩,⟨Z1172,Z3965,Z1172,Z1172⟩,Z1746,Z2461⟩,⟨⟨(R u71 Z714 71),Z3531,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1346 u59 59),Z4044,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1905,Z2659⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u51 Z2819 51),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u51 Z911 51),Z3756,(R u51 Z911 51),(R u51 Z911 51)⟩,⟨Z1513,(R (R Z4165 u60 60) u62 62),Z1513,Z1513⟩,Z2128⟩,⟨⟨Z457,Z3199,Z457,Z457⟩,⟨(R u6 Z1060 6),Z3907,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,(R Z2301 u61 61)⟩,⟨⟨Z599,Z3403,Z599,Z599⟩,⟨Z1204,Z3985,Z1204,Z1204⟩,Z1803,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z752,Z3574,Z752,Z752⟩,⟨Z1387,Z4064,Z1387,Z1387⟩,(R u70 Z1947 70),(R Z2696 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2752 u113 113) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),Z3620,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1417,Z4090,Z1417,Z1417⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z309 71),Z2885,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z966,Z3803,Z966,Z966⟩,Z1537,(R u43 Z2181 43)⟩,⟨⟨(R u43 Z493 43),Z3301,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u70 Z1103 70),Z3931,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2385 63)⟩,⟨⟨(R u6 Z638 6),Z3454,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,(R Z4009 u60 60),Z1274,Z1274⟩,Z1848,Z2579⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2785,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z3666,Z856,Z856⟩,⟨(R Z1452 u61 61),(R Z4111 u62 62),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2035⟩,⟨⟨(R u1 Z370 1),Z2907,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z3832,Z998,Z998⟩,Z1571,Z2234⟩,⟨⟨Z538,Z3320,Z538,Z538⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R Z682 u110 110),Z3505,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4029 u60 60),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1881,(R (R u51 Z2616 51) u59 59)⟩⟩,⟨⟨⟨Z164,Z2805,Z164,Z164⟩,⟨Z892,Z3718,Z892,Z892⟩,⟨Z1486,Z4143,Z1486,Z1486⟩,(R u57 Z2070 57)⟩,⟨⟨Z431,(R (R u123 (R (R Z3050 u107 107) u115 115) 123) u127 127),Z431,Z431⟩,⟨Z1032,Z3884,Z1032,Z1032⟩,Z1612,(R Z2273 u107 107)⟩,⟨⟨Z570,Z3372,Z570,Z570⟩,⟨Z1181,Z3971,Z1181,Z1181⟩,(R u43 Z1751 43),Z2469⟩,⟨⟨(R u71 Z723 71),Z3546,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1365,Z4049,Z1365,Z1365⟩,(R u6 Z1915 6),Z2684⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 (R u51 Z2824 51) 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z925,Z3761,Z925,Z925⟩,Z1518,Z2138⟩,⟨⟨Z466,(R (R Z3208 u110 110) u125 125),Z466,Z466⟩,⟨(R u6 Z1069 6),Z3911,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R Z606 u5 5),Z3412,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1213,Z3989,Z1213,Z1213⟩,Z1822,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z761,Z3579,Z761,Z761⟩,⟨(R Z1400 u60 60),Z4069,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u7 Z1962 7),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z808 1),Z3632,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1421,Z4095,Z1421,Z1421⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z313 71),Z2891,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z976,Z3809,Z976,Z976⟩,(R u63 Z1543 63),(R (R u43 Z2191 43) u59 59)⟩,⟨⟨Z506,Z3305,Z506,Z506⟩,⟨(R u7 Z1116 7),(R Z3935 u62 62),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,(R u43 Z2389 43)⟩,⟨⟨(R u6 Z647 6),Z3467,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1290,Z4015,Z1290,Z1290⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2790,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z3686,Z866,Z866⟩,⟨Z1457,Z4118,Z1457,Z1457⟩,Z2042⟩,⟨⟨(R u1 Z379 1),Z2911,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z3839,Z1002,Z1002⟩,(R Z1584 u127 127),Z2260⟩,⟨⟨Z552,Z3327,Z552,Z552⟩,⟨(R u71 Z1153 71),Z3955,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,Z2444⟩,⟨⟨(R u7 Z694 7),Z3512,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1325,Z4034,Z1325,Z1325⟩,Z1889,(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨Z190,Z2810,Z190,Z190⟩,⟨Z897,Z3724,Z897,Z897⟩,⟨(R Z1505 u62 62),Z4149,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨Z440,(R u123 Z3086 123),Z440,Z440⟩,⟨Z1039,Z3897,Z1039,Z1039⟩,Z1617,Z2281⟩,⟨⟨Z577,Z3378,Z577,Z577⟩,⟨Z1189,(R Z3975 u62 62),Z1189,Z1189⟩,(R u51 (R u43 Z1760 43) 51),Z2479⟩,⟨⟨(R u71 Z730 71),Z3559,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R u6 Z1923 6),Z2688⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z2854 u115 115) u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z947 u115 115),Z3776,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1523,Z2142⟩,⟨⟨Z472,(R u63 Z3231 63),Z472,Z472⟩,⟨(R u6 Z1076 6),Z3915,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z612,Z3422,Z612,Z612⟩,⟨(R u57 Z1223 57),Z3993,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1828,(R u57 Z2506 57)⟩,⟨⟨Z772,Z3591,Z772,Z772⟩,⟨Z1405,(R Z4074 u60 60),Z1405,Z1405⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2766,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1430,(R Z4100 u62 62),Z1430,Z1430⟩,Z2017⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2899,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z986,Z3817,Z986,Z986⟩,(R u63 Z1550 63),(R (R u43 Z2196 43) u59 59)⟩,⟨⟨(R Z524 u107 107),Z3309,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u7 Z1126 7),Z3942,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,(R u43 Z2395 43)⟩,⟨⟨(R u6 Z653 6),Z3479,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1294,Z4019,Z1294,Z1294⟩,Z1864,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2794,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,Z3696,Z875,Z875⟩,⟨(R (R Z1477 u89 89) u125 125),Z4132,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2051⟩,⟨⟨Z391,(R u57 Z2926 57),Z391,Z391⟩,⟨Z1008,Z3861,Z1008,Z1008⟩,Z1589,Z2264⟩,⟨⟨Z556,Z3335,Z556,Z556⟩,⟨Z1163,Z3961,Z1163,Z1163⟩,Z1742,Z2457⟩,⟨⟨(R u7 Z703 7),Z3521,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1336,Z4039,Z1336,Z1336⟩,(R Z1900 u69 69),(R u51 Z2651 51)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u63 Z2814 63),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u51 Z902 51),Z3739,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1509,(R Z4159 u60 60),Z1509,Z1509⟩,Z2117⟩,⟨⟨Z450,Z3096,Z450,Z450⟩,⟨Z1048,Z3903,Z1048,Z1048⟩,Z1625,Z2294⟩,⟨⟨Z583,Z3385,Z583,Z583⟩,⟨Z1196,Z3981,Z1196,Z1196⟩,(R (R Z1797 u107 107) u115 115),(R Z2484 u110 110)⟩,⟨⟨Z745,Z3568,Z745,Z745⟩,⟨Z1380,Z4059,Z1380,Z1380⟩,(R u70 Z1935 70),Z2692⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2861,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z951,Z3783,Z951,Z951⟩,Z1529,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨Z477,(R u63 (R Z3235 u61 61) 63),Z477,Z477⟩,⟨(R u70 Z1089 70),Z3921,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),Z2334⟩,⟨⟨Z619,Z3434,Z619,Z619⟩,⟨(R u57 Z1231 57),Z3999,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1837,Z2560⟩,⟨⟨Z781,Z3602,Z781,Z781⟩,⟨Z1409,Z4079,Z1409,Z1409⟩,(R u7 Z1977 7),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2748 u113 113) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z3616,Z790,Z790⟩,⟨Z1414,Z4086,Z1414,Z1414⟩,(R u71 Z1993 71)⟩,⟨⟨(R u71 Z302 71),Z2881,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z962,Z3791,Z962,Z962⟩,Z1534,(R u43 Z2175 43)⟩,⟨⟨Z486,(R u63 Z3273 63),Z486,Z486⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R Z2354 u62 62)⟩,⟨⟨(R Z630 u69 69),Z3443,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1269,Z4006,Z1269,Z1269⟩,Z1845,Z2565⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2782,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z847,Z3661,Z847,Z847⟩,⟨Z1445,Z4108,Z1445,Z1445⟩,Z2028⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z993,Z3829,Z993,Z993⟩,Z1563,(R u43 Z2228 43)⟩,⟨⟨Z529,Z3317,Z529,Z529⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2410⟩,⟨⟨(R u70 Z670 70),Z3498,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4025,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1876 u5 5),(R u51 Z2607 51)⟩⟩,⟨⟨⟨Z161,Z2802,Z161,Z161⟩,⟨Z884,Z3713,Z884,Z884⟩,⟨Z1482,(R Z4138 u62 62),Z1482,Z1482⟩,Z2062⟩,⟨⟨Z421,(R u57 Z2955 57),Z421,Z421⟩,⟨Z1022,Z3881,Z1022,Z1022⟩,Z1609,Z2269⟩,⟨⟨Z567,Z3352,Z567,Z567⟩,⟨Z1174,Z3966,Z1174,Z1174⟩,Z1747,Z2466⟩,⟨⟨(R u71 Z717 71),Z3534,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1347 u59 59),(R Z4045 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1909 6),Z2660⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z2820 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u51 Z913 51),Z3758,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1514,Z2132⟩,⟨⟨Z459,(R (R (R Z3205 u110 110) u122 122) u125 125),Z459,Z459⟩,⟨(R u6 Z1063 6),Z3908,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1633,(R Z2302 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3405,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z3986,Z1207,Z1207⟩,Z1804,(R u57 Z2493 57)⟩,⟨⟨Z755,Z3575,Z755,Z755⟩,⟨Z1389,Z4065,Z1389,Z1389⟩,(R u70 Z1950 70),(R Z2697 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z798 1),Z3623,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1418,Z4091,Z1418,Z1418⟩,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z310 71),Z2886,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z972,Z3805,Z972,Z972⟩,(R u63 Z1538 63),(R u43 Z2183 43)⟩,⟨⟨Z495,Z3302,Z495,Z495⟩,⟨Z1105,Z3932,Z1105,Z1105⟩,Z1693,Z2386⟩,⟨⟨(R u6 Z641 6),Z3458,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1275,(R Z4010 u60 60),Z1275,Z1275⟩,Z1849,Z2580⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z3668,Z858,Z858⟩,⟨(R Z1453 u61 61),Z4114,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2038⟩,⟨⟨(R u1 Z373 1),Z2908,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z3833,Z999,Z999⟩,Z1572,Z2236⟩,⟨⟨Z540,Z3321,Z540,Z540⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z686,Z3508,Z686,Z686⟩,⟨(R Z1321 u122 122),(R Z4030 u62 62),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1883,(R u51 Z2617 51)⟩⟩,⟨⟨⟨Z187,Z2806,Z187,Z187⟩,⟨Z894,Z3719,Z894,Z894⟩,⟨Z1487,(R Z4144 u60 60),Z1487,Z1487⟩,(R u57 Z2072 57)⟩,⟨⟨Z433,(R u123 Z3083 123),Z433,Z433⟩,⟨Z1034,Z3885,Z1034,Z1034⟩,Z1613,(R Z2274 u107 107)⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨Z1184,Z3972,Z1184,Z1184⟩,(R u51 Z1752 51),Z2470⟩,⟨⟨(R u71 Z726 71),Z3548,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u123 Z1366 123),Z4050,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u6 Z1918 6),Z2685⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2835,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z926,Z3762,Z926,Z926⟩,Z1519,Z2139⟩,⟨⟨Z468,(R (R (R Z3209 u110 110) u122 122) u125 125),Z468,Z468⟩,⟨(R u6 Z1071 6),Z3912,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z607,Z3415,Z607,Z607⟩,⟨Z1214,Z3990,Z1214,Z1214⟩,Z1823,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z768,Z3581,Z768,Z768⟩,⟨Z1402,Z4070,Z1402,Z1402⟩,(R u7 Z1965 7),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z809 1),Z3633,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1422,Z4097,Z1422,Z1422⟩,Z2005⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2892,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z977,Z3810,Z977,Z977⟩,(R u63 Z1544 63),(R (R u43 Z2193 43) u59 59)⟩,⟨⟨Z512,Z3306,Z512,Z512⟩,⟨(R u7 Z1118 7),(R Z3936 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,(R u63 Z2390 63)⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1291,Z4016,Z1291,Z1291⟩,Z1853,(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z3689,Z868,Z868⟩,⟨Z1462,Z4119,Z1462,Z1462⟩,Z2045⟩,⟨⟨(R u1 Z382 1),(R u57 Z2916 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1003,Z3840,Z1003,Z1003⟩,(R Z1585 u127 127),Z2261⟩,⟨⟨Z553,Z3328,Z553,Z553⟩,⟨(R u71 Z1155 71),Z3956,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,Z2446⟩,⟨⟨(R u7 Z697 7),Z3515,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1328,Z4035,Z1328,Z1328⟩,Z1890,Z2647⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u63 (R u51 Z2811 51) 63),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z898,Z3733,Z898,Z898⟩,⟨(R Z1506 u62 62),(R Z4150 u60 60),(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨Z442,(R u123 Z3087 123),Z442,Z442⟩,⟨Z1041,Z3900,Z1041,Z1041⟩,Z1618,Z2283⟩,⟨⟨Z578,Z3380,Z578,Z578⟩,⟨Z1190,(R Z3976 u62 62),Z1190,Z1190⟩,(R u51 (R u43 Z1763 43) 51),Z2481⟩,⟨⟨(R u71 Z732 71),Z3563,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1376,Z4055,Z1376,Z1376⟩,(R u6 Z1924 6),Z2689⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2857 u115 115) u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z948 u115 115),Z3778,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1525,Z2143⟩,⟨⟨Z473,(R u63 (R (R Z3232 u59 59) u61 61) 63),Z473,Z473⟩,⟨(R u6 Z1077 6),Z3916,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨(R u57 Z1225 57),Z3994,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,Z2541⟩,⟨⟨Z775,Z3593,Z775,Z775⟩,⟨Z1406,(R Z4075 u62 62),Z1406,Z1406⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2778 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1431,Z4102,Z1431,Z1431⟩,Z2019⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2900,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z987,Z3823,Z987,Z987⟩,(R u63 Z1552 63),Z2223⟩,⟨⟨(R Z525 u107 107),Z3310,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u7 Z1127 7),Z3944,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,(R u63 Z2396 63)⟩,⟨⟨Z656,Z3483,Z656,Z656⟩,⟨Z1295,Z4020,Z1295,Z1295⟩,Z1866,(R u51 Z2597 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2796,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z876,Z3707,Z876,Z876⟩,⟨(R Z1478 u125 125),Z4133,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2054⟩,⟨⟨(R u65 Z396 65),(R u57 Z2927 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1009,Z3866,Z1009,Z1009⟩,Z1590,Z2265⟩,⟨⟨Z557,Z3337,Z557,Z557⟩,⟨Z1164,Z3962,Z1164,Z1164⟩,Z1743,Z2458⟩,⟨⟨(R u7 Z704 7),Z3522,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,(R Z1901 u69 69),(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u63 Z2815 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z903,Z3743,Z903,Z903⟩,⟨Z1510,(R Z4160 u62 62),Z1510,Z1510⟩,Z2121⟩,⟨⟨Z451,Z3097,Z451,Z451⟩,⟨(R Z1051 u69 69),Z3904,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1626,(R Z2297 u61 61)⟩,⟨⟨Z584,Z3386,Z584,Z584⟩,⟨Z1198,Z3982,Z1198,Z1198⟩,(R (R Z1798 u107 107) u115 115),(R Z2485 u110 110)⟩,⟨⟨Z746,Z3569,Z746,Z746⟩,⟨Z1381,(R Z4060 u60 60),Z1381,Z1381⟩,(R u70 Z1938 70),Z2693⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2869,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z952,Z3784,Z952,Z952⟩,Z1530,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u43 Z478 43),(R u63 (R Z3236 u59 59) 63),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u70 Z1091 70),Z3922,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z622,Z3436,Z622,Z622⟩,⟨(R u57 Z1232 57),Z4000,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1839,Z2561⟩,⟨⟨Z784,Z3603,Z784,Z784⟩,⟨Z1410,Z4081,Z1410,Z1410⟩,(R u7 Z1978 7),Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,Z3617,Z791,Z791⟩,⟨Z1415,(R Z4087 u60 60),Z1415,Z1415⟩,(R u71 Z1994 71)⟩,⟨⟨(R u71 Z303 71),Z2883,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z963,Z3792,Z963,Z963⟩,Z1535,(R u43 Z2177 43)⟩,⟨⟨(R u43 Z487 43),(R u63 Z3274 63),(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u70 Z1100 70),Z3929,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨Z1271,Z4007,Z1271,Z1271⟩,Z1846,Z2566⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2783,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z849,Z3663,Z849,Z849⟩,⟨(R Z1450 u61 61),Z4109,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2033⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z994,Z3830,Z994,Z994⟩,Z1565,(R u43 Z2230 43)⟩,⟨⟨Z533,Z3318,Z533,Z533⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,Z2412⟩,⟨⟨(R u70 Z673 70),Z3500,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4027,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1879,(R u51 Z2610 51)⟩⟩,⟨⟨⟨Z162,Z2803,Z162,Z162⟩,⟨Z886,Z3715,Z886,Z886⟩,⟨Z1483,Z4140,Z1483,Z1483⟩,Z2063⟩,⟨⟨Z424,(R u57 Z2956 57),Z424,Z424⟩,⟨(R Z1025 u5 5),Z3882,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1610,(R Z2270 u107 107)⟩,⟨⟨Z568,Z3353,Z568,Z568⟩,⟨Z1176,Z3969,Z1176,Z1176⟩,(R u43 Z1748 43),Z2467⟩,⟨⟨(R u71 Z720 71),Z3543,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1348 u59 59),(R Z4046 u62 62),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1912 6),Z2663⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u63 Z2821 63),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u51 Z916 51),Z3759,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1516,Z2135⟩,⟨⟨Z460,(R (R Z3206 u122 122) u125 125),Z460,Z460⟩,⟨(R u6 Z1065 6),Z3909,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,Z2317⟩,⟨⟨(R Z602 u5 5),Z3408,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z3987,Z1210,Z1210⟩,Z1811,(R u57 Z2496 57)⟩,⟨⟨Z758,Z3577,Z758,Z758⟩,⟨Z1392,Z4066,Z1392,Z1392⟩,(R Z1952 u110 110),(R Z2698 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z804 1),Z3625,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1419,Z4093,Z1419,Z1419⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z311 71),Z2887,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z973,Z3806,Z973,Z973⟩,Z1540,(R u43 Z2185 43)⟩,⟨⟨Z501,Z3303,Z501,Z501⟩,⟨Z1110,(R Z3933 u60 60),Z1110,Z1110⟩,Z1695,(R u43 Z2387 43)⟩,⟨⟨(R u6 Z642 6),Z3462,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1277,(R Z4011 u62 62),Z1277,Z1277⟩,Z1850,Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z3670,Z860,Z860⟩,⟨(R Z1454 u61 61),Z4115,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2039⟩,⟨⟨(R u1 Z376 1),Z2909,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,Z3835,Z1000,Z1000⟩,(R Z1582 u127 127),Z2238⟩,⟨⟨Z550,Z3323,Z550,Z550⟩,⟨(R u71 Z1150 71),Z3953,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u7 Z688 7),Z3509,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1322,Z4032,Z1322,Z1322⟩,Z1884,(R (R u51 Z2618 51) u59 59)⟩⟩,⟨⟨⟨Z188,(R u51 Z2807 51),Z188,Z188⟩,⟨Z895,Z3721,Z895,Z895⟩,⟨Z1492,(R Z4145 u62 62),Z1492,Z1492⟩,(R u57 Z2074 57)⟩,⟨⟨Z434,(R u123 Z3084 123),Z434,Z434⟩,⟨Z1035,Z3886,Z1035,Z1035⟩,Z1615,Z2276⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨Z1186,(R Z3973 u60 60),Z1186,Z1186⟩,(R u51 (R u43 Z1754 43) 51),Z2471⟩,⟨⟨(R u71 Z727 71),Z3550,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u123 Z1367 123),Z4051,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u6 Z1920 6),Z2686⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2836,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z929,Z3763,Z929,Z929⟩,Z1520,Z2140⟩,⟨⟨Z469,(R (R Z3210 u110 110) u122 122),Z469,Z469⟩,⟨(R u6 Z1073 6),Z3913,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨Z1215,Z3991,Z1215,Z1215⟩,Z1824,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z769,Z3583,Z769,Z769⟩,⟨Z1403,Z4072,Z1403,Z1403⟩,(R u7 Z1967 7),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z811 1),Z3635,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1426,Z4098,Z1426,Z1426⟩,Z2011⟩,⟨⟨Z315,Z2896,Z315,Z315⟩,⟨Z978,Z3811,Z978,Z978⟩,(R u63 Z1547 63),(R (R u43 Z2194 43) u59 59)⟩,⟨⟨Z521,Z3307,Z521,Z521⟩,⟨(R u7 Z1120 7),Z3940,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,(R u63 Z2392 63)⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1292,Z4017,Z1292,Z1292⟩,Z1857,(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z872,Z3690,Z872,Z872⟩,⟨Z1468,(R Z4120 u60 60),Z1468,Z1468⟩,Z2048⟩,⟨⟨(R u1 Z385 1),(R u57 Z2917 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z3841,Z1004,Z1004⟩,(R Z1586 u127 127),Z2262⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨(R u71 Z1156 71),Z3957,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,Z2450⟩,⟨⟨(R u7 Z700 7),Z3517,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1330,Z4036,Z1330,Z1330⟩,Z1892,(R u51 Z2648 51)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u51 Z2812 51),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z899,Z3735,Z899,Z899⟩,⟨(R Z1507 u62 62),(R Z4151 u62 62),(R Z1507 u62 62),(R Z1507 u62 62)⟩,(R u57 Z2081 57)⟩,⟨⟨Z443,(R u123 Z3088 123),Z443,Z443⟩,⟨Z1043,Z3901,Z1043,Z1043⟩,Z1620,Z2285⟩,⟨⟨Z579,Z3382,Z579,Z579⟩,⟨Z1191,Z3979,Z1191,Z1191⟩,Z1773,(R Z2482 u110 110)⟩,⟨⟨Z735,Z3564,Z735,Z735⟩,⟨Z1377,Z4056,Z1377,Z1377⟩,(R u6 Z1925 6),Z2690⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z2858 u115 115) u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z949 u115 115),Z3780,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1526,Z2158⟩,⟨⟨Z474,(R u63 (R (R Z3233 u59 59) u61 61) 63),Z474,Z474⟩,⟨Z1079,Z3917,Z1079,Z1079⟩,(R u1 Z1647 1),Z2331⟩,⟨⟨Z616,Z3432,Z616,Z616⟩,⟨(R u57 Z1226 57),Z3997,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1833,Z2556⟩,⟨⟨Z777,Z3596,Z777,Z777⟩,⟨Z1407,Z4077,Z1407,Z1407⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2779 u62 62),Z35,Z35⟩,⟨(R u65 Z830 65),Z3654,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1433,Z4104,Z1433,Z1433⟩,Z2022⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z988,Z3826,Z988,Z988⟩,(R u63 Z1553 63),(R u43 Z2224 43)⟩,⟨⟨(R Z526 u107 107),(R Z3313 u127 127),(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u7 Z1129 7),Z3945,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z661 70),Z3488,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,Z1869,(R u51 Z2601 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2797,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z878,Z3708,Z878,Z878⟩,⟨(R (R Z1479 u89 89) u125 125),Z4135,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2059⟩,⟨⟨(R u65 Z399 65),(R u57 Z2928 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1013,Z3868,Z1013,Z1013⟩,Z1593,Z2266⟩,⟨⟨Z564,Z3339,Z564,Z564⟩,⟨Z1168,Z3963,Z1168,Z1168⟩,Z1744,Z2459⟩,⟨⟨(R u7 Z706 7),Z3524,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1344 u59 59),Z4041,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1903 u69 69),(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 (R u51 Z2817 51) 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u51 Z905 51),Z3746,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1511,(R Z4162 u60 60),Z1511,Z1511⟩,Z2122⟩,⟨⟨Z453,Z3098,Z453,Z453⟩,⟨(R Z1053 u69 69),Z3905,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,(R Z2299 u61 61)⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨Z1200,Z3983,Z1200,Z1200⟩,Z1799,Z2486⟩,⟨⟨Z749,Z3570,Z749,Z749⟩,⟨Z1383,(R Z4061 u62 62),Z1383,Z1383⟩,(R u70 Z1941 70),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2872,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z955,Z3786,Z955,Z955⟩,Z1531,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨Z480,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z480,Z480⟩,⟨(R u70 Z1093 70),Z3923,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),Z2340⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨(R u57 Z1234 57),Z4001,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1841,Z2562⟩,⟨⟨Z786,Z3613,Z786,Z786⟩,⟨Z1411,Z4082,Z1411,Z1411⟩,Z1979,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2751 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z3619,Z792,Z792⟩,⟨Z1416,(R Z4088 u62 62),Z1416,Z1416⟩,(R u71 Z1997 71)⟩,⟨⟨(R u71 Z308 71),Z2884,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z964,Z3801,Z964,Z964⟩,Z1536,(R u43 Z2179 43)⟩,⟨⟨(R u43 Z490 43),Z3284,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u70 Z1102 70),Z3930,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),(R u43 Z2383 43)⟩,⟨⟨(R u6 Z635 6),Z3446,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1272,Z4008,Z1272,Z1272⟩,Z1847,Z2567⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2784,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z3665,Z854,Z854⟩,⟨(R Z1451 u61 61),(R Z4110 u60 60),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2034⟩,⟨⟨Z368,Z2906,Z368,Z368⟩,⟨Z996,Z3831,Z996,Z996⟩,Z1566,(R u43 Z2232 43)⟩,⟨⟨Z537,Z3319,Z537,Z537⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1722,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4028,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1880,(R (R u51 Z2615 51) u59 59)⟩⟩,⟨⟨⟨Z163,Z2804,Z163,Z163⟩,⟨Z889,Z3716,Z889,Z889⟩,⟨Z1484,Z4142,Z1484,Z1484⟩,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨Z425,(R u123 (R u121 Z3029 121) 123),Z425,Z425⟩,⟨(R Z1027 u5 5),Z3883,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1611,(R Z2271 u107 107)⟩,⟨⟨Z569,Z3359,Z569,Z569⟩,⟨Z1178,Z3970,Z1178,Z1178⟩,(R u51 Z1749 51),Z2468⟩,⟨⟨(R u71 Z721 71),Z3545,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u123 Z1355 123),Z4048,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1914 6),Z2666⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 (R u51 Z2823 51) 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z919,Z3760,Z919,Z919⟩,Z1517,Z2136⟩,⟨⟨Z463,(R (R (R Z3207 u110 110) u122 122) u125 125),Z463,Z463⟩,⟨(R u6 Z1067 6),Z3910,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z604 u5 5),Z3410,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1212,Z3988,Z1212,Z1212⟩,Z1820,(R u57 Z2497 57)⟩,⟨⟨Z760,Z3578,Z760,Z760⟩,⟨(R Z1399 u60 60),Z4068,(R Z1399 u60 60),(R Z1399 u60 60)⟩,Z1958,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z806 1),Z3627,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1420,Z4094,Z1420,Z1420⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z312 71),Z2890,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z975,Z3808,Z975,Z975⟩,(R u63 Z1541 63),(R u43 Z2188 43)⟩,⟨⟨Z503,Z3304,Z503,Z503⟩,⟨(R u7 Z1113 7),(R Z3934 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨(R u6 Z644 6),Z3465,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1281,(R Z4012 u62 62),Z1281,Z1281⟩,Z1851,Z2586⟩⟩,⟨⟨⟨Z88,Z2788,Z88,Z88⟩,⟨Z863,Z3672,Z863,Z863⟩,⟨Z1456,Z4116,Z1456,Z1456⟩,Z2040⟩,⟨⟨(R u1 Z377 1),Z2910,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1001,Z3837,Z1001,Z1001⟩,(R Z1583 u127 127),Z2241⟩,⟨⟨Z551,Z3325,Z551,Z551⟩,⟨(R u71 Z1152 71),Z3954,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,Z2435⟩,⟨⟨(R u7 Z691 7),Z3510,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1324,Z4033,Z1324,Z1324⟩,Z1886,(R (R u51 Z2619 51) u59 59)⟩⟩,⟨⟨⟨Z189,(R u63 Z2808 63),Z189,Z189⟩,⟨Z896,Z3722,Z896,Z896⟩,⟨Z1493,Z4148,Z1493,Z1493⟩,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨Z437,(R u123 Z3085 123),Z437,Z437⟩,⟨Z1037,Z3896,Z1037,Z1037⟩,Z1616,Z2280⟩,⟨⟨Z576,Z3376,Z576,Z576⟩,⟨Z1187,(R Z3974 u60 60),Z1187,Z1187⟩,(R u51 Z1758 51),Z2478⟩,⟨⟨(R u71 Z729 71),Z3557,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1369 u89 89),Z4052,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1921 6),Z2687⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2853 u115 115) u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z935,Z3775,Z935,Z935⟩,Z1522,Z2141⟩,⟨⟨Z471,(R u63 Z3220 63),Z471,Z471⟩,⟨(R u6 Z1074 6),Z3914,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z610,Z3420,Z610,Z610⟩,⟨(R u57 Z1220 57),Z3992,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1825,(R u57 Z2505 57)⟩,⟨⟨Z771,Z3589,Z771,Z771⟩,⟨Z1404,Z4073,Z1404,Z1404⟩,(R u7 Z1968 7),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z814,Z3641,Z814,Z814⟩,⟨Z1428,(R Z4099 u60 60),Z1428,Z1428⟩,Z2016⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2897,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z3816,Z981,Z981⟩,(R u63 Z1549 63),(R (R u43 Z2195 43) u59 59)⟩,⟨⟨(R Z522 u107 107),Z3308,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u7 Z1122 7),Z3941,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨(R u6 Z651 6),Z3472,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1293,Z4018,Z1293,Z1293⟩,Z1860,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z3691,Z873,Z873⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4121 u62 62),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2049⟩,⟨⟨(R u1 Z386 1),(R u57 Z2918 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1006,Z3854,Z1006,Z1006⟩,Z1587,Z2263⟩,⟨⟨Z555,Z3333,Z555,Z555⟩,⟨Z1158,Z3958,Z1158,Z1158⟩,Z1741,Z2456⟩,⟨⟨(R u7 Z701 7),Z3519,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1334,Z4037,Z1334,Z1334⟩,Z1895,(R u51 Z2650 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u51 Z2813 51),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z900,Z3737,Z900,Z900⟩,⟨Z1508,Z4158,Z1508,Z1508⟩,(R u57 Z2083 57)⟩,⟨⟨Z448,Z3095,Z448,Z448⟩,⟨Z1045,Z3902,Z1045,Z1045⟩,Z1621,Z2291⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨Z1194,Z3980,Z1194,Z1194⟩,(R (R Z1796 u107 107) u115 115),(R Z2483 u110 110)⟩,⟨⟨Z739,Z3566,Z739,Z739⟩,⟨Z1378,Z4058,Z1378,Z1378⟩,Z1926,Z2691⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2859,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z950 u115 115),Z3782,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1528,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨Z475,(R u63 (R (R Z3234 u59 59) u61 61) 63),Z475,Z475⟩,⟨(R u70 Z1086 70),Z3918,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),Z2333⟩,⟨⟨Z618,Z3433,Z618,Z618⟩,⟨(R u57 Z1229 57),Z3998,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1836,Z2557⟩,⟨⟨Z778,Z3598,Z778,Z778⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z3656,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1436,Z4105,Z1436,Z1436⟩,Z2023⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z990,Z3827,Z990,Z990⟩,Z1561,(R u43 Z2225 43)⟩,⟨⟨Z527,(R Z3314 u127 127),Z527,Z527⟩,⟨(R u7 Z1130 7),Z3946,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R u70 Z664 70),Z3491,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1307,Z4023,Z1307,Z1307⟩,(R Z1874 u5 5),(R u51 Z2604 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2800,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,Z3710,Z880,Z880⟩,⟨(R (R Z1480 u89 89) u125 125),Z4136,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2060⟩,⟨⟨(R u65 Z405 65),(R (R (R u57 Z2929 57) u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1017,Z3875,Z1017,Z1017⟩,Z1595,Z2267⟩,⟨⟨Z565,Z3341,Z565,Z565⟩,⟨Z1170,Z3964,Z1170,Z1170⟩,Z1745,Z2460⟩,⟨⟨Z709,Z3525,Z709,Z709⟩,⟨(R Z1345 u59 59),Z4043,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1904 u69 69),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u51 Z2818 51),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u51 Z907 51),Z3749,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨Z1512,(R Z4163 u62 62),Z1512,Z1512⟩,Z2126⟩,⟨⟨Z454,(R Z3104 u122 122),Z454,Z454⟩,⟨Z1057,Z3906,Z1057,Z1057⟩,Z1628,(R Z2300 u61 61)⟩,⟨⟨Z596,Z3390,Z596,Z596⟩,⟨Z1202,Z3984,Z1202,Z1202⟩,Z1800,(R Z2487 u110 110)⟩,⟨⟨Z751,Z3572,Z751,Z751⟩,⟨Z1386,Z4063,Z1386,Z1386⟩,(R u70 Z1944 70),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2878,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z956,Z3787,Z956,Z956⟩,Z1532,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u43 Z481 43),Z3264,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u70 Z1095 70),Z3924,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),Z2342⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1235 57),Z4002,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1842,Z2563⟩,⟨⟨Z787,Z3614,Z787,Z787⟩,⟨Z1412,Z4083,Z1412,Z1412⟩,(R u71 Z1988 71),Z2742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
